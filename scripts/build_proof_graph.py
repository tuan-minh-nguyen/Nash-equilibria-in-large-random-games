#!/usr/bin/env python3
"""Extract the dependency graph of the proofs from `paper/main.tex`.

Nodes are the assumption, the definitions, the theorem, the lemmas, and the
numbered equations that have a label.  An edge A -> B records that a proof of A
cites B with `\\cref`, `\\ref` or `\\eqref`.  A proof is a `proof` environment; it
belongs to the result that is named in its heading, or else to the last result
before it.  The graph is read off the source and can be rebuilt after a change of
the manuscript.  It records textual dependencies, not the status of the Lean
proofs.

    python3 scripts/build_proof_graph.py            # compare with docs/
    python3 scripts/build_proof_graph.py --write    # rebuild docs/PROOF-GRAPH.md
                                                    # and docs/proof-graph.json
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "main.tex"
JSON_OUT = ROOT / "docs" / "proof-graph.json"
MD_OUT = ROOT / "docs" / "PROOF-GRAPH.md"

RESULTS = ("theorem", "proposition", "lemma", "corollary")
# these environments share one counter, which starts again in each section
NUMBERED = (*RESULTS, "assumption", "definition")
EQUATIONS = ("equation", "align", "gather")
LABEL = re.compile(r"\\label\{([^}]*)\}")
REF = re.compile(r"\\(?:eq|c|C)?ref\{([^}]*)\}")
SECTION = re.compile(r"\\section\{")


def source() -> str:
    """The text up to the end of the document, without comments; the line numbers are kept."""
    text = TEX.read_text(encoding="utf-8")
    text = text[:text.index(r"\end{document}")]
    return re.sub(r"(?<!\\)%.*", "", text)


def cited(text: str) -> list[str]:
    """The labels that are cited in a text."""
    return [label.strip() for group in REF.findall(text) for label in group.split(",")]


def environments(text: str, names: tuple[str, ...]) -> list[dict]:
    """All environments with the given names, in the order of the text."""
    found = []
    for match in re.finditer(r"\\begin\{(" + "|".join(names) + r")\}(.*?)\\end\{\1\}", text, re.S):
        found.append({"kind": match.group(1), "body": match.group(2),
                      "start": match.start(), "end": match.end(),
                      "first_line": text.count("\n", 0, match.start()) + 1,
                      "last_line": text.count("\n", 0, match.end()) + 1})
    return found


def rows(body: str) -> list[str]:
    """The rows of an alignment: the text between the `\\\\` outside of all braces and environments."""
    found, depth, start = [], 0, 0
    for match in re.finditer(r"\\begin\{\w+\*?\}|\\end\{\w+\*?\}|\\\\|\\[{}]|[{}]", body):
        token = match.group(0)
        if token in ("{", "}"):
            depth += 1 if token == "{" else -1
        elif token.startswith(("\\begin", "\\end")):
            depth += 1 if token.startswith("\\begin") else -1
        elif token == "\\\\" and depth == 0:
            found.append(body[start:match.start()])
            start = match.end()
    return [*found, body[start:]]


def proofs(text: str, results: list[dict]) -> list[dict]:
    """The proofs with the labels of the results that they prove."""
    labels = {result["label"] for result in results}
    found = []
    for env in environments(text, ("proof",)):
        heading = re.match(r"\[((?:[^\[\]])*)\]", env["body"])
        owners = [ref for ref in cited(heading.group(1)) if ref in labels] if heading else []
        if not owners:
            owners = [max((result for result in results if result["start"] < env["start"]),
                          key=lambda result: result["start"])["label"]]
        found.append({**env, "body": env["body"][heading.end():] if heading else env["body"],
                      "owners": owners})
    return found


def parse() -> dict:
    text = source()
    # `\section*` does not change the counter; the appendix of the manuscript has no number
    sections = [match.start() for match in SECTION.finditer(text)]

    def section(position: int) -> int:
        return sum(1 for start in sections if start <= position)

    nodes: dict[str, dict] = {}
    counters: dict[int, int] = {}
    results = []
    for env in environments(text, NUMBERED):
        number = section(env["start"])
        counters[number] = counters.get(number, 0) + 1
        env["label"] = LABEL.search(env["body"]).group(1)
        nodes[env["label"]] = {
            "kind": env["kind"], "section": number,
            "name": f"{env['kind'].capitalize()} {number}.{counters[number]}",
            "lines": [env["first_line"], env["last_line"]]}
        if env["kind"] in RESULTS:
            nodes[env["label"]].update({"proofs": [], "refs": []})
            results.append(env)
    # numbered equations: every row of `align` or `gather` without \nonumber has a number
    equations: dict[int, int] = {}
    for env in environments(text, EQUATIONS):
        number = section(env["start"])
        waiting = []
        for row in [env["body"]] if env["kind"] == "equation" else rows(env["body"]):
            waiting += LABEL.findall(row)
            if not row.strip() or re.search(r"\\notag|\\nonumber", row):
                continue
            equations[number] = equations.get(number, 0) + 1
            inside = next((result["label"] for result in results
                           if result["start"] <= env["start"] < result["end"]), None)
            for label in waiting:
                line = text.count("\n", 0, text.index("\\label{" + label + "}")) + 1
                nodes[label] = {"kind": "equation", "section": number,
                                "name": f"({number}.{equations[number]})", "lines": [line, line],
                                "stated_in": inside, "proved_in": None}
            waiting = []
    for proof in proofs(text, results):
        for owner in proof["owners"]:
            nodes[owner]["proofs"].append([proof["first_line"], proof["last_line"]])
            refs = {ref for ref in cited(proof["body"]) if ref in nodes and ref != owner}
            nodes[owner]["refs"] = sorted(refs.union(nodes[owner]["refs"]),
                                          key=lambda ref: nodes[ref]["lines"][0])
        for node in nodes.values():
            if node["kind"] == "equation" and node["stated_in"] is None \
                    and proof["first_line"] <= node["lines"][0] <= proof["last_line"]:
                node["proved_in"] = proof["owners"][0]
    defined = set(LABEL.findall(text))
    cited_anywhere = set(cited(text))
    return {"nodes": nodes, "equations": sum(equations.values()),
            "unresolved": sorted(cited_anywhere - defined),
            "never_cited": sorted((label for label in nodes if label not in cited_anywhere),
                                  key=lambda label: nodes[label]["lines"][0])}


def result_needs(nodes: dict[str, dict], key: str) -> list[str]:
    """The other results whose statement or equations are cited in the proofs of `key`."""
    needs = []
    for ref in nodes[key]["refs"]:
        node = nodes[ref]
        if node["kind"] in ("assumption", "definition"):
            continue
        target = ref if node["kind"] in RESULTS else (node["stated_in"] or node["proved_in"])
        if target not in (None, key) and target not in needs:
            needs.append(target)
    return needs


def markdown(graph: dict) -> str:
    nodes = graph["nodes"]
    results = [key for key, node in nodes.items() if node["kind"] in RESULTS]
    link = lambda name, line: f"[{name}](../paper/main.tex#L{line})"
    edges = sum(len(nodes[key]["refs"]) for key in results)
    out = ["# The proof graph of the manuscript", "",
           "This file is generated from `paper/main.tex` by `scripts/build_proof_graph.py`. An entry "
           "records that a proof of a result cites another result or a numbered equation. It "
           "describes the text of the manuscript and is not a verification of the proofs.", "",
           f"* {len(results)} numbered results and {graph['equations']} numbered equations.",
           f"* {edges} citations of a result, the assumption, a definition or an equation in the "
           "proofs, each counted once per result.",
           f"* Unresolved references: {len(graph['unresolved'])}.", "",
           "## Dependencies between the results", "",
           "| Result | Proof | Uses |", "| --- | --- | --- |"]
    for key in results:
        node = nodes[key]
        links = ", ".join(link(f"lines {first}–{last}", first) for first, last in node["proofs"])
        needs = ", ".join(nodes[ref]["name"] for ref in result_needs(nodes, key)) or "—"
        out.append(f"| {link(node['name'], node['lines'][0])} | "
                   f"{links or 'no proof in the manuscript'} | {needs} |")
    out += ["", "The use of a numbered equation counts as a use of the result in which it is stated "
            "or proved. The text outside of the proofs is not taken into account. In particular, the "
            "construction of the process in Section 3.1 and the definitions in Section 3.2 are not "
            "included.", "",
            "## Citations in the proofs", "",
            "| Proof of | Cites |", "| --- | --- |"]
    for key in results:
        if not nodes[key]["proofs"]:
            continue
        refs = ", ".join(nodes[ref]["name"] for ref in nodes[key]["refs"]) or "—"
        out.append(f"| {nodes[key]['name']} | {refs} |")
    never = [nodes[key]["name"] for key in graph["never_cited"]]
    out += ["", "## Labelled items that are never cited", "",
            (", ".join(never) if never else "None") + "."]
    return "\n".join(out) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    graph = parse()
    payload = json.dumps(graph, indent=2, ensure_ascii=False) + "\n"
    text = markdown(graph)
    if args.write:
        JSON_OUT.write_text(payload, encoding="utf-8")
        MD_OUT.write_text(text, encoding="utf-8")
        print(f"wrote {JSON_OUT.relative_to(ROOT)} and {MD_OUT.relative_to(ROOT)}")
    failures = [f"unresolved reference: {ref}" for ref in graph["unresolved"]]
    if not JSON_OUT.is_file() or JSON_OUT.read_text(encoding="utf-8") != payload:
        failures.append("docs/proof-graph.json is out of date (run with --write)")
    if not MD_OUT.is_file() or MD_OUT.read_text(encoding="utf-8") != text:
        failures.append("docs/PROOF-GRAPH.md is out of date (run with --write)")
    for failure in failures:
        print(f"proof-graph: {failure}", file=sys.stderr)
    if failures:
        return 1
    results = sum(1 for node in graph["nodes"].values() if node["kind"] in RESULTS)
    print(f"PROOF-GRAPH OK ({results} results, {graph['equations']} numbered equations)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
