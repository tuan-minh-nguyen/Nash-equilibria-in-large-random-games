#!/usr/bin/env python3
"""Check that the statements that were compared have not changed.

`docs/statements.json` is a record of the texts to which the comparison in
`docs/STATEMENT.md` applies.  It contains

* for every definition, assumption, lemma, proposition and theorem of the paper that
  was compared with Lean, its LaTeX text in `paper/main.tex` and the line numbers;
* the text of the corresponding definitions and restatements in `StatementCheck/`, and
  the imports, the opened namespaces and the variables of these files;
* for every definition and every restatement the SHA-256 digest of the expression that
  Lean computes from the text (printed by `scripts/print_statements.lean`), and the
  versions of Lean and Mathlib.

The script fails if one of these is different now, because the comparison then no
longer applies, and if a definition in `StatementCheck/Definitions.lean` or a
restatement does not belong to a passage of the paper.  It also checks that the Lean
code quoted in `docs/STATEMENT.md` consists of complete statements and definitions of
this repository.  It does not compare the mathematics.  Build `StatementCheck` first.

    python3 scripts/check_statements.py             # compare with the current files
    python3 scripts/check_statements.py --record    # after a new comparison
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "main.tex"
RECORD = ROOT / "docs" / "statements.json"
DOCUMENT = ROOT / "docs" / "STATEMENT.md"
DEFINITIONS = "StatementCheck/Definitions.lean"
THEOREMS = "StatementCheck/Theorems.lean"
LEMMAS = "StatementCheck/Lemmas.lean"
EXAMPLES = "StatementCheck/Examples.lean"
FILES = (DEFINITIONS, THEOREMS, LEMMAS, EXAMPLES)

# The definitions and the other passages of the text: name, the first line, the last line (the
# first match at or after the first line), and the definitions and theorems in StatementCheck/.
PASSAGES: list[tuple[str, str, str, list[str]]] = [
    ("Players, strategy profiles and payoffs", r"^Let \$N\$ be a natural number which is not smaller",
     r"differs from \$u\$ exactly in the action", ["Vertex", "change"]),
    ("The Hamming distance", r"^An example with two players is given in", r"^ d\(u,v\)\\coloneqq", []),
    ("Neighbours and the vertex 0", r"^ We write  \$u\\sim v\$ to denote",
     r"^The vertex \$\(0,0, \\ldots, 0\)", ["Adj", "zero"]),
    ("The partially oriented hypercube", r"^In order to identify PNEs, it is sufficient",
     r"a PNE is a vertex", ["orientedEdges", "pneSet"]),
    ("Accessible vertices", r"^For an oriented subgraph", r"^ is \\emph\{strongly connected\}",
     ["Accessible"]),
    ("Traps", r"^A \\emph\{trap\} is a strongly connected", r"^A \\emph\{trap\}", ["IsTrap"]),
    ("Random games", r"^Consider a probability space", r"^and the rest zero",
     ["IsRandomGame", "alpha", "beta", "exists_alpha_eq"]),
    ("The random medium and the quenched law", r"^We associate the random game",
     r"^for each Borel measurable subset", ["orientedCube", "quenched"]),
    ("The hitting times of the PNEs and of the traps", r"^Define \$\\pne_\{N\}\$ to be the set of PNEs",
     r"hits a trap\.$", ["hittingTime", "pneTime", "trapVertices", "trapTime"]),
    ("Events with high probability", r"^We say that a sequence of events",
     r"^\{By the first Borel-Cantelli lemma, if", ["WithHighProbability"]),
    ("The vertices that are accessible from 0, and those from which 0 is accessible",
     r"^\$\$\\olargo=\\\{v", r"^and \$\$\\rlargo=", ["fromZero", "toZero"]),
    ("The coupling with a bond percolation (2.1)", r"^Recall that we assume \$\\beta=\(1-",
     r"\\label\{o\.comp\}", ["explored", "updated", "coupledPercolation", "component", "coupling"]),
    ("The largest component", r"^ The coupling allows us to give a detailed description",
     r"the largest connected component", ["IsLargestComponent"]),
    ("Balls and the number m_beta", r"^For \$r\\in \\R\$ and", r"^\$\$m_\{\\beta\}\\coloneqq",
     ["ball", "mBeta"]),
    ("The absorbing sets (2.8)", r"^\t\\Abso_\{N\}&:=", r"^where the elements of \$\\Abso_N\$",
     ["absorbingSets", "smallAbsorbingSets"]),
    ("The strong construction of the process", r"^Let \$\\mathsf\{vec\}\(\\edges\)=",
     r"^Furthermore, the annealed law of", ["IsConstruction", "exists_construction"]),
    ("The designated vertices", r"^For two vertices \$ u = \(u_1, u_2", r"^\\mathcal D:=",
     ["Precedes", "IsDesignated", "designatedSet"]),
    ("The clusters (3.1) and (3.2)", r"^For each vertex \$u \\in \\mathcal\{V\}_N\$, let \$\\ll_u\$",
     r"^    \\mathcal\{C\}\(u\)&:=",
     ["neighbourhood", "componentOf", "Closer", "nearDesignated", "cluster"]),
    ("The times S_k", r"^We define recursively a sequence of random times", r"^\$\$S_k := \\inf",
     ["AreDiscoveryTimes"]),
    ("The number q_N", r"^ Let \$\$q_N:=", r"^ Let \$\$q_N:=", ["clusterNumber"]),
    ("The set W(B)", r"^In the remaining part of the paper, we use", r"^\$\$W\(B\)=", []),
    ("The events B_k", r"^ We define \\begin\{align\*\}", r"^ \\mathscr\{B\}_k :=", ["eventB"]),
    ("The events A_k and G_k", r"^    \\mathscr\{A\}_k=$", r"\\mathscr\{G\}_k=", ["eventA", "eventG"]),
]

# The assumption, the definitions, the examples and the results: name, the kind of the
# environment, a text in it, and the definitions and theorems in StatementCheck/.
RESULTS: list[tuple[str, str, str, list[str]]] = [
    ("Definition 1.1", "definition", r"\label{def.pne}", ["IsPNE"]),
    ("Assumption 1.2", "assumption", r"\label{assump}",
     ["IsMarkovChain", "IsAdmissible", "AreTransitionProbabilities", "SatisfiesAssumption",
      "IsAdmissibleFamily", "SatisfiesConditionalAssumption", "assumption_formulations"]),
    ("Example 1.1", "example", r"the simple random walk (SRW) on the unoriented hypercube",
     ["simpleWalk", "simpleWalk_isAdmissible"]),
    ("Example 1.2", "example", r"includes the following random walk on the (unoriented) connected",
     ["biasedWalk", "biasedWalk_isAdmissible"]),
    ("Theorem 1.3", "theorem", r"\label{th:BRD}", ["theorem_1_3", "theorem_1_3_conditional", "exists_process"]),
    ("Definition 2.1", "definition", r"\label{def.perc}",
     ["cubeEdges", "IsBondPercolation", "exists_percolation"]),
    ("Lemma 2.2", "lemma", r"\label{le:finally}", ["lemma_2_2"]),
    ("Lemma 2.3", "lemma", r"\label{le:McD2}", ["lemma_2_3"]),
    ("Lemma 2.4", "lemma", r"\label{le: GinFrag}", ["lemma_2_4"]),
    ("Lemma 2.5", "lemma", r"\label{co:impoimpo}", ["lemma_2_5"]),
    ("Definition 3.1", "definition", r"\label{def.Xtilde}", ["IsExtension"]),
    ("Definition 3.2", "definition", r"\label{rm:mb2}", ["IsGoodCluster", "eventJ"]),
    ("Lemma 3.3", "lemma", r"\label{lem.cluster}", ["lemma_3_3"]),
    ("Lemma 3.4", "lemma", r"\label{lem.Bk}", ["IsUncrowded", "lemma_3_4_corrected"]),
    ("Lemma 3.5", "lemma", r"\label{le:spe1}", ["lemma_3_5"]),
    ("Lemma 3.6", "lemma", r"\label{le:spe2}", ["lemma_3_6"]),
    ("Lemma 3.7", "lemma", r"\label{lem:mono}", ["conditionalEvent", "lemma_3_7"]),
]

# Theorems in the files with the restatements that are steps of their proofs.
AUXILIARY: set[str] = set()

DECLARATION = re.compile(r"^(?:noncomputable )?(?P<kind>def|abbrev|structure|theorem) (?P<name>\w+)")


def tex_lines() -> list[str]:
    """The lines of the manuscript up to the end of the document."""
    lines = TEX.read_text(encoding="utf-8").split("\n")
    return lines[:next(i for i, line in enumerate(lines) if line.startswith(r"\end{document}"))]


def passage(lines: list[str], start: int, end: int) -> dict:
    return {"file": "paper/main.tex", "first_line": start + 1, "last_line": end + 1,
            "text": "\n".join(lines[start:end + 1])}


def extract_passage(lines: list[str], first: str, last: str, name: str) -> dict:
    """The lines from the only match of `first` to the next match of `last`."""
    starts = [i for i, line in enumerate(lines) if re.search(first, line)]
    if len(starts) != 1:
        raise SystemExit(f"statement-check: {name}: {len(starts)} places in paper/main.tex "
                         "look like this passage, expected exactly one")
    end = next((i for i in range(starts[0], len(lines)) if re.search(last, lines[i])), None)
    if end is None:
        raise SystemExit(f"statement-check: {name}: the end of the passage was not found")
    return passage(lines, starts[0], end)


def extract_result(lines: list[str], kind: str, text: str, name: str) -> dict:
    """The environment that contains the text."""
    places = [i for i, line in enumerate(lines) if text in line]
    if len(places) != 1:
        raise SystemExit(f"statement-check: {name}: the text {text} occurs {len(places)} times")
    start = next(i for i in range(places[0], -1, -1) if f"\\begin{{{kind}}}" in lines[i])
    end = next(i for i in range(places[0], len(lines)) if f"\\end{{{kind}}}" in lines[i])
    return passage(lines, start, end)


def without_comments(text: str) -> str:
    """Replace the comments by spaces. Block comments can be nested."""
    out: list[str] = []
    depth = 0
    for match in re.finditer(r"/-|-/|--[^\n]*|\n|.", text):
        token = match.group(0)
        if token == "/-":
            depth += 1
        elif token == "-/" and depth:
            depth -= 1
        elif not depth and not token.startswith("--"):
            out.append(token)
            continue
        out.append("\n" if token == "\n" else " " * len(token))
    return "".join(out)


def declarations(path: str) -> dict[str, dict]:
    """The definitions of a file with their text, and the theorems with their statements.

    A statement ends at the `:=` before its proof, the first one outside of all brackets. A
    definition ends before the next empty line.
    """
    text = (ROOT / path).read_text(encoding="utf-8")
    code = without_comments(text)
    found: dict[str, dict] = {}
    for match in re.finditer(DECLARATION.pattern, code, re.M):
        start = match.start()
        if match.group("kind") == "theorem":
            depth, end = 0, None
            for token in re.finditer(r"[(\[{⟨⟦]|[)\]}⟩⟧]|:=", code[start:]):
                if token.group(0) == ":=":
                    if depth == 0:
                        end = start + token.end()
                        break
                else:
                    depth += 1 if token.group(0) in "([{⟨⟦" else -1
        else:
            blank = code.find("\n\n", start)
            end = len(code) if blank < 0 else blank
        found[match.group("name")] = {"file": path, "name": match.group("name"),
                                      "kind": match.group("kind"), "text": text[start:end].rstrip()}
    return found


def context(path: str) -> str:
    """The commands of a file that determine the meaning of the names and of the notation."""
    lines = without_comments((ROOT / path).read_text(encoding="utf-8")).split("\n")
    command = re.compile(r"(?:public |meta |all |noncomputable |@\[expose\] )*(?:import|open|variable|"
                         r"universe|namespace|section|end|include|omit|set_option|local|scoped)\b")
    out = []
    for i, line in enumerate(lines):
        if command.match(line):
            end = next((j for j in range(i + 1, len(lines)) if not lines[j].startswith(" ")),
                       len(lines))
            out += [part.rstrip() for part in lines[i:end] if part.strip()]
    return "\n".join(out)


def versions() -> dict[str, str]:
    """The versions of Lean and of the libraries."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    return {"lean": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
            **{package["name"]: package["rev"] for package in manifest["packages"]}}


def elaborated() -> dict[str, str]:
    """The digests of the statements and definitions after elaboration by Lean."""
    run = subprocess.run(["lake", "env", "lean", "scripts/print_statements.lean"], cwd=ROOT,
                         capture_output=True, text=True, encoding="utf-8", check=False)
    if run.returncode != 0:
        raise SystemExit("statement-check: scripts/print_statements.lean failed:\n"
                         + run.stdout[-2000:] + run.stderr[-2000:])
    digests = {}
    for line in run.stdout.splitlines():
        if line.startswith(("statement StatementCheck.", "definition StatementCheck.")):
            _, name, code = line.split(" ", 2)
            digests[name.removeprefix("StatementCheck.")] = \
                hashlib.sha256(code.encode("utf-8")).hexdigest()
    return digests


def current() -> list[dict]:
    lines = tex_lines()
    items = [(name, extract_passage(lines, first, last, name), lean)
             for name, first, last, lean in PASSAGES]
    items += [(name, extract_result(lines, kind, text, name), lean)
              for name, kind, text, lean in RESULTS]
    known = {name: entry for path in FILES for name, entry in declarations(path).items()}
    listed = [name for _, _, lean in items for name in lean]
    if len(listed) != len(set(listed)):
        raise SystemExit("statement-check: a Lean declaration belongs to two passages")
    missing = sorted(set(known) - set(listed) - AUXILIARY)
    if missing:
        raise SystemExit("statement-check: these declarations do not belong to a passage of the "
                         f"paper: {', '.join(missing)}")
    unknown = sorted((set(listed) | AUXILIARY) - set(known))
    if unknown:
        raise SystemExit(f"statement-check: there are no such declarations: {', '.join(unknown)}")
    digests = elaborated()
    result = []
    for name, paper, lean in items:
        entries = []
        for declaration in lean:
            if declaration not in digests:
                raise SystemExit(f"statement-check: Lean does not know {declaration}")
            entries.append({**known[declaration], "elaborated": digests[declaration]})
        result.append({"name": name, "paper": paper, "lean": entries})
    return sorted(result, key=lambda item: item["paper"]["first_line"])


def quoted_declarations() -> tuple[int, list[str]]:
    """Compare the Lean code in the document with the sources."""
    library = "\n\n".join(path.read_text(encoding="utf-8")
                          for name in ("RandomGames", "StatementCheck")
                          for path in sorted((ROOT / name).rglob("*.lean")))
    library = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", library, flags=re.M)
    blocks = re.findall(r"^```lean\n(.*?)^```", DOCUMENT.read_text(encoding="utf-8"), re.S | re.M)
    quoted = [code for block in blocks for code in block.strip().split("\n\n")]
    changed = [code.split("\n")[0] for code in quoted
               if not any("\n" + code + end in library for end in (" := by\n", " :=\n", "\n\n"))]
    return len(quoted), [f"docs/STATEMENT.md quotes Lean code that is not a complete statement or "
                         f"definition: {line}" for line in changed]


def main() -> int:
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--record", action="store_true",
                        help="store the current texts; only after a new comparison")
    args = parser.parse_args()
    items = current()
    contexts = {path: context(path) for path in FILES}
    if args.record:
        RECORD.write_text(json.dumps({"versions": versions(), "context": contexts,
                                      "statements": items}, indent=2, ensure_ascii=False) + "\n",
                          encoding="utf-8")
        print(f"recorded {len(items)} passages in {RECORD.relative_to(ROOT)}")
        return 0

    record = json.loads(RECORD.read_text(encoding="utf-8"))
    recorded = record["statements"]
    failures = []
    if record["versions"] != versions():
        failures.append("the version of Lean or of a library has changed since the comparison")
    for path, text in contexts.items():
        if record["context"].get(path) != text:
            failures.append(f"{path}: the imports, the opened namespaces or the variables have "
                            "changed since the comparison")
    if [item["name"] for item in recorded] != [item["name"] for item in items]:
        failures.append("the list of passages is different from the recorded one")
    for old, new in zip(recorded, items):
        name = new["name"]
        if old["paper"]["text"] != new["paper"]["text"]:
            failures.append(f"{name}: the text in paper/main.tex has changed since the comparison")
        elif old["paper"] != new["paper"]:
            failures.append(f"{name}: the text is unchanged but has moved to lines "
                            f"{new['paper']['first_line']}-{new['paper']['last_line']}; update the "
                            "links and run this script with --record")
        if [lean["name"] for lean in old["lean"]] != [lean["name"] for lean in new["lean"]]:
            failures.append(f"{name}: a Lean definition or restatement was added or removed")
            continue
        for old_lean, new_lean in zip(old["lean"], new["lean"]):
            if old_lean["elaborated"] != new_lean["elaborated"]:
                failures.append(f"{name}: the meaning of the Lean declaration {new_lean['name']} "
                                "has changed since the comparison")
            elif old_lean["text"] != new_lean["text"]:
                failures.append(f"{name}: the text of the Lean declaration {new_lean['name']} has "
                                "changed since the comparison")
    quoted, changed = quoted_declarations()
    failures += changed
    if quoted == 0:
        failures.append("docs/STATEMENT.md quotes no Lean code")
    if failures:
        for failure in failures:
            print(f"statement-check: {failure}", file=sys.stderr)
        print("Compare the statements again, update docs/STATEMENT.md, and record the new texts "
              "with --record.", file=sys.stderr)
        return 1
    kinds = [lean["kind"] for item in items for lean in item["lean"]]
    print(f"STATEMENT TEXTS OK ({len(items)} passages of the paper, {kinds.count('theorem')} Lean "
          f"theorems and {len(kinds) - kinds.count('theorem')} Lean definitions are those that were "
          f"compared, {quoted} quoted declarations are current)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
