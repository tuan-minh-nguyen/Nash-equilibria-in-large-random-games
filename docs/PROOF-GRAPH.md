# The proof graph of the manuscript

This file is generated from `paper/main.tex` by `scripts/build_proof_graph.py`. An entry records that a proof of a result cites another result or a numbered equation. It describes the text of the manuscript and is not a verification of the proofs.

* 10 numbered results and 38 numbered equations.
* 49 citations of a result, the assumption, a definition or an equation in the proofs, each counted once per result.
* Unresolved references: 0.

## Dependencies between the results

| Result | Proof | Uses |
| --- | --- | --- |
| [Theorem 1.3](../paper/main.tex#L678) | [lines 1425–1456](../paper/main.tex#L1425) | Lemma 2.5, Lemma 3.5, Lemma 3.6 |
| [Lemma 2.2](../paper/main.tex#L758) | [lines 765–794](../paper/main.tex#L765) | — |
| [Lemma 2.3](../paper/main.tex#L806) | [lines 818–826](../paper/main.tex#L818) | Lemma 2.2 |
| [Lemma 2.4](../paper/main.tex#L842) | [lines 848–889](../paper/main.tex#L848) | Lemma 2.3 |
| [Lemma 2.5](../paper/main.tex#L894) | [lines 901–913](../paper/main.tex#L901) | Lemma 2.3, Lemma 2.4 |
| [Lemma 3.3](../paper/main.tex#L1028) | [lines 1033–1052](../paper/main.tex#L1033) | Lemma 2.3, Lemma 2.4, Lemma 2.5 |
| [Lemma 3.4](../paper/main.tex#L1061) | [lines 1084–1201](../paper/main.tex#L1084) | — |
| [Lemma 3.5](../paper/main.tex#L1212) | [lines 1220–1327](../paper/main.tex#L1220) | Lemma 3.3, Lemma 3.4 |
| [Lemma 3.6](../paper/main.tex#L1358) | [lines 1362–1422](../paper/main.tex#L1362) | Lemma 3.7 |
| [Lemma 3.7](../paper/main.tex#L1462) | [lines 1485–1544](../paper/main.tex#L1485) | — |

The use of a numbered equation counts as a use of the result in which it is stated or proved. The text outside of the proofs is not taken into account. In particular, the construction of the process in Section 3.1 and the definitions in Section 3.2 are not included.

## Citations in the proofs

| Proof of | Cites |
| --- | --- |
| Theorem 1.3 | Lemma 2.5, Lemma 3.5, Lemma 3.6, (3.22) |
| Lemma 2.2 | (2.1), (2.2), (2.3), (2.4), (2.5) |
| Lemma 2.3 | Lemma 2.2, (2.6), (2.7) |
| Lemma 2.4 | Lemma 2.3, (2.9), (2.10), (2.11), (2.12), (2.13), (2.14) |
| Lemma 2.5 | Lemma 2.3, Lemma 2.4 |
| Lemma 3.3 | Lemma 2.3, Lemma 2.4, Lemma 2.5, Definition 3.1, Definition 3.2, (3.3), (3.4), (3.5) |
| Lemma 3.4 | (2.8), (3.6), (3.7), (3.8), (3.9), (3.10), (3.11) |
| Lemma 3.5 | Lemma 3.3, Lemma 3.4, (3.12), (3.13), (3.14), (3.15), (3.16), (3.17) |
| Lemma 3.6 | Assumption 1.2, (3.18), (3.19), (3.20), Lemma 3.7 |
| Lemma 3.7 | — |

## Labelled items that are never cited

Definition 1.1, (1.2), Definition 2.1.
