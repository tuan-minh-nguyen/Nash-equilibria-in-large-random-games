# Finding pure Nash equilibria in large random games

[![Lean verification](https://github.com/tuan-minh-nguyen/Nash-equilibria-in-large-random-games/actions/workflows/verification.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/Nash-equilibria-in-large-random-games/actions/workflows/verification.yml)
[![Statement check](https://github.com/tuan-minh-nguyen/Nash-equilibria-in-large-random-games/actions/workflows/statements.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/Nash-equilibria-in-large-random-games/actions/workflows/statements.yml)

Lean formalisation of Theorem 1.3 of the paper
*Finding pure Nash equilibria in large random games* by
Andrea Collevecchio, [Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/)
and Ziwen Zhong, and of the lemmas in its proof.

[LaTeX](paper/main.tex) · [PDF](paper/main.pdf) · [arXiv](https://arxiv.org/abs/2406.09732v3)

The verification table follows the manuscript in `paper/main.tex`, version 3 on arXiv.

## Model

For $N\ge2$ let $\Gamma_N$ be a game with $N$ players, each of whom has the two strategies $0$ and $1$.
The payoffs $g_i(u)$ of the players $i=1,\dots,N$ for the strategy profiles
$u\in\mathcal V_N=\lbrace0,1\rbrace^N$ are independent copies of a real random variable $Z$. We set

```math
\alpha=\mathbb P(Z_1=Z_2),\qquad\beta=\frac{1-\alpha}2,
```

where $Z_1$ and $Z_2$ are independent copies of $Z$. Let $u^{(i)}$ be the profile that differs from
$u$ exactly in the strategy of the player $i$. The profile $u$ is a pure Nash equilibrium (PNE) if
$g_i(u)\ge g_i(u^{(i)})$ for every player $i$.

The game defines a partially oriented hypercube with the set of vertices $\mathcal V_N$. The edge
between $u$ and $u^{(i)}$ is oriented from $u$ to $u^{(i)}$ if $g_i(u)\lt g_i(u^{(i)})$, and it is not
oriented if the two payoffs are equal. The PNEs are the vertices without outgoing edges. A trap
is a strongly connected induced subgraph with at least four vertices such that no other vertex is
accessible from it.

For a fixed outcome $\overrightarrow H$ of the oriented hypercube, let $\mathbf X^{(N)}=(X_t)$ be a
time-homogeneous Markov chain on $\mathcal V_N$ that starts from $\mathbf 0=(0,\dots,0)$. We write
$P_{\overrightarrow H}$ for its quenched law.

**Assumption 1.2.** The PNEs are absorbing states. From any other vertex the process moves to a
neighbour, and there are positive constants $\kappa_1$ and $\kappa_2$, which do not depend on $N$, such that

```math
P_{\overrightarrow H}(X_{t+1}=y\mid X_t=x)\ge\kappa_1N^{-\kappa_2}\quad\text{if }(x,y)\in\overrightarrow H.
```

The transition probabilities from $x$ depend on $\overrightarrow H$ only through the orientations of the
edges that are incident to $x$.

This class contains the best response dynamics, which follows an outgoing edge that is chosen
uniformly at random, and the simple random walk on the hypercube, stopped at the PNEs.

## Theorem 1.3 — An equilibrium is hit before any trap

Let $\tau^{(N)}$ be the first time at which $\mathbf X^{(N)}$ hits a PNE, and let $\xi^{(N)}$ be the first time
at which it hits a vertex of a trap. Suppose that $\alpha\in(0,1)$ and that Assumption 1.2 holds. Then

```math
\sum_{N\ge2}\mathbb P\big(\tau^{(N)}\ge\xi^{(N)}\big)<\infty.
```

Consequently, almost surely there is a random $N_0$ such that for every $N\ge N_0$ the process
$\mathbf X^{(N)}$ hits a PNE before it hits any trap. The games and the processes for different $N$ can
depend on each other in an arbitrary way.

The Lean proof gives a rate: there is $\theta\in(0,1)$, which depends only on the law of $Z$, $\kappa_1$ and
$\kappa_2$, such that $\mathbb P(\tau^{(N)}\ge\xi^{(N)})\le\theta^N$ for all sufficiently large $N$
([`exists_expSmall_not_hitsPNEFirst`](RandomGames/Main/Theorem.lean)).

## Verification

We use Lean 4.33.1 with the dependencies pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

Theorem 1.3 is formalised in full, without any assumption that is not in the manuscript. The Lean
proof follows the arguments of the manuscript. In Section 3 some places of the text need a correction,
and the Lean proof contains the corrected versions. In particular, Lemma 3.4 is proved in a modified form,
and Lemma 3.6 with one more event in the condition. The corrections, and the proofs of the results that
the manuscript cites from the literature, are described in
[docs/PROOF.md](docs/PROOF.md#differences-from-the-manuscript). This document also lists the Lean declarations for
the individual steps of the proofs.

The library contains no `sorry`, project-defined axioms or `native_decide`.

For the exact statements and their comparison with the manuscript, see
[docs/STATEMENT.md](docs/STATEMENT.md). The [proof graph](docs/PROOF-GRAPH.md)
records textual dependencies in the manuscript, not verification of the proofs.

### Verification status

**Formalised** denotes a verified Lean proof. **Formalised with a correction** denotes a verified Lean proof of a statement that differs from the manuscript; the difference is described in the linked section. The correspondence between the manuscript and Lean is an agent review, not a machine check of the manuscript prose. The statement of the theorem in terms of Mathlib is in [Theorems.lean](StatementCheck/Theorems.lean), and those of the lemmas are in [Lemmas.lean](StatementCheck/Lemmas.lean).

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.3 · An equilibrium is hit before any trap](paper/main.tex#L678) | **Formalised**. [Theorem](RandomGames/Main/Theorem.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Sections 1.3 and 1.4 · Games, the oriented hypercube and random games](paper/main.tex#L356) | **Formalised**. [Definitions](StatementCheck/Definitions.lean) · [Hypercube](RandomGames/Cube/Basic.lean) · [Equilibria and traps](RandomGames/Orientation/Basic.lean) · [Independence of the orientations](RandomGames/Game/Payoff.lean) |
| [Assumption 1.2](paper/main.tex#L623) and [Examples 1.1](paper/main.tex#L634) and [1.2](paper/main.tex#L636) | **Formalised**. [Definitions](StatementCheck/Definitions.lean) · [Examples and existence of the processes](StatementCheck/Examples.lean). The simple random walk is stopped at the PNEs. |
| [Section 2 · Coupling with a bond percolation](paper/main.tex#L718) | **Formalised**. [Percolation](RandomGames/Percolation/Basic.lean) · [Coupling and (2.1)](RandomGames/Percolation/Coupling.lean) |
| [Lemma 2.2 · The largest component](paper/main.tex#L758) | **Formalised**. [Giant component](RandomGames/Percolation/Giant.lean) · [Lemma](RandomGames/Orientation/Fragment.lean) |
| [Lemma 2.3 · Vertices outside of the giant component](paper/main.tex#L806) | **Formalised**. [Vertices of low degree](RandomGames/Cube/LowDegree.lean) · [Lemma](RandomGames/Orientation/Fragment.lean) |
| [Lemma 2.4 · Absorbing sets and the giant component](paper/main.tex#L842) | **Formalised**. [Number of equilibria](RandomGames/Orientation/Count.lean) · [Lemma](RandomGames/Orientation/Fragment.lean) |
| [Lemma 2.5 · The size of the absorbing sets](paper/main.tex#L894) | **Formalised**. [Lemma and proof](RandomGames/Orientation/Fragment.lean) |
| [Section 3.1 · Strong construction of the process](paper/main.tex#L918) | **Formalised with a correction**: [the clocks are renewed in each step](docs/PROOF.md#corrections). [Exponential clocks](RandomGames/Process/Clock.lean) · [Markov property](RandomGames/Process/Chain.lean) · [General processes](RandomGames/Game/Transfer.lean) |
| [Section 3.2 · Designated vertices and clusters](paper/main.tex#L939) | **Formalised**. [Designated vertices](RandomGames/Cluster/Designated.lean) · [Clusters](RandomGames/Cluster/Basic.lean) · [Extension of the process](RandomGames/Process/Walk.lean) · [Discovery times](RandomGames/Cluster/Discovery.lean) |
| [Lemma 3.3 · The clusters are good](paper/main.tex#L1028) | **Formalised**. [Lemma and proof](RandomGames/Main/GoodClusters.lean) |
| [Lemma 3.4 · Traps are much rarer than equilibria](paper/main.tex#L1061) | **Formalised with a correction**: [the conditions on the event](docs/PROOF.md#corrections). [Comparison of traps and equilibria](RandomGames/Cluster/Switching.lean) · [Lemma](RandomGames/Cluster/Comparison.lean) |
| [Lemma 3.5 · The clusters contain only equilibria](paper/main.tex#L1212) | **Formalised**. [Lemma and proof](RandomGames/Main/OnlyEquilibria.lean) |
| [Lemma 3.6 · The probability to hit an equilibrium in a new cluster](paper/main.tex#L1358) | **Formalised with a correction**: [the starting point is not close to a designated vertex](docs/PROOF.md#corrections). [Change of the orientations](RandomGames/Cluster/Reorient.lean) · [Lemma](RandomGames/Main/HitEquilibrium.lean) |
| [Proof of Theorem 1.3](paper/main.tex#L1425) | **Formalised**. [Number of clusters](RandomGames/Analysis/ClusterNumber.lean) · [Proof](RandomGames/Main/Canonical.lean) |
| [Lemma 3.7 · Monotonicity of conditional probabilities](paper/main.tex#L1462) | **Formalised**. [Lemma and proof](RandomGames/Probability/Monotone.lean) |

### External inputs

There are none: no theorem from the literature is assumed in Lean. The results that the manuscript cites are treated as follows.

| Result cited in the manuscript | Lean status |
| --- | --- |
| McDiarmid, Scott and Withers, *The component structure of dense random subgraphs of the hypercube*, Random Structures Algorithms **59** (2021), Theorem 2(a) ([proof of Lemma 2.3](paper/main.tex#L818)) | **Formalised** in the form that is used. [Giant.lean](RandomGames/Percolation/Giant.lean) |
| The same paper, Theorem 3 and inequality (2) ([proof of Lemma 2.2](paper/main.tex#L765)) | **Not needed**: Lemma 2.2 is [proved directly](RandomGames/Orientation/Fragment.lean). |
| The same paper, Lemma 9, the number of trees ([proof of Lemma 3.4](paper/main.tex#L1084)) | **Not needed**: a [polynomial bound](RandomGames/Cluster/Comparison.lean) for the number of small sets is sufficient. |
| Amiet, Collevecchio, Scarsini and Zhong, *Pure Nash equilibria and best-response dynamics in random games*, Math. Oper. Res. **46** (2021), Theorem 2, the number of PNEs ([proof of Lemma 2.4](paper/main.tex#L848), [proof of Lemma 3.3](paper/main.tex#L1033)) | **Formalised** in the form (2.11). [Count.lean](RandomGames/Orientation/Count.lean) |
| The first Borel–Cantelli lemma ([Section 1.5](paper/main.tex#L618)) | Contained in Mathlib. |

### What the badges report

| Badge | Confirmed by the workflow | Not confirmed |
| --- | --- | --- |
| [Lean verification](.github/workflows/verification.yml) | From a fresh checkout, Lean accepts every proof in the repository in two passes, and the proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. | That the theorems say the same as the manuscript. The compiled files of Mathlib are downloaded and not checked again. |
| [Statement check](.github/workflows/statements.yml) | Theorem 1.3 and the lemmas, written out in terms of Mathlib in [StatementCheck](StatementCheck/Theorems.lean), follow from the library. The passages of the manuscript, the text of these statements and definitions, and the meaning that Lean gives to them are the ones that were compared in [docs/STATEMENT.md](docs/STATEMENT.md). | The comparison itself. It was made by AI agents, as described [here](docs/STATEMENT.md#how-the-comparison-was-made), and can be repeated by reading the two texts. |

The second badge fails if one of the recorded passages of the manuscript or one of the statements
is changed. It presupposes the first one, which covers the proofs of the library.

### Reproducing the checks

With the pinned Lean toolchain installed, we run the following commands from the
repository root.

```bash
lake exe cache get
bash scripts/check_all.sh
bash scripts/check_statements.sh
```

```text
scripts/check_all.sh
  lake build --wfail                    both libraries, with warnings as errors
  scripts/check_sources.py              search for placeholders, options, attributes and new syntax
  scripts/check_library_root.py         every module is reachable from the roots
  scripts/axioms.lean                   an axiom scan over the whole repository
  scripts/kernel_replay.sh              a second pass of the kernel over all compiled proofs
  scripts/build_proof_graph.py          the proof graph against the manuscript
  scripts/check_doc_links.py            links to files and to lines of the manuscript
  scripts/check_markdown_math.py        formulas in the documents
  scripts/check_declarations.py         the declarations named in the documents exist

scripts/check_statements.sh
  lake build --wfail StatementCheck     the statements, with warnings as errors
  scripts/check_sources.py              as above
  scripts/statement_check.lean          the statements use Mathlib and Definitions.lean only and
                                        follow from the library, and the proof of Theorem 1.3 uses
                                        the lemmas
  scripts/kernel_replay.sh              a second pass of the kernel over the statements
  scripts/check_statements.py           the compared texts and their meaning are unchanged
  scripts/print_statements.lean         the statements as Lean understands them, for the last check
```

## Repository layout

| | |
| --- | --- |
| `paper/` | the manuscript, `main.tex` with its bibliography and `main.pdf` |
| `RandomGames/` | the Lean library: the hypercube, percolation, the oriented hypercube, clusters, the process, and the proof of Theorem 1.3 |
| `StatementCheck/` | the statements of the manuscript in terms of Mathlib, and the examples |
| `docs/` | the statements and their comparison with the manuscript, the steps of the proofs in Lean, and the proof graph |
| `scripts/` | the checks, with `check_all.sh` and `check_statements.sh` to run them |

## Licence

Apache-2.0; see [LICENSE](LICENSE) and
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
