# The statements of the manuscript in Lean

Source: [paper/main.tex](../paper/main.tex). This document quotes the Lean statement of Theorem 1.3 and compares it, and the Lean statements of the lemmas, with the manuscript. The proofs are described in [PROOF.md](PROOF.md).

The files [Theorems.lean](../StatementCheck/Theorems.lean) and [Lemmas.lean](../StatementCheck/Lemmas.lean) contain the numbered statements of the manuscript, Lemmas 3.4 and 3.6 in a modified form. They use Mathlib and the definitions in [Definitions.lean](../StatementCheck/Definitions.lean), which follow the text of the manuscript and use only Mathlib. The library `RandomGames`, which contains the proofs, describes the orientations of the edges by the numbers $1$, $-1$ and $0$. Lean checks that the statements in `StatementCheck/` follow from the theorems of the library. Hence only the statements and the definitions in these three files, and the examples in [Examples.lean](../StatementCheck/Examples.lean), have to be compared with the manuscript.

## The model

The set of the players is `Fin N`, and the strategies $0$ and $1$ are written as `false` and `true`. Hence the set $\mathcal V_N=\lbrace0,1\rbrace^N$ of the strategy profiles is `Fin N → Bool`. The Hamming distance is `hammingDist` of Mathlib. A partially oriented hypercube is described by the set `H` of its oriented edges `(u, v)`; all other edges are not oriented. Random variables are measurable functions on a probability space `(Ω, P)`. The probability of an event `A` is `P A` with values in $[0,\infty]$, or `P.real A` as a real number.

### Games and the oriented hypercube

[Definition 1.1](../paper/main.tex#L365), and the [oriented hypercube](../paper/main.tex#L404), the [accessible vertices](../paper/main.tex#L406) and the [traps](../paper/main.tex#L409) in Section 1.3:

```lean
abbrev Vertex (N : ℕ) : Type := Fin N → Bool

def change (u : Vertex N) (i : Fin N) : Vertex N := Function.update u i (!u i)

def zero (N : ℕ) : Vertex N := fun _ ↦ false

def IsPNE (g : Fin N → Vertex N → ℝ) (u : Vertex N) : Prop := ∀ i, g i (change u i) ≤ g i u

def Adj (u v : Vertex N) : Prop := hammingDist u v = 1

def orientedEdges (g : Fin N → Vertex N → ℝ) : Set (Vertex N × Vertex N) :=
  {e | ∃ i, e.2 = change e.1 i ∧ g i e.1 < g i e.2}

def pneSet (H : Set (Vertex N × Vertex N)) : Set (Vertex N) := {u | ∀ v, (u, v) ∉ H}

def Accessible (H : Set (Vertex N × Vertex N)) (u v : Vertex N) : Prop :=
  ∃ (k : ℕ) (x : ℕ → Vertex N), x 0 = u ∧ x k = v ∧ ∀ i < k, (x i, x (i + 1)) ∈ H

structure IsTrap (H : Set (Vertex N × Vertex N)) (T : Finset (Vertex N)) : Prop where
  four_le_card : 4 ≤ T.card
  strongly_connected : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Accessible {e ∈ H | e.1 ∈ T ∧ e.2 ∈ T} u v
  not_accessible : ∀ u ∈ T, ∀ v ∉ T, ¬Accessible H u v

def trapVertices (H : Set (Vertex N × Vertex N)) : Set (Vertex N) := {v | ∃ T, IsTrap H T ∧ v ∈ T}
```

### Random games and Assumption 1.2

The [random games](../paper/main.tex#L596), the [quenched law](../paper/main.tex#L606) and [Assumption 1.2](../paper/main.tex#L623). In Mathlib `iIndepFun` means that the random variables are independent, `P.map Z` is the law of the random variable `Z`, and `ProbabilityTheory.cond P A` is the conditional probability measure $P(\cdot\mid A)$. If $P(A)=0$, then it is the measure zero.

```lean
structure IsRandomGame (P : Measure Ω) (ν : Measure ℝ) (g : Fin N → Vertex N → Ω → ℝ) : Prop where
  measurable : ∀ i u, Measurable (g i u)
  indep : iIndepFun (fun a : Fin N × Vertex N ↦ g a.1 a.2) P
  law : ∀ i u, P.map (g i u) = ν

noncomputable def alpha (ν : Measure ℝ) : ℝ := (ν.prod ν).real {z | z.1 = z.2}

noncomputable def beta (ν : Measure ℝ) : ℝ := (1 - alpha ν) / 2

def orientedCube (g : Fin N → Vertex N → Ω → ℝ) (ω : Ω) : Set (Vertex N × Vertex N) :=
  orientedEdges fun i u ↦ g i u ω

noncomputable def quenched (P : Measure Ω) (G : Ω → Set (Vertex N × Vertex N)) (H : Set (Vertex N × Vertex N)) :
    Measure Ω := ProbabilityTheory.cond P {ω | G ω = H}

structure IsMarkovChain (Q : Measure Ω) (X : ℕ → Ω → Vertex N) (x₀ : Vertex N) (p : Vertex N → Vertex N → ℝ) :
    Prop where
  start : Q {ω | X 0 ω = x₀} = 1
  step : ∀ (t : ℕ) (x : ℕ → Vertex N), Q {ω | ∀ s ≤ t, X s ω = x s} ≠ 0 →
    ProbabilityTheory.cond Q {ω | ∀ s ≤ t, X s ω = x s} {ω | X (t + 1) ω = x (t + 1)} =
      ENNReal.ofReal (p (x t) (x (t + 1)))

structure IsAdmissible (κ₁ κ₂ : ℝ) (H : Set (Vertex N × Vertex N)) (p : Vertex N → Vertex N → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ p x y
  sum_eq_one : ∀ x, ∑ y, p x y = 1
  of_mem_pneSet : ∀ x ∈ pneSet H, p x x = 1
  adj : ∀ x ∉ pneSet H, ∀ y, p x y ≠ 0 → Adj x y
  le : ∀ x ∉ pneSet H, ∀ y, Adj x y → (x, y) ∈ H → κ₁ * (N : ℝ) ^ (-κ₂) ≤ p x y

structure AreTransitionProbabilities (P : Measure Ω) (κ₁ κ₂ : ℝ) (G : Ω → Set (Vertex N × Vertex N))
    (p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ) : Prop where
  admissible : ∀ H, P {ω | G ω = H} ≠ 0 → IsAdmissible κ₁ κ₂ H (p H)
  congr : ∀ H H', P {ω | G ω = H} ≠ 0 → P {ω | G ω = H'} ≠ 0 → ∀ x,
    (∀ y, Adj x y → ((x, y) ∈ H ↔ (x, y) ∈ H') ∧ ((y, x) ∈ H ↔ (y, x) ∈ H')) →
    ∀ y, Adj x y → p H x y = p H' x y

def SatisfiesAssumption (P : Measure Ω) (κ₁ κ₂ : ℝ) (G : Ω → Set (Vertex N × Vertex N)) (X : ℕ → Ω → Vertex N) :
    Prop :=
  ∃ p, AreTransitionProbabilities P κ₁ κ₂ G p ∧
    ∀ H, P {ω | G ω = H} ≠ 0 → IsMarkovChain (quenched P G H) X (zero N) (p H)
```

### Hitting times and events with high probability

The [hitting times](../paper/main.tex#L660) $\tau^{(N)}$ and $\xi^{(N)}$ and the [events with high probability](../paper/main.tex#L666). The type `ℕ∞` consists of the numbers $0,1,2,\dots$ and $\infty$, and the infimum of the empty set is $\infty$.

```lean
noncomputable def hittingTime (A : Set (Vertex N)) (x : ℕ → Vertex N) : ℕ∞ := ⨅ (t : ℕ) (_ : x t ∈ A), (t : ℕ∞)

noncomputable def pneTime (G : Ω → Set (Vertex N × Vertex N)) (X : ℕ → Ω → Vertex N) (ω : Ω) : ℕ∞ :=
  hittingTime (pneSet (G ω)) fun t ↦ X t ω

noncomputable def trapTime (G : Ω → Set (Vertex N × Vertex N)) (X : ℕ → Ω → Vertex N) (ω : Ω) : ℕ∞ :=
  hittingTime (trapVertices (G ω)) fun t ↦ X t ω

def WithHighProbability (P : Measure Ω) (A : ℕ → Set Ω) : Prop := ∑' N : {N : ℕ // 2 ≤ N}, P (A N)ᶜ < ∞
```

## Theorem 1.3

> Let $\alpha\in(0,1)$, i.e., $\beta\in(0,1/2)$. Assume that for each $N$, the quenched law of the process $\mathbf X^{(N)}$ satisfies Assumption 1.2. Then the sequence of events $\lbrace\tau^{(N)}\lt\xi^{(N)}\rbrace_{N\ge2}$ holds w.h.p. Consequently, almost surely there exists a random $N_0$ such that for every $N\ge N_0$, the process $\mathbf X^{(N)}$ hits a PNE before hitting any trap.

```lean
theorem theorem_1_3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) (g : ∀ N, Fin N → Vertex N → Ω → ℝ)
    (hg : ∀ N, 2 ≤ N → IsRandomGame P ν (g N)) (X : ∀ N, ℕ → Ω → Vertex N)
    (hX : ∀ N, 2 ≤ N → ∀ t, Measurable (X N t)) (κ₁ κ₂ : ℝ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (h : ∀ N, 2 ≤ N → SatisfiesAssumption P κ₁ κ₂ (orientedCube (g N)) (X N)) :
    WithHighProbability P (fun N ↦ {ω | pneTime (orientedCube (g N)) (X N) ω < trapTime (orientedCube (g N)) (X N) ω}) ∧
      ∀ᵐ ω ∂P, ∃ N₀ ≥ 2, ∀ N ≥ N₀,
        pneTime (orientedCube (g N)) (X N) ω < trapTime (orientedCube (g N)) (X N) ω
```

The first assertion is that $\sum_{N\ge2}\mathbb P(\tau^{(N)}\ge\xi^{(N)})\lt\infty$, and `∀ᵐ ω ∂P` means "almost surely".

### Assumption 1.2 with conditional probabilities

In the text of Assumption 1.2 the transition probabilities are the conditional probabilities $P_{\overrightarrow H}(X_t=y\mid X_{t-1}=x)$. They are defined only if $X_{t-1}=x$ has a positive probability under $P_{\overrightarrow H}$. The following definition contains the conditions of the assumption for these conditional probabilities.

```lean
structure SatisfiesConditionalAssumption (P : Measure Ω) (κ₁ κ₂ : ℝ) (G : Ω → Set (Vertex N × Vertex N))
    (X : ℕ → Ω → Vertex N) : Prop where
  start : ∀ H, P {ω | G ω = H} ≠ 0 → quenched P G H {ω | X 0 ω = zero N} = 1
  markov : ∀ H, P {ω | G ω = H} ≠ 0 → ∀ (t : ℕ) (x : ℕ → Vertex N), quenched P G H {ω | ∀ s ≤ t, X s ω = x s} ≠ 0 →
    ∀ y, ProbabilityTheory.cond (quenched P G H) {ω | ∀ s ≤ t, X s ω = x s} {ω | X (t + 1) ω = y} =
      ProbabilityTheory.cond (quenched P G H) {ω | X t ω = x t} {ω | X (t + 1) ω = y}
  homogeneous : ∀ H, P {ω | G ω = H} ≠ 0 → ∀ t t' x, quenched P G H {ω | X t ω = x} ≠ 0 →
    quenched P G H {ω | X t' ω = x} ≠ 0 → ∀ y,
    ProbabilityTheory.cond (quenched P G H) {ω | X t ω = x} {ω | X (t + 1) ω = y} =
      ProbabilityTheory.cond (quenched P G H) {ω | X t' ω = x} {ω | X (t' + 1) ω = y}
  of_mem_pneSet : ∀ H, P {ω | G ω = H} ≠ 0 → ∀ t, ∀ x ∈ pneSet H, quenched P G H {ω | X t ω = x} ≠ 0 →
    ProbabilityTheory.cond (quenched P G H) {ω | X t ω = x} {ω | X (t + 1) ω = x} = 1
  adj : ∀ H, P {ω | G ω = H} ≠ 0 → ∀ t, ∀ x ∉ pneSet H, quenched P G H {ω | X t ω = x} ≠ 0 →
    ProbabilityTheory.cond (quenched P G H) {ω | X t ω = x} {ω | Adj (X (t + 1) ω) (X t ω)} = 1
  le : ∀ H, P {ω | G ω = H} ≠ 0 → ∀ t, ∀ x ∉ pneSet H, quenched P G H {ω | X t ω = x} ≠ 0 →
    ∀ y, Adj x y → (x, y) ∈ H → ENNReal.ofReal (κ₁ * (N : ℝ) ^ (-κ₂)) ≤
      ProbabilityTheory.cond (quenched P G H) {ω | X t ω = x} {ω | X (t + 1) ω = y}
  congr : ∀ H H', P {ω | G ω = H} ≠ 0 → P {ω | G ω = H'} ≠ 0 → ∀ t t' x, quenched P G H {ω | X t ω = x} ≠ 0 →
    quenched P G H' {ω | X t' ω = x} ≠ 0 →
    (∀ y, Adj x y → ((x, y) ∈ H ↔ (x, y) ∈ H') ∧ ((y, x) ∈ H ↔ (y, x) ∈ H')) →
    ∀ y, Adj x y → ProbabilityTheory.cond (quenched P G H) {ω | X t ω = x} {ω | X (t + 1) ω = y} =
      ProbabilityTheory.cond (quenched P G H') {ω | X t' ω = x} {ω | X (t' + 1) ω = y}
```

For random games with $\alpha\in(0,1)$ this condition is equivalent to `SatisfiesAssumption`, with the same constants ([`assumption_formulations`](../StatementCheck/Theorems.lean)). Hence Theorem 1.3 can also be stated in this form:

```lean
theorem theorem_1_3_conditional {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) (g : ∀ N, Fin N → Vertex N → Ω → ℝ)
    (hg : ∀ N, 2 ≤ N → IsRandomGame P ν (g N)) (X : ∀ N, ℕ → Ω → Vertex N)
    (hX : ∀ N, 2 ≤ N → ∀ t, Measurable (X N t)) (κ₁ κ₂ : ℝ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (h : ∀ N, 2 ≤ N → SatisfiesConditionalAssumption P κ₁ κ₂ (orientedCube (g N)) (X N)) :
    WithHighProbability P (fun N ↦ {ω | pneTime (orientedCube (g N)) (X N) ω < trapTime (orientedCube (g N)) (X N) ω}) ∧
      ∀ᵐ ω ∂P, ∃ N₀ ≥ 2, ∀ N ≥ N₀,
        pneTime (orientedCube (g N)) (X N) ω < trapTime (orientedCube (g N)) (X N) ω
```

## Definitions for the lemmas

### Section 2

The [sets of the vertices](../paper/main.tex#L721) that are accessible from $\mathbf 0$ or from which $\mathbf 0$ is accessible, [Definition 2.1](../paper/main.tex#L727), the [coupling](../paper/main.tex#L733), the [largest component](../paper/main.tex#L754), the [balls](../paper/main.tex#L796) and the number $m_\beta$ and the [absorbing sets](../paper/main.tex#L830). An unoriented edge is an unordered pair `s(u, v)` of vertices, and a percolation is described by the set of its open edges.

```lean
def fromZero (H : Set (Vertex N × Vertex N)) : Set (Vertex N) := {v | Accessible H (zero N) v} ∪ {zero N}

def toZero (H : Set (Vertex N × Vertex N)) : Set (Vertex N) := {v | Accessible H v (zero N)} ∪ {zero N}

def cubeEdges (N : ℕ) : Set (Sym2 (Vertex N)) := {e | ∃ u v, Adj u v ∧ e = s(u, v)}

structure IsBondPercolation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (B : Ω → Set (Sym2 (Vertex N))) : Prop where
  subset : ∀ ω, B ω ⊆ cubeEdges N
  measurableSet : ∀ e ∈ cubeEdges N, MeasurableSet {ω | e ∈ B ω}
  measure_mem : ∀ e ∈ cubeEdges N, P {ω | e ∈ B ω} = ENNReal.ofReal β
  indep : iIndepSet (fun e : cubeEdges N ↦ {ω | e.1 ∈ B ω}) P

def explored (H : Set (Vertex N × Vertex N)) : ℕ → Set (Vertex N)
  | 0 => {zero N}
  | k + 1 => explored H k ∪ {v | v ∉ explored H k ∧ ∃ u ∈ explored H k, (v, u) ∈ H}

def updated (H : Set (Vertex N × Vertex N)) (b : Set (Sym2 (Vertex N))) : ℕ → Set (Sym2 (Vertex N))
  | 0 => b
  | k + 1 =>
    {e ∈ updated H b k | ¬∃ u ∈ explored H k, ∃ w ∉ explored H k, Adj u w ∧ e = s(u, w)} ∪
      {e | ∃ u ∈ explored H k, ∃ w ∉ explored H k, Adj u w ∧ e = s(u, w) ∧ (w, u) ∈ H}

def coupledPercolation (H : Set (Vertex N × Vertex N)) (b : Set (Sym2 (Vertex N))) : Set (Sym2 (Vertex N)) :=
  updated H b (2 ^ N - 1)

def component (b : Set (Sym2 (Vertex N))) (v : Vertex N) : Set (Vertex N) :=
  {w | (SimpleGraph.fromEdgeSet b).Reachable v w}

def IsLargestComponent (b : Set (Sym2 (Vertex N))) (L : Set (Vertex N)) : Prop :=
  (∃ v, L = component b v) ∧ ∀ v, (component b v).ncard ≤ L.ncard

def ball (r : ℝ) (v : Vertex N) : Set (Vertex N) := {u | (hammingDist u v : ℝ) ≤ r}

noncomputable def mBeta (β : ℝ) : ℕ := ⌊(-Real.logb 2 (1 - β))⁻¹⌋₊

def absorbingSets (H : Set (Vertex N × Vertex N)) : Set (Finset (Vertex N)) :=
  {U | (∃ v ∈ pneSet H, U = {v}) ∨ IsTrap H U}

def smallAbsorbingSets (β : ℝ) (H : Set (Vertex N × Vertex N)) : Set (Finset (Vertex N)) :=
  {U ∈ absorbingSets H | U.card ≤ mBeta β}
```

### Section 3

The [designated vertices](../paper/main.tex#L940), the [clusters](../paper/main.tex#L949) in (3.1) and (3.2), [Definition 3.1](../paper/main.tex#L992), the [times](../paper/main.tex#L1005) $S_k$, [Definition 3.2](../paper/main.tex#L1015), the [number](../paper/main.tex#L1025) $q_N$, and the events $\mathscr B_k$ ([before Lemma 3.5](../paper/main.tex#L1205)), $\mathscr A_k$ and $\mathscr G_k$ ([before Lemma 3.6](../paper/main.tex#L1332)). The set `neighbourhood β D` is $W(D)$ in the [text before Lemma 3.4](../paper/main.tex#L1055), and for $D=\mathcal D$ it is $\Pi_N$. In the last definitions `D` is the random set $\mathcal D$, `X` is the process $\widetilde{\mathbf X}$, `G` is the random oriented hypercube, and `S k` is the time $S_k$.

```lean
def Precedes (u v : Vertex N) : Prop := ∃ j, u j = false ∧ v j = true ∧ ∀ i < j, u i = v i

structure IsDesignated (η : Vertex N → ℝ) (U : Finset (Vertex N)) (v : Vertex N) : Prop where
  mem : v ∈ U
  le : ∀ w ∈ U, η v ≤ η w
  precedes : ∀ w ∈ U, η w = η v → w ≠ v → Precedes v w

def designatedSet (β : ℝ) (H : Set (Vertex N × Vertex N)) (η : Vertex N → ℝ) : Set (Vertex N) :=
  {v | ∃ U ∈ smallAbsorbingSets β H, IsDesignated η U v}

def neighbourhood (β : ℝ) (D : Set (Vertex N)) : Set (Vertex N) := {u | ∃ d ∈ D, hammingDist u d ≤ mBeta β - 1}

def componentOf (β : ℝ) (D : Set (Vertex N)) (u : Vertex N) : Set (Vertex N) :=
  {v | ∃ (k : ℕ) (x : ℕ → Vertex N), x 0 = u ∧ x k = v ∧ (∀ i ≤ k, x i ∈ neighbourhood β D) ∧
    ∀ i < k, Adj (x i) (x (i + 1))}

def Closer (u x y : Vertex N) : Prop :=
  hammingDist x u < hammingDist y u ∨ hammingDist x u = hammingDist y u ∧ Precedes x y

def nearDesignated (β : ℝ) (D : Set (Vertex N)) (u : Vertex N) : Set (Vertex N) :=
  {d ∈ D ∩ componentOf β D u | {d' ∈ D ∩ componentOf β D u | Closer u d' d}.ncard < mBeta β}

def cluster (β : ℝ) (D : Set (Vertex N)) (u : Vertex N) : Set (Vertex N) := neighbourhood β (nearDesignated β D u)

def IsGoodCluster (β : ℝ) (D : Set (Vertex N)) (u : Vertex N) : Prop :=
  ∀ d ∈ nearDesignated β D u, ∀ d' ∈ D \ nearDesignated β D u, 2 * mBeta β ≤ hammingDist d d'

structure AreDiscoveryTimes (β : ℝ) (D : Set (Vertex N)) (x : ℕ → Vertex N) (S : ℕ → ℕ∞) : Prop where
  zero : S 0 = 0
  succ : ∀ k, S (k + 1) = ⨅ (t : ℕ) (_ : S k < t ∧ x t ∈ neighbourhood β D ∧
    ∀ j, 1 ≤ j → j ≤ k → x t ∉ cluster β D (x (S j).toNat)), (t : ℕ∞)

noncomputable def clusterNumber (N : ℕ) : ℕ := ⌊Real.exp (Real.log N ^ 2)⌋₊

structure IsExtension (P : Measure Ω) (G : Ω → Set (Vertex N × Vertex N)) (D : Ω → Set (Vertex N))
    (p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ) (X : ℕ → Ω → Vertex N) : Prop where
  start : ∀ H A, P {ω | G ω = H ∧ D ω = A} ≠ 0 →
    ProbabilityTheory.cond P {ω | G ω = H ∧ D ω = A} {ω | X 0 ω = zero N} = 1
  step : ∀ H A, P {ω | G ω = H ∧ D ω = A} ≠ 0 → ∀ (t : ℕ) (x : ℕ → Vertex N),
    ProbabilityTheory.cond P {ω | G ω = H ∧ D ω = A} {ω | ∀ s ≤ t, X s ω = x s} ≠ 0 →
    ProbabilityTheory.cond (ProbabilityTheory.cond P {ω | G ω = H ∧ D ω = A}) {ω | ∀ s ≤ t, X s ω = x s}
      {ω | X (t + 1) ω = x (t + 1)} = ENNReal.ofReal (if ∃ s ≤ t, x s ∈ A then
        (if Adj (x t) (x (t + 1)) then (N : ℝ)⁻¹ else 0) else p H (x t) (x (t + 1)))

def eventJ (k : ℕ) : Set Ω := {ω | S k ω < ⊤ ∧ IsGoodCluster β (D ω) (X (S k ω).toNat ω)}

def eventB (k : ℕ) : Set Ω := {ω | D ω ∩ cluster β (D ω) (X (S k ω).toNat ω) ⊆ pneSet (G ω)}

def eventA (k : ℕ) : Set Ω :=
  {ω | X ((S k ω).toNat + (mBeta β - 1)) ω ∈ cluster β (D ω) (X (S k ω).toNat ω) ∩ D ω}

def eventG (k : ℕ) : Set Ω :=
  ⋂ i ∈ Finset.Icc 1 k, (eventA β D X S i)ᶜ ∩ eventB β G D X S i ∩ eventJ β D X S i
```

The structure `IsConstruction` collects the random variables that are fixed throughout Section 3. The predicate `IsUncrowded` occurs only in the corrected version of Lemma 3.4.

```lean
structure IsConstruction (P : Measure Ω) (β κ₁ κ₂ : ℝ) (g : Fin N → Vertex N → Ω → ℝ) (η : Vertex N → Ω → ℝ)
    (p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ) (D : Ω → Set (Vertex N)) (X : ℕ → Ω → Vertex N)
    (S : ℕ → Ω → ℕ∞) : Prop where
  clock_measurable : ∀ v, Measurable (η v)
  clock_indep : iIndepFun η P
  clock_law : ∀ v, P.map (η v) = expMeasure 1
  clock_indep_payoff : IndepFun (fun ω (a : Fin N × Vertex N) ↦ g a.1 a.2 ω) (fun ω v ↦ η v ω) P
  designated_eq : ∀ ω, D ω = designatedSet β (orientedCube g ω) fun v ↦ η v ω
  transition : AreTransitionProbabilities P κ₁ κ₂ (orientedCube g) p
  measurable : ∀ t, Measurable (X t)
  extension : IsExtension P (orientedCube g) D p X
  times : ∀ ω, AreDiscoveryTimes β (D ω) (fun t ↦ X t ω) fun k ↦ S k ω

def IsUncrowded (β : ℝ) (H : Set (Vertex N × Vertex N)) : Prop :=
  ∀ x, {y | Adj x y ∧ {z | (y, z) ∈ H}.ncard ≤ 2 * mBeta β}.ncard ≤ mBeta β
```

### The appendix and the examples

The event $H_s$ in [Lemma 3.7](../paper/main.tex#L1462), and the transition probabilities in [Example 1.1](../paper/main.tex#L634) and [Example 1.2](../paper/main.tex#L636). The predicate `IsAdmissibleFamily` describes the conditions of Assumption 1.2 on the transition probabilities for the oriented hypercubes of all games with $N$ players.

```lean
noncomputable def conditionalEvent {Ω S : Type*} [MeasurableSpace Ω] (P : Measure Ω) (𝒢 : MeasurableSpace Ω)
    (Y : Ω → S) (H : Set Ω) (s : S) : Set Ω :=
  {ω | (P[fun ω ↦ H.indicator (1 : Ω → ℝ) ω * (Y ⁻¹' {s}).indicator (1 : Ω → ℝ) ω | 𝒢]) ω = P.real (Y ⁻¹' {s})}

noncomputable def simpleWalk (H : Set (Vertex N × Vertex N)) (x y : Vertex N) : ℝ :=
  if x ∈ pneSet H then (if y = x then 1 else 0) else if Adj x y then (N : ℝ)⁻¹ else 0

noncomputable def biasedWalk (lam : ℝ) (H : Set (Vertex N × Vertex N)) (x y : Vertex N) : ℝ :=
  if x ∈ pneSet H then (if y = x then 1 else 0)
  else (lam * (if (x, y) ∈ H then 1 else 0) + (1 - lam) * (if (y, x) ∈ H then 1 else 0)) /
    (lam * {z | (x, z) ∈ H}.ncard + (1 - lam) * {z | (z, x) ∈ H}.ncard)

def IsAdmissibleFamily (κ₁ κ₂ : ℝ) (p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ) : Prop :=
  (∀ g : Fin N → Vertex N → ℝ, IsAdmissible κ₁ κ₂ (orientedEdges g) (p (orientedEdges g))) ∧
  ∀ g g' : Fin N → Vertex N → ℝ, ∀ x,
    (∀ y, Adj x y → ((x, y) ∈ orientedEdges g ↔ (x, y) ∈ orientedEdges g') ∧
      ((y, x) ∈ orientedEdges g ↔ (y, x) ∈ orientedEdges g')) →
    ∀ y, Adj x y → p (orientedEdges g) x y = p (orientedEdges g') x y
```

## Comparison with the manuscript

### Premises

The table contains every variable, hypothesis and instance argument of `theorem_1_3`. *Standing* means a standing assumption of Section 1.4 of the manuscript, *stated* means a premise that is stated in the theorem or in Assumption 1.2, *typing* means a declaration of the objects without mathematical content, and *reading* means that a passage of the manuscript is made precise.

| Argument in Lean | Class | Manuscript |
| --- | --- | --- |
| `Ω`, `[MeasurableSpace Ω]`, `P`, `[IsProbabilityMeasure P]` | standing | the [probability space](../paper/main.tex#L596) $(\Omega,\mathcal F,\mathbb P)$ |
| `ν`, `[IsProbabilityMeasure ν]` | standing | the law of the random variable $Z$ |
| `hα` | stated | $\alpha\in(0,1)$ |
| `g`, `hg` | standing | for each $N\ge2$ the payoffs $g_i^{(N)}(u)$ are independent copies of $Z$ |
| `X`, `hX` | typing | $X_t^{(N)}$ is a random variable with values in $\mathcal V_N$ |
| `κ₁`, `κ₂`, `hκ₁`, `hκ₂` | stated | the positive constants $\kappa_1$ and $\kappa_2$ in Assumption 1.2, which do not depend on $N$ |
| `h` | stated | Assumption 1.2 for each $N\ge2$ |

The hypotheses `hg` and `h` are structures. Their fields are:

| Field | Class | Manuscript |
| --- | --- | --- |
| `IsRandomGame.measurable` | typing | the payoffs are random variables |
| `IsRandomGame.indep`, `IsRandomGame.law` | standing | the payoffs are independent copies of $Z$ |
| the transition probabilities `p H x y` in `SatisfiesAssumption` | reading | see "Transition probabilities" below |
| `IsMarkovChain.start` | stated | $P_{\overrightarrow H}(X_0=\mathbf 0)=1$ |
| `IsMarkovChain.step` | stated | the process is a time-homogeneous Markov chain |
| `IsAdmissible.nonneg`, `IsAdmissible.sum_eq_one` | typing | $p_{\overrightarrow H}(x,\cdot)$ is a probability vector |
| `IsAdmissible.of_mem_pneSet` | stated | if $x$ is a PNE, then the process stays at $x$ |
| `IsAdmissible.adj` | stated | otherwise the process moves to a neighbour |
| `IsAdmissible.le` | stated | the lower bound (1.2) |
| `AreTransitionProbabilities.congr` | stated | the probabilities for $y\sim x$ depend on $\overrightarrow H$ only through the orientations of the edges that are incident to $x$ |

There is no hypothesis on the dependence between the games, or between the processes, for different values of $N$.

### Readings

In the following places the text of the manuscript leaves a choice, or Lean needs a more precise formulation.

* **Transition probabilities.** Assumption 1.2 speaks of the transition probabilities of the chain, and [Section 3.1](../paper/main.tex#L918) starts from a transition matrix $p_{\overrightarrow H}(x,y)$ that satisfies the conditions for all vertices $x$. This is the formulation of `SatisfiesAssumption`. The conditions for the conditional probabilities, which exist only for the vertices that are visited, are equivalent to it, as described [above](#assumption-12-with-conditional-probabilities).
* **Traps.** A trap is an induced subgraph, so that it is determined by its set $T$ of vertices. In Lean the trap is this set. The oriented edges of the induced subgraph are the edges `(u, v) ∈ H` with `u ∈ T` and `v ∈ T`.
* **Hitting times.** The assertion $\tau^{(N)}\lt\xi^{(N)}$ is a comparison of elements of $\lbrace0,1,2,\dots,\infty\rbrace$. It implies that $\tau^{(N)}\lt\infty$. The process hits a trap when it hits one of its vertices.
* **High probability.** The events are defined for $N\ge2$, and the sum of the probabilities of their complements runs over these $N$.
* **The largest component** in [Lemma 2.2](../paper/main.tex#L758). There could be several components of the largest size. The Lean statement says that, with the given probability, each of them is equal to the set of the vertices from which $\mathbf 0$ is accessible. Hence there is only one.
* **Connected components.** The set $V(u)$ consists of the vertices that are joined to $u$ by a path in $\Pi_N$. The [definition of connected sets](../paper/main.tex#L401) in Section 1.3 does not say that the vertices of the path belong to the set, but this is meant.
* **The extension** $\widetilde{\mathbf X}$ in [Definition 3.1](../paper/main.tex#L992) is characterised by its conditional law: given the oriented hypercube and the set $\mathcal D$, it moves with the transition probabilities $p_{\overrightarrow H}(x,y)$ until it hits $\mathcal D$, and like the simple random walk afterwards. The manuscript constructs it from the clocks; see the [first correction](PROOF.md#corrections) in PROOF.md. The lemmas hold for every process with this conditional law.

### Conventions

* **Large $N$.** `∀ᶠ N in atTop` means "for all sufficiently large $N$".
* **Conditional probabilities** given an event of probability zero are $0$ in Lean. They do not occur in the hypotheses, because each condition is imposed only if the event has a positive probability.
* **The number $m_\beta$** is a natural number, and $m_\beta\ge1$ for $\beta\in(0,1/2]$. Hence the subtraction in $m_\beta-1$ is the usual one.
* **Infinite times $S_k$.** The type of $S_k$ is `ℕ∞`, and `(S k ω).toNat` is $0$ if $S_k=\infty$. This value has no influence on the lemmas, because the events $\mathscr A_k$ and $\mathscr B_k$ occur in them only together with $\mathscr J_k$, which is a subset of $\lbrace S_k\lt\infty\rbrace$. If $S_k=\infty$, then $S_{k+1}=\infty$.
* **The cluster of a vertex** $u\notin\Pi_N$ is empty in Lean. In the manuscript it is defined only for $u\in\Pi_N$. The vertices $\widetilde X_{S_k}$ belong to $\Pi_N$ if $k\ge1$ and $S_k\lt\infty$.
* **The designated vertices.** If several vertices of an absorbing set have the smallest value of the clocks, then the first one in the lexicographic order is chosen, as in the manuscript.
* **The number of elements** of a finite set `A` is `A.card` or `A.ncard`.

### The lemmas

The table refers to [Lemmas.lean](../StatementCheck/Lemmas.lean). The corresponding theorems of the library are listed in [statement_check.lean](../scripts/statement_check.lean). In Section 3 the random variables are those in `IsConstruction`. The constants $\theta$, $\delta$, $K_1$ and $K_2$ do not depend on $N$, as in the manuscript. The bounds in the library depend only on $\beta$, $\kappa_1$ and $\kappa_2$.

| Manuscript | Lean | Remarks |
| --- | --- | --- |
| [The coupling](../paper/main.tex#L733) and (2.1) | [`coupling`](../StatementCheck/Lemmas.lean) | The statement is for $\mathcal B_N^\beta$. For each $\mathcal B_k$ see [`pr_coupled_eq`](../RandomGames/Percolation/Coupling.lean). |
| [Lemma 2.2](../paper/main.tex#L758) | [`lemma_2_2`](../StatementCheck/Lemmas.lean) | See "The largest component" above. The initial percolation for each $N$ is an arbitrary bond percolation that is independent of the payoffs. |
| [Lemma 2.3](../paper/main.tex#L806) | [`lemma_2_3`](../StatementCheck/Lemmas.lean) | none |
| [Lemma 2.4](../paper/main.tex#L842) | [`lemma_2_4`](../StatementCheck/Lemmas.lean) | none |
| [Lemma 2.5](../paper/main.tex#L894) | [`lemma_2_5`](../StatementCheck/Lemmas.lean) | none |
| [Lemma 3.3](../paper/main.tex#L1028) | [`lemma_3_3`](../StatementCheck/Lemmas.lean) | none |
| [Lemma 3.4](../paper/main.tex#L1061) | [`lemma_3_4_corrected`](../StatementCheck/Lemmas.lean) | **The statement differs from the manuscript**; see the [second correction](PROOF.md#corrections) in PROOF.md. The condition on the event $A$ is that it does not depend on the orientations of the edges at the traps whose designated vertices belong to $\mathfrak d^\ast$, as long as the set $\mathcal D$ is kept. The estimate holds up to an event of exponentially small probability that does not depend on $A$. |
| [Lemma 3.5](../paper/main.tex#L1212) | [`lemma_3_5`](../StatementCheck/Lemmas.lean) | none |
| [Lemma 3.6](../paper/main.tex#L1358) | [`lemma_3_6`](../StatementCheck/Lemmas.lean) | **The condition contains one more event**, $\lbrace\mathbf 0\notin\Pi_N\rbrace$, whose complement has an exponentially small probability; see the [third correction](PROOF.md#corrections) in PROOF.md. The estimate holds for large $N$, and it is stated for the case that the event in the condition has a positive probability. |
| [Lemma 3.7](../paper/main.tex#L1462) | [`lemma_3_7`](../StatementCheck/Lemmas.lean) | none |

### The examples

| Manuscript | Lean | Remarks |
| --- | --- | --- |
| [Example 1.1](../paper/main.tex#L634) | [`simpleWalk_isAdmissible`](../StatementCheck/Examples.lean) | Assumption 1.2 requires that the process stays at a PNE. Hence the simple random walk has to be stopped when it hits a PNE. This does not change the event $\lbrace\tau^{(N)}\lt\xi^{(N)}\rbrace$. The constants are $\kappa_1=\kappa_2=1$. |
| [Example 1.2](../paper/main.tex#L636) | [`biasedWalk_isAdmissible`](../StatementCheck/Examples.lean) | If $\lambda_N\ge\kappa_1N^{-\kappa_2}$, then Assumption 1.2 holds with the constants $\kappa_1$ and $\kappa_2+1$, since the denominator is at most $N$. For $\lambda_N=1$ this is the best response dynamics. |

### The hypotheses can be satisfied

* **The number $\alpha$.** For each $a\in[0,1]$ there is a law of the payoffs with $\alpha=a$ ([`exists_alpha_eq`](../StatementCheck/Examples.lean)).
* **Theorem 1.3.** For each law of the payoffs, and for all transition probabilities that satisfy the conditions in Assumption 1.2, there are random games and processes on one probability space that satisfy the hypotheses of the theorem ([`exists_process`](../StatementCheck/Examples.lean)). The transition probabilities can be those in Examples 1.1 and 1.2.
* **Lemma 2.2.** There are percolations that are independent of the payoffs ([`exists_percolation`](../StatementCheck/Examples.lean)).
* **Lemmas 3.3, 3.5 and 3.6.** Under the same conditions there are clocks $\eta^v$, processes $\widetilde{\mathbf X}$ and times $S_k$ that satisfy the hypotheses of the lemmas ([`exists_construction`](../StatementCheck/Examples.lean)).

### How the comparison was made

The comparison is a reading of the two texts and not a machine check. It was made on 31 December 2026 by AI agents, which were both instances of Claude.

The agent that wrote the Lean code compared the statements and the definitions with the manuscript. A second agent, which had not written the code, repeated the comparison for Theorem 1.3, for the lemmas and for the definitions, with the instruction to look for differences. It first read the text of each statement in the manuscript, and then the Lean version. It listed the premises of Theorem 1.3 together with the fields of the structures, and it found no premise that is not in the manuscript. It also wrote its own version of Theorem 1.3 in Lean, without the definitions of this repository, and its own version of Lemma 3.7, and it deduced both from the statements in this repository. It checked that the hypotheses are satisfied by the simple random walk and by the best response dynamics for payoffs that are $0$ or $1$ with probability $1/2$, and that the assertion is not trivial: there is a game with two players whose hypercube is a trap.

The second agent found no statement that disagrees with the manuscript, apart from Lemmas 3.4 and 3.6, whose differences are intended. Its other findings concerned explanations, references, the description of $\widetilde{\mathbf X}$ by its conditional law, and a missing example for $\alpha$. It also examined the [corrections](PROOF.md#corrections), confirmed them, and improved the reasons for two of them. After this review the following statements were added: `coupling`, `assumption_formulations` and `theorem_1_3_conditional`, `exists_alpha_eq` and `exists_percolation`. In a second pass the second agent compared these statements with the manuscript, and it checked that the expressions that Lean computes from the earlier statements and definitions had not changed. It also corrected several explanations in PROOF.md, in particular the examples that show why Lemma 3.4 and (3.15) need a correction.

These agents are instances of the same AI model, so that their readings are not fully independent. The record does not contain a comparison by a mathematician. For such a comparison the statements and the definitions quoted or linked above have to be read together with the corresponding passages of the manuscript.
