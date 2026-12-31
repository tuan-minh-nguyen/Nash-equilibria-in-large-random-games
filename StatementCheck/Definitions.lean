module

public import Mathlib

/-! # The notions of the manuscript in terms of Mathlib

The statements of the manuscript are written out in the files `Theorems.lean` and `Lemmas.lean`. They use Mathlib and
the definitions in this file. These definitions follow the text of the manuscript and are written in terms of Mathlib:
this file does not import the library `RandomGames`. The other files of this directory contain the proofs that the
definitions agree with those of the library.

**Conventions.** The set of the players is `Fin N`. The strategies `0` and `1` are written as `false` and `true`, so
that the set `𝒱_N = {0, 1}^N` of the strategy profiles is `Fin N → Bool`. A partially oriented hypercube is described
by the set `H` of its oriented edges `(u, v)`; the other edges of the hypercube are unoriented. The Hamming distance is
`hammingDist` of Mathlib. Random variables are measurable functions on a probability space `(Ω, P)`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StatementCheck

/-! ### Games and the oriented hypercube (Section 1.3) -/

/-- The set `𝒱_N = {0, 1}^N` of the strategy profiles. It is the set of the vertices of the hypercube `ℋ_N`. -/
abbrev Vertex (N : ℕ) : Type := Fin N → Bool

section Game

variable {N : ℕ}

/-- The strategy profile `u^(i)`, which differs from `u` exactly in the action of the player `i`. -/
def change (u : Vertex N) (i : Fin N) : Vertex N := Function.update u i (!u i)

/-- The vertex `𝟎 = (0, 0, …, 0)`. -/
def zero (N : ℕ) : Vertex N := fun _ ↦ false

/-- Definition 1.1: the strategy profile `u` is a pure Nash equilibrium of the game with the payoff functions `g i`. -/
def IsPNE (g : Fin N → Vertex N → ℝ) (u : Vertex N) : Prop := ∀ i, g i (change u i) ≤ g i u

/-- The vertices `u` and `v` are neighbours, written `u ∼ v`: their Hamming distance is one. -/
def Adj (u v : Vertex N) : Prop := hammingDist u v = 1

/-- The set of the oriented edges of the partially oriented hypercube `H(Γ_N)` of a game: the edge between `u` and
`u^(i)` is oriented from `u` to `u^(i)` if and only if `g i u < g i u^(i)`. -/
def orientedEdges (g : Fin N → Vertex N → ℝ) : Set (Vertex N × Vertex N) :=
  {e | ∃ i, e.2 = change e.1 i ∧ g i e.1 < g i e.2}

/-- The set of the PNEs of a partially oriented hypercube: the vertices that are incident only to edges that are
unoriented or that point towards this vertex. -/
def pneSet (H : Set (Vertex N × Vertex N)) : Set (Vertex N) := {u | ∀ v, (u, v) ∉ H}

/-- The vertex `v` is accessible from `u` in the graph with the set `H` of oriented edges: there is an oriented path
`(x_0, …, x_k)` with `x_0 = u` and `x_k = v`. -/
def Accessible (H : Set (Vertex N × Vertex N)) (u v : Vertex N) : Prop :=
  ∃ (k : ℕ) (x : ℕ → Vertex N), x 0 = u ∧ x k = v ∧ ∀ i < k, (x i, x (i + 1)) ∈ H

/-- `T` is the set of the vertices of a trap: `T` has four or more elements, the induced oriented subgraph is strongly
connected, and no vertex outside of `T` is accessible from a vertex of `T`. -/
structure IsTrap (H : Set (Vertex N × Vertex N)) (T : Finset (Vertex N)) : Prop where
  four_le_card : 4 ≤ T.card
  strongly_connected : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Accessible {e ∈ H | e.1 ∈ T ∧ e.2 ∈ T} u v
  not_accessible : ∀ u ∈ T, ∀ v ∉ T, ¬Accessible H u v

/-- The set of all vertices of traps. -/
def trapVertices (H : Set (Vertex N × Vertex N)) : Set (Vertex N) := {v | ∃ T, IsTrap H T ∧ v ∈ T}

end Game

/-! ### Random games (Section 1.4) -/

section Random

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The payoffs `g i u` of the random game `Γ_N` are independent copies of a random variable `Z` with the law `ν`. -/
structure IsRandomGame (P : Measure Ω) (ν : Measure ℝ) (g : Fin N → Vertex N → Ω → ℝ) : Prop where
  measurable : ∀ i u, Measurable (g i u)
  indep : iIndepFun (fun a : Fin N × Vertex N ↦ g a.1 a.2) P
  law : ∀ i u, P.map (g i u) = ν

/-- The number `α = P(Z₁ = Z₂)`, where `Z₁` and `Z₂` are independent copies of `Z`. -/
noncomputable def alpha (ν : Measure ℝ) : ℝ := (ν.prod ν).real {z | z.1 = z.2}

/-- The number `β = (1 - α) / 2`. -/
noncomputable def beta (ν : Measure ℝ) : ℝ := (1 - alpha ν) / 2

/-- The random partially oriented hypercube of the random game. -/
def orientedCube (g : Fin N → Vertex N → Ω → ℝ) (ω : Ω) : Set (Vertex N × Vertex N) :=
  orientedEdges fun i u ↦ g i u ω

/-- The conditional probability measure `P_H` on the event that the random oriented hypercube `G` is equal to `H`. -/
noncomputable def quenched (P : Measure Ω) (G : Ω → Set (Vertex N × Vertex N)) (H : Set (Vertex N × Vertex N)) :
    Measure Ω := ProbabilityTheory.cond P {ω | G ω = H}

/-- Under the probability measure `Q` the process `X` is a time-homogeneous Markov chain with `X_0 = x₀` and with the
transition probabilities `p x y`. -/
structure IsMarkovChain (Q : Measure Ω) (X : ℕ → Ω → Vertex N) (x₀ : Vertex N) (p : Vertex N → Vertex N → ℝ) :
    Prop where
  start : Q {ω | X 0 ω = x₀} = 1
  step : ∀ (t : ℕ) (x : ℕ → Vertex N), Q {ω | ∀ s ≤ t, X s ω = x s} ≠ 0 →
    ProbabilityTheory.cond Q {ω | ∀ s ≤ t, X s ω = x s} {ω | X (t + 1) ω = x (t + 1)} =
      ENNReal.ofReal (p (x t) (x (t + 1)))

/-- The conditions in Assumption 1.2 on the transition probabilities `p x y` for a fixed outcome `H` of the oriented
hypercube. -/
structure IsAdmissible (κ₁ κ₂ : ℝ) (H : Set (Vertex N × Vertex N)) (p : Vertex N → Vertex N → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ p x y
  sum_eq_one : ∀ x, ∑ y, p x y = 1
  of_mem_pneSet : ∀ x ∈ pneSet H, p x x = 1
  adj : ∀ x ∉ pneSet H, ∀ y, p x y ≠ 0 → Adj x y
  le : ∀ x ∉ pneSet H, ∀ y, Adj x y → (x, y) ∈ H → κ₁ * (N : ℝ) ^ (-κ₂) ≤ p x y

/-- The conditions in Assumption 1.2 on the family `p H x y` of transition probabilities, for the possible outcomes `H` of
the random medium `G`: the conditions above hold, and for `y ∼ x` the number `p H x y` depends on `H` only through the
orientations of the edges that are incident to `x`. -/
structure AreTransitionProbabilities (P : Measure Ω) (κ₁ κ₂ : ℝ) (G : Ω → Set (Vertex N × Vertex N))
    (p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ) : Prop where
  admissible : ∀ H, P {ω | G ω = H} ≠ 0 → IsAdmissible κ₁ κ₂ H (p H)
  congr : ∀ H H', P {ω | G ω = H} ≠ 0 → P {ω | G ω = H'} ≠ 0 → ∀ x,
    (∀ y, Adj x y → ((x, y) ∈ H ↔ (x, y) ∈ H') ∧ ((y, x) ∈ H ↔ (y, x) ∈ H')) →
    ∀ y, Adj x y → p H x y = p H' x y

/-- Assumption 1.2 for the process `X` in the random medium `G`, with the constants `κ₁` and `κ₂`: for each possible outcome
`H` of `G`, the process is under `P_H` a time-homogeneous Markov chain that starts from `𝟎`, and its transition
probabilities satisfy the conditions above. -/
def SatisfiesAssumption (P : Measure Ω) (κ₁ κ₂ : ℝ) (G : Ω → Set (Vertex N × Vertex N)) (X : ℕ → Ω → Vertex N) :
    Prop :=
  ∃ p, AreTransitionProbabilities P κ₁ κ₂ G p ∧
    ∀ H, P {ω | G ω = H} ≠ 0 → IsMarkovChain (quenched P G H) X (zero N) (p H)

/-- Assumption 1.2, written with the conditional probabilities of the process as in the text of the manuscript. The conditions
on the transition probabilities from `x` concern only the vertices `x` and the times `t` for which `X_t = x` has a positive
probability under `P_H`. -/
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

/-! ### Hitting times and events with high probability (Section 1.5) -/

/-- The time `inf {t : x_t ∈ A}`, with the value `∞` if the path does not visit `A`. -/
noncomputable def hittingTime (A : Set (Vertex N)) (x : ℕ → Vertex N) : ℕ∞ := ⨅ (t : ℕ) (_ : x t ∈ A), (t : ℕ∞)

/-- The first hitting time `τ` of a PNE. -/
noncomputable def pneTime (G : Ω → Set (Vertex N × Vertex N)) (X : ℕ → Ω → Vertex N) (ω : Ω) : ℕ∞ :=
  hittingTime (pneSet (G ω)) fun t ↦ X t ω

/-- The first time `ξ` at which the process hits a trap. -/
noncomputable def trapTime (G : Ω → Set (Vertex N × Vertex N)) (X : ℕ → Ω → Vertex N) (ω : Ω) : ℕ∞ :=
  hittingTime (trapVertices (G ω)) fun t ↦ X t ω

/-- The sequence of events `(A_N)_{N ≥ 2}` holds with high probability: the sum of the probabilities of the complements
is finite. -/
def WithHighProbability (P : Measure Ω) (A : ℕ → Set Ω) : Prop := ∑' N : {N : ℕ // 2 ≤ N}, P (A N)ᶜ < ∞

end Random

/-! ### The transition probabilities in the examples (Section 1.5) -/

section Examples

variable {N : ℕ}

open scoped Classical in
/-- Example 1.1: the transition probabilities of the simple random walk on the hypercube, stopped at the PNEs. -/
noncomputable def simpleWalk (H : Set (Vertex N × Vertex N)) (x y : Vertex N) : ℝ :=
  if x ∈ pneSet H then (if y = x then 1 else 0) else if Adj x y then (N : ℝ)⁻¹ else 0

open scoped Classical in
/-- Example 1.2: when the process is not at a PNE, its transition probability from `x` to `y` is proportional to `lam` if
the edge is oriented from `x` to `y`, and proportional to `1 - lam` if it is oriented from `y` to `x`. -/
noncomputable def biasedWalk (lam : ℝ) (H : Set (Vertex N × Vertex N)) (x y : Vertex N) : ℝ :=
  if x ∈ pneSet H then (if y = x then 1 else 0)
  else (lam * (if (x, y) ∈ H then 1 else 0) + (1 - lam) * (if (y, x) ∈ H then 1 else 0)) /
    (lam * {z | (x, z) ∈ H}.ncard + (1 - lam) * {z | (z, x) ∈ H}.ncard)

/-- The conditions of Assumption 1.2 on the transition probabilities `p H x y` for the oriented hypercubes `H` of all
games with `N` players. -/
def IsAdmissibleFamily (κ₁ κ₂ : ℝ) (p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ) : Prop :=
  (∀ g : Fin N → Vertex N → ℝ, IsAdmissible κ₁ κ₂ (orientedEdges g) (p (orientedEdges g))) ∧
  ∀ g g' : Fin N → Vertex N → ℝ, ∀ x,
    (∀ y, Adj x y → ((x, y) ∈ orientedEdges g ↔ (x, y) ∈ orientedEdges g') ∧
      ((y, x) ∈ orientedEdges g ↔ (y, x) ∈ orientedEdges g')) →
    ∀ y, Adj x y → p (orientedEdges g) x y = p (orientedEdges g') x y

end Examples

/-! ### The oriented hypercube and bond percolation (Section 2) -/

section Percolation

variable {N : ℕ}

/-- The set of the vertices that are accessible from `𝟎`. -/
def fromZero (H : Set (Vertex N × Vertex N)) : Set (Vertex N) := {v | Accessible H (zero N) v} ∪ {zero N}

/-- The set of the vertices from which `𝟎` is accessible. -/
def toZero (H : Set (Vertex N × Vertex N)) : Set (Vertex N) := {v | Accessible H v (zero N)} ∪ {zero N}

/-- The set `ℰ_N` of the edges `{u, v}` of the hypercube. -/
def cubeEdges (N : ℕ) : Set (Sym2 (Vertex N)) := {e | ∃ u v, Adj u v ∧ e = s(u, v)}

/-- Definition 2.1: the random set `B` of the open edges is a bond percolation with parameter `β`: each edge is open
with probability `β` independently of the other edges. -/
structure IsBondPercolation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (B : Ω → Set (Sym2 (Vertex N))) : Prop where
  subset : ∀ ω, B ω ⊆ cubeEdges N
  measurableSet : ∀ e ∈ cubeEdges N, MeasurableSet {ω | e ∈ B ω}
  measure_mem : ∀ e ∈ cubeEdges N, P {ω | e ∈ B ω} = ENNReal.ofReal β
  indep : iIndepSet (fun e : cubeEdges N ↦ {ω | e.1 ∈ B ω}) P

/-- The sets `𝒬_1 = {𝟎}` and `𝒬_{k+1} = 𝒬_k ∪ {v ∈ 𝒬_k^c : ∃ u ∈ 𝒬_k, (v, u) ∈ H}`. The set `𝒬_{k+1}` is
`explored H k`. -/
def explored (H : Set (Vertex N × Vertex N)) : ℕ → Set (Vertex N)
  | 0 => {zero N}
  | k + 1 => explored H k ∪ {v | v ∉ explored H k ∧ ∃ u ∈ explored H k, (v, u) ∈ H}

/-- The percolations `ℬ_1, ℬ_2, …`, where `ℬ_1 = b` and `ℬ_{k+1}` is obtained from `ℬ_k` by updating all and only the
edges between `𝒬_k` and `𝒬_k^c`: for `u ∈ 𝒬_k` and `w ∈ 𝒬_k^c` with `u ∼ w` the edge `{u, w}` is open in `ℬ_{k+1}`
if `(w, u) ∈ H`, and closed otherwise. The percolation `ℬ_{k+1}` is `updated H b k`. -/
def updated (H : Set (Vertex N × Vertex N)) (b : Set (Sym2 (Vertex N))) : ℕ → Set (Sym2 (Vertex N))
  | 0 => b
  | k + 1 =>
    {e ∈ updated H b k | ¬∃ u ∈ explored H k, ∃ w ∉ explored H k, Adj u w ∧ e = s(u, w)} ∪
      {e | ∃ u ∈ explored H k, ∃ w ∉ explored H k, Adj u w ∧ e = s(u, w) ∧ (w, u) ∈ H}

/-- The percolation `ℬ_N^β = ℬ_{2^N}`. -/
def coupledPercolation (H : Set (Vertex N × Vertex N)) (b : Set (Sym2 (Vertex N))) : Set (Sym2 (Vertex N)) :=
  updated H b (2 ^ N - 1)

/-- The connected component of `v` in the percolation with the set `b` of open edges. -/
def component (b : Set (Sym2 (Vertex N))) (v : Vertex N) : Set (Vertex N) :=
  {w | (SimpleGraph.fromEdgeSet b).Reachable v w}

/-- `L` is the set of the vertices in a largest connected component of the percolation. -/
def IsLargestComponent (b : Set (Sym2 (Vertex N))) (L : Set (Vertex N)) : Prop :=
  (∃ v, L = component b v) ∧ ∀ v, (component b v).ncard ≤ L.ncard

/-- The ball `{u : d(u, v) ≤ r}`. -/
def ball (r : ℝ) (v : Vertex N) : Set (Vertex N) := {u | (hammingDist u v : ℝ) ≤ r}

/-- The number `m_β = ⌊(-log₂ (1 - β))⁻¹⌋`. -/
noncomputable def mBeta (β : ℝ) : ℕ := ⌊(-Real.logb 2 (1 - β))⁻¹⌋₊

/-- The collection `Abso_N` of the absorbing sets: the sets `{v}` for the PNEs `v`, and the sets of the vertices of the
traps. -/
def absorbingSets (H : Set (Vertex N × Vertex N)) : Set (Finset (Vertex N)) :=
  {U | (∃ v ∈ pneSet H, U = {v}) ∨ IsTrap H U}

/-- The collection `Abso*_N` of the absorbing sets with at most `m_β` elements. -/
def smallAbsorbingSets (β : ℝ) (H : Set (Vertex N × Vertex N)) : Set (Finset (Vertex N)) :=
  {U ∈ absorbingSets H | U.card ≤ mBeta β}

end Percolation

/-! ### Absorbing sets clustering together (Section 3.2) -/

section Cluster

variable {N : ℕ}

/-- The vertex `u` precedes `v` in the lexicographic order: `u_j = 0` and `v_j = 1` at the first index `j` where
`u_j ≠ v_j`. -/
def Precedes (u v : Vertex N) : Prop := ∃ j, u j = false ∧ v j = true ∧ ∀ i < j, u i = v i

/-- The vertex `v` is the designated vertex `des(U)` for the values `η` of the clocks: it has the smallest value of `η`
among the vertices of `U`. If several vertices of `U` have this value, then it is the smallest one in the lexicographic
order. -/
structure IsDesignated (η : Vertex N → ℝ) (U : Finset (Vertex N)) (v : Vertex N) : Prop where
  mem : v ∈ U
  le : ∀ w ∈ U, η v ≤ η w
  precedes : ∀ w ∈ U, η w = η v → w ≠ v → Precedes v w

/-- The set `𝒟` of the designated vertices of the elements of `Abso*_N`. -/
def designatedSet (β : ℝ) (H : Set (Vertex N × Vertex N)) (η : Vertex N → ℝ) : Set (Vertex N) :=
  {v | ∃ U ∈ smallAbsorbingSets β H, IsDesignated η U v}

/-- The set `W(D) = {u : d(u, D) ≤ m_β - 1}`. For the set `D = 𝒟` this is the set `Π_N`. -/
def neighbourhood (β : ℝ) (D : Set (Vertex N)) : Set (Vertex N) := {u | ∃ d ∈ D, hammingDist u d ≤ mBeta β - 1}

/-- The connected component `V(u)` of `Π_N` that contains `u`: the vertices that are joined to `u` by a path in `Π_N`. It is
empty if `u ∉ Π_N`. -/
def componentOf (β : ℝ) (D : Set (Vertex N)) (u : Vertex N) : Set (Vertex N) :=
  {v | ∃ (k : ℕ) (x : ℕ → Vertex N), x 0 = u ∧ x k = v ∧ (∀ i ≤ k, x i ∈ neighbourhood β D) ∧
    ∀ i < k, Adj (x i) (x (i + 1))}

/-- The order `x ≪_u y`: `d(x, u) < d(y, u)`, or `d(x, u) = d(y, u)` and `x` is smaller than `y` in the lexicographic
order. -/
def Closer (u x y : Vertex N) : Prop :=
  hammingDist x u < hammingDist y u ∨ hammingDist x u = hammingDist y u ∧ Precedes x y

/-- The set `𝒟^(u)` in (3.1). It consists of the first `min {j, m_β}` of the designated vertices `𝔡_1, …, 𝔡_j` in `V(u)`, in
the ascending order for `≪_u`: the designated vertices in `V(u)` that are preceded by less than `m_β` others. -/
def nearDesignated (β : ℝ) (D : Set (Vertex N)) (u : Vertex N) : Set (Vertex N) :=
  {d ∈ D ∩ componentOf β D u | {d' ∈ D ∩ componentOf β D u | Closer u d' d}.ncard < mBeta β}

/-- The cluster `𝒞(u) = {v : d(v, 𝒟^(u)) ≤ m_β - 1}` in (3.2). -/
def cluster (β : ℝ) (D : Set (Vertex N)) (u : Vertex N) : Set (Vertex N) := neighbourhood β (nearDesignated β D u)

/-- Definition 3.2: the cluster `𝒞(u)` is good if `d(𝒟^(u), 𝒟 \ 𝒟^(u)) ≥ 2 m_β`. -/
def IsGoodCluster (β : ℝ) (D : Set (Vertex N)) (u : Vertex N) : Prop :=
  ∀ d ∈ nearDesignated β D u, ∀ d' ∈ D \ nearDesignated β D u, 2 * mBeta β ≤ hammingDist d d'

/-- The times `S_0 = 0` and `S_{k+1} = inf {t > S_k : x_t ∈ Π_N \ ⋃_{j = 1}^k 𝒞(x_{S_j})}` for a path `x`. They can be
infinite. -/
structure AreDiscoveryTimes (β : ℝ) (D : Set (Vertex N)) (x : ℕ → Vertex N) (S : ℕ → ℕ∞) : Prop where
  zero : S 0 = 0
  succ : ∀ k, S (k + 1) = ⨅ (t : ℕ) (_ : S k < t ∧ x t ∈ neighbourhood β D ∧
    ∀ j, 1 ≤ j → j ≤ k → x t ∉ cluster β D (x (S j).toNat)), (t : ℕ∞)

/-- The number `q_N = ⌊exp ((log N)²)⌋`. -/
noncomputable def clusterNumber (N : ℕ) : ℕ := ⌊Real.exp (Real.log N ^ 2)⌋₊

/-- Each vertex has at most `m_β` neighbours with at most `2 m_β` outgoing edges. (This event is used in the corrected
version of Lemma 3.4.) -/
def IsUncrowded (β : ℝ) (H : Set (Vertex N × Vertex N)) : Prop :=
  ∀ x, {y | Adj x y ∧ {z | (y, z) ∈ H}.ncard ≤ 2 * mBeta β}.ncard ≤ mBeta β

section Extension

variable {Ω : Type*} [MeasurableSpace Ω]

open scoped Classical in
/-- Definition 3.1: the extension `X̃`. Given the oriented hypercube `G` and the set `𝒟` of the designated vertices, the
process `X̃` moves with the transition probabilities `p H x y` of the process `X` until it hits a designated vertex, and like
the simple random walk on the hypercube afterwards. The process is described by this conditional law. The manuscript
constructs it from the process `X` and from exponential clocks. -/
structure IsExtension (P : Measure Ω) (G : Ω → Set (Vertex N × Vertex N)) (D : Ω → Set (Vertex N))
    (p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ) (X : ℕ → Ω → Vertex N) : Prop where
  start : ∀ H A, P {ω | G ω = H ∧ D ω = A} ≠ 0 →
    ProbabilityTheory.cond P {ω | G ω = H ∧ D ω = A} {ω | X 0 ω = zero N} = 1
  step : ∀ H A, P {ω | G ω = H ∧ D ω = A} ≠ 0 → ∀ (t : ℕ) (x : ℕ → Vertex N),
    ProbabilityTheory.cond P {ω | G ω = H ∧ D ω = A} {ω | ∀ s ≤ t, X s ω = x s} ≠ 0 →
    ProbabilityTheory.cond (ProbabilityTheory.cond P {ω | G ω = H ∧ D ω = A}) {ω | ∀ s ≤ t, X s ω = x s}
      {ω | X (t + 1) ω = x (t + 1)} = ENNReal.ofReal (if ∃ s ≤ t, x s ∈ A then
        (if Adj (x t) (x (t + 1)) then (N : ℝ)⁻¹ else 0) else p H (x t) (x (t + 1)))

variable (β : ℝ) (G : Ω → Set (Vertex N × Vertex N)) (D : Ω → Set (Vertex N)) (X : ℕ → Ω → Vertex N)
  (S : ℕ → Ω → ℕ∞)

/-- The event `𝒥_k = {S_k < ∞} ∩ {𝒞(X̃_{S_k}) is good}`. -/
def eventJ (k : ℕ) : Set Ω := {ω | S k ω < ⊤ ∧ IsGoodCluster β (D ω) (X (S k ω).toNat ω)}

/-- The event `ℬ_k = {𝒟 ∩ 𝒞(X̃_{S_k}) ⊆ PNE_N}`. -/
def eventB (k : ℕ) : Set Ω := {ω | D ω ∩ cluster β (D ω) (X (S k ω).toNat ω) ⊆ pneSet (G ω)}

/-- The event `𝒜_k = {X̃_{S_k + m_β - 1} ∈ 𝒞(X̃_{S_k}) ∩ 𝒟}`. -/
def eventA (k : ℕ) : Set Ω :=
  {ω | X ((S k ω).toNat + (mBeta β - 1)) ω ∈ cluster β (D ω) (X (S k ω).toNat ω) ∩ D ω}

/-- The event `𝒢_k = ⋂_{i = 1}^k (𝒜_i^c ∩ ℬ_i ∩ 𝒥_i)`. -/
def eventG (k : ℕ) : Set Ω :=
  ⋂ i ∈ Finset.Icc 1 k, (eventA β D X S i)ᶜ ∩ eventB β G D X S i ∩ eventJ β D X S i

/-- The random variables in Section 3 for the game with `N` players. The clocks `η^v` are independent exponential random
variables with parameter `1` that are independent of the payoffs, `D` is the set `𝒟` of the designated vertices, `X` is the
extension `X̃` of a process that satisfies Assumption 1.2, and `S k` is the time `S_k`. -/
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

end Extension

end Cluster

/-! ### The appendix -/

/-- The event `H_s = {E[1_H 1_{Y = s} ∣ 𝒢] = P(Y = s)}` in Lemma 3.7. -/
noncomputable def conditionalEvent {Ω S : Type*} [MeasurableSpace Ω] (P : Measure Ω) (𝒢 : MeasurableSpace Ω)
    (Y : Ω → S) (H : Set Ω) (s : S) : Set Ω :=
  {ω | (P[fun ω ↦ H.indicator (1 : Ω → ℝ) ω * (Y ⁻¹' {s}).indicator (1 : Ω → ℝ) ω | 𝒢]) ω = P.real (Y ⁻¹' {s})}

end StatementCheck
