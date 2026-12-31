module

public import RandomGames.Orientation.Fragment
public import RandomGames.Probability.Monotone
public import StatementCheck.Estimates
public import StatementCheck.Extension
public import StatementCheck.Percolation

/-! # The lemmas of the manuscript

The statements of the numbered lemmas, and of the coupling in Section 2, in terms of Mathlib and of the definitions in
`Definitions.lean`. They are obtained from the theorems of the library `RandomGames`.

Two statements differ from the manuscript. If `m_β ≥ 4`, then Lemma 3.4 is false as it is printed, and
`lemma_3_4_corrected` is another statement, which has the same purpose. In `lemma_3_6` the condition contains one more event. The differences are described
in `docs/PROOF.md`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StatementCheck

/-! ### The oriented hypercube and bond percolation (Section 2) -/

section Hypercube

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
  [IsProbabilityMeasure ν] (g : ∀ N, Fin N → Vertex N → Ω → ℝ) (hg : ∀ N, 2 ≤ N → IsRandomGame P ν (g N))

include hg in
/-- **The coupling in Section 2, with (2.1).** Let `α ∈ [0, 1)`, that is, `β ∈ (0, 1/2]`, and let `B` be a bond percolation
with parameter `β` that is independent of the payoffs. Then the percolation `ℬ_N^β` that is obtained by the updates is again
a bond percolation with parameter `β`, and its connected component of `𝟎` is the set of the vertices from which `𝟎` is
accessible. -/
theorem coupling (hα : alpha ν ∈ Set.Ico (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) (B : Ω → Set (Sym2 (Vertex N)))
    (hB : IsBondPercolation P (beta ν) B) (hind : IndepFun (fun ω (a : Fin N × Vertex N) ↦ g N a.1 a.2 ω) B P) :
    IsBondPercolation P (beta ν) (fun ω ↦ coupledPercolation (orientedCube (g N) ω) (B ω)) ∧
      ∀ ω, component (coupledPercolation (orientedCube (g N) ω) (B ω)) (zero N) = toZero (orientedCube (g N) ω) := by
  have hg := hg N hN
  have h0 : 0 < beta ν := by rw [beta]; linarith [hα.2]
  have h1 : beta ν ≤ 1 / 2 := by rw [beta]; linarith [hα.1]
  have hsub : ∀ ω, coupledPercolation (orientedCube (g N) ω) (B ω) ⊆ cubeEdges N := fun ω ↦
    updated_subset (hB.subset ω) _
  have hstates : ∀ ω, states (coupledPercolation (orientedCube (g N) ω) (B ω)) =
      RandomGames.coupledPercolation (RandomGames.ofPayoff fun i u ↦ g N i u ω) (states (B ω)) := fun ω ↦ by
    rw [orientedCube_eq]
    exact states_coupledPercolation _
  constructor
  · have h4 : IndepFun (fun ω (a : Fin N × Vertex N) ↦ g N a.1 a.2 ω) (fun ω e ↦ states (B ω) e) P :=
      hind.comp measurable_id measurable_states
    have h5 := measurableSet_joint hg hB
    have h6 := measureReal_joint hg hB h4 h0.le h1 h0.le (by linarith)
    refine isBondPercolation_of_states hsub h0.le (by linarith) (fun c ↦ ?_) fun c ↦ ?_
    · have h7 : {ω | states (coupledPercolation (orientedCube (g N) ω) (B ω)) = c} =
          ⋃ z : RandomGames.Edge N → SignType × Bool,
            ⋃ (_ : RandomGames.coupledPercolation (fun e ↦ (z e).1) (fun e ↦ (z e).2) = c),
              {ω | (fun e ↦ (RandomGames.ofPayoff (fun i u ↦ g N i u ω) e, states (B ω) e)) = z} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, exists_eq_right', hstates]
      rw [h7]
      exact MeasurableSet.iUnion fun z ↦ MeasurableSet.iUnion fun _ ↦ h5 z
    · have h7 := RandomGames.ProbVec.measureReal_eq_pr _ h5 h6
        fun z ↦ RandomGames.coupledPercolation (fun e ↦ (z e).1) (fun e ↦ (z e).2) = c
      have h8 : {ω | states (coupledPercolation (orientedCube (g N) ω) (B ω)) = c} =
          {ω | RandomGames.coupledPercolation (RandomGames.ofPayoff fun i u ↦ g N i u ω) (states (B ω)) = c} := by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hstates]
      rw [h8]
      exact h7.trans (RandomGames.pr_coupled_eq h0.le h1 (2 ^ N - 1) c)
  · intro ω
    rw [component_eq (hsub ω), hstates]
    have h9 := RandomGames.cluster_coupledPercolation (RandomGames.ofPayoff fun i u ↦ g N i u ω) (states (B ω))
    rw [orientedCube_eq]
    exact (congrArg _ h9).trans toZero_edgeSet.symm

include hg in
/-- **Lemma 2.2.** Let `α ∈ [0, 1)`, that is, `β ∈ (0, 1/2]`. For each `N` let `B N` be a bond percolation with parameter
`β` that is independent of the payoffs, and let `ℬ_N^β` be the percolation that is obtained by the updates. There is
`θ ∈ (0, 1)` such that for all sufficiently large `N`, with a probability of at least `1 - θ^N`, the set of the vertices from
which `𝟎` is accessible is the largest connected component of `ℬ_N^β` (every connected component of maximal size is equal
to this set). -/
theorem lemma_2_2 (hα : alpha ν ∈ Set.Ico (0 : ℝ) 1) (B : ∀ N, Ω → Set (Sym2 (Vertex N)))
    (hB : ∀ N, 2 ≤ N → IsBondPercolation P (beta ν) (B N))
    (hind : ∀ N, 2 ≤ N → IndepFun (fun ω (a : Fin N × Vertex N) ↦ g N a.1 a.2 ω) (B N) P) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop,
      P.real {ω | ∃ L, IsLargestComponent (coupledPercolation (orientedCube (g N) ω) (B N ω)) L ∧
        L ≠ toZero (orientedCube (g N) ω)} ≤ θ ^ N := by
  have h0 : 0 < beta ν := by rw [beta]; linarith [hα.2]
  have h1 : beta ν ≤ 1 / 2 := by rw [beta]; linarith [hα.1]
  obtain ⟨θ, hθ, h2⟩ := RandomGames.expSmall_largestCluster_ne h0 h1
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [h2, eventually_ge_atTop 2] with N hN hN2
  refine le_trans (le_of_eq ?_) hN
  have h3 := hg N hN2
  have h4 : IndepFun (fun ω (a : Fin N × Vertex N) ↦ g N a.1 a.2 ω) (fun ω e ↦ states (B N ω) e) P :=
    (hind N hN2).comp measurable_id measurable_states
  refine Eq.trans ?_ (RandomGames.ProbVec.measureReal_eq_pr (P := P) _ (measurableSet_joint h3 (hB N hN2))
    (measureReal_joint h3 (hB N hN2) h4 h0.le h1 h0.le (by linarith)) _)
  congr 1
  ext ω
  have h5 : coupledPercolation (orientedCube (g N) ω) (B N ω) ⊆ cubeEdges N :=
    updated_subset ((hB N hN2).subset ω) _
  have h6 : states (coupledPercolation (orientedCube (g N) ω) (B N ω)) =
      RandomGames.coupledPercolation (RandomGames.ofPayoff fun i u ↦ g N i u ω) (states (B N ω)) := by
    rw [orientedCube_eq]
    exact states_coupledPercolation _
  have h7 : toZero (orientedCube (g N) ω) = RandomGames.toZero (RandomGames.ofPayoff fun i u ↦ g N i u ω) := by
    rw [orientedCube_eq]
    exact toZero_edgeSet
  constructor
  · rintro ⟨L, hL, hne⟩
    lift L to Finset (Vertex N) using Set.toFinite L
    rw [isLargestComponent_iff h5, h6] at hL
    exact ⟨L, hL, fun h ↦ hne (by rw [h7, h])⟩
  · rintro ⟨S, hS, hne⟩
    refine ⟨S, ?_, fun h ↦ hne (Finset.coe_injective (h.trans h7))⟩
    rw [isLargestComponent_iff h5, h6]
    exact hS

include hg in
/-- **Lemma 2.3.** Let `β ∈ (0, 1/2]`. There are `δ > 0` and `θ ∈ (0, 1)` such that for all sufficiently large `N`, with
probabilities of at least `1 - θ^N`, each ball of radius `δ N` contains at most `m_β` vertices from which `𝟎` is not
accessible, and at most `m_β` vertices that are not accessible from `𝟎`. -/
theorem lemma_2_3 (hα : alpha ν ∈ Set.Ico (0 : ℝ) 1) :
    ∃ δ > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N : ℕ in atTop,
      P.real {ω | ∃ v, mBeta (beta ν) < (ball (δ * N) v \ toZero (orientedCube (g N) ω)).ncard} ≤ θ ^ N ∧
      P.real {ω | ∃ v, mBeta (beta ν) < (ball (δ * N) v \ fromZero (orientedCube (g N) ω)).ncard} ≤ θ ^ N := by
  have h0 : 0 < beta ν := by rw [beta]; linarith [hα.2]
  have h1 : beta ν ≤ 1 / 2 := by rw [beta]; linarith [hα.1]
  obtain ⟨δ, hδ, h2, h3⟩ := RandomGames.expSmall_ball_sdiff h0 h1
  obtain ⟨θ₁, hθ₁, h4⟩ := exists_pow_bound_of_expSmall P ν g hg rfl h0.le h1 h2
  obtain ⟨θ₂, hθ₂, h5⟩ := exists_pow_bound_of_expSmall P ν g hg rfl h0.le h1 h3
  refine ⟨δ, hδ, max θ₁ θ₂, ⟨lt_max_of_lt_left hθ₁.1, max_lt hθ₁.2 hθ₂.2⟩, ?_⟩
  filter_upwards [h4, h5] with N h6 h7
  have h8 : 0 ≤ δ * (N : ℝ) := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) (h6.trans (pow_le_pow_left₀ hθ₁.1.le (le_max_left _ _) N))
    simp only [orientedCube_eq, toZero_edgeSet, ball_eq h8, ← Finset.coe_sdiff, Set.ncard_coe_finset]
    rfl
  · refine le_trans (le_of_eq ?_) (h7.trans (pow_le_pow_left₀ hθ₂.1.le (le_max_right _ _) N))
    simp only [orientedCube_eq, fromZero_edgeSet, ball_eq h8, ← Finset.coe_sdiff, Set.ncard_coe_finset]
    rfl

include hg in
/-- **Lemma 2.4.** Let `α ∈ (0, 1)`. There is `θ ∈ (0, 1)` such that for all sufficiently large `N`, with a probability of at
least `1 - θ^N`, no absorbing set contains a vertex from which `𝟎` is accessible. -/
theorem lemma_2_4 (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop,
      P.real {ω | ∃ U ∈ absorbingSets (orientedCube (g N) ω),
        ((U : Set (Vertex N)) ∩ toZero (orientedCube (g N) ω)).Nonempty} ≤ θ ^ N := by
  have h0 : 0 < beta ν := by rw [beta]; linarith [hα.2]
  have h1 : beta ν < 1 / 2 := by rw [beta]; linarith [hα.1]
  obtain ⟨θ, hθ, h2⟩ := exists_pow_bound_of_expSmall P ν g hg rfl h0.le h1.le
    (RandomGames.expSmall_isAbs_inter_toZero h0 h1)
  refine ⟨θ, hθ, h2.mono fun N hN ↦ le_trans (le_of_eq ?_) hN⟩
  simp only [orientedCube_eq, mem_absorbingSets_iff, toZero_edgeSet, ← Finset.coe_inter, Finset.coe_nonempty]

include hg in
/-- **Lemma 2.5.** Let `α ∈ (0, 1)`. There is `θ ∈ (0, 1)` such that `P(Abso_N ≠ Abso*_N) ≤ θ^N` for all sufficiently
large `N`. -/
theorem lemma_2_5 (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop,
      P.real {ω | absorbingSets (orientedCube (g N) ω) ≠ smallAbsorbingSets (beta ν) (orientedCube (g N) ω)} ≤
        θ ^ N := by
  have h0 : 0 < beta ν := by rw [beta]; linarith [hα.2]
  have h1 : beta ν < 1 / 2 := by rw [beta]; linarith [hα.1]
  obtain ⟨θ, hθ, h2⟩ := exists_pow_bound_of_expSmall P ν g hg rfl h0.le h1.le
    (RandomGames.expSmall_isAbs_large h0 h1)
  refine ⟨θ, hθ, h2.mono fun N hN ↦ le_trans (measureReal_mono fun ω hω ↦ ?_) hN⟩
  by_contra hcon
  refine hω (Set.ext fun U ↦ ⟨fun hU ↦ ⟨hU, ?_⟩, fun hU ↦ hU.1⟩)
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
  rw [orientedCube_eq, mem_absorbingSets_iff] at hU
  exact hcon U hU

end Hypercube

/-! ### Absorbing sets clustering together (Section 3.2) -/

section Clusters

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
  [IsProbabilityMeasure ν] (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) (g : ∀ N, Fin N → Vertex N → Ω → ℝ)
  (hg : ∀ N, 2 ≤ N → IsRandomGame P ν (g N))

include hα hg in
/-- **Lemma 3.4, corrected.** This statement replaces Lemma 3.4 of the manuscript. Let `η^v` be the clocks and let `ζ` be another random element, for example the clocks `χ`,
such that `(η, ζ)` is independent of the payoffs. There is `θ ∈ (0, 1)` such that for all sufficiently large `N` the
following holds.

(i) With a probability of at least `1 - θ^N`, each vertex has at most `m_β` neighbours with at most `2 m_β` outgoing edges.

(ii) Let `𝔡` be a deterministic set with at most `m_β` vertices, and let `A` be an event that is determined by the oriented
hypercube, `η` and `ζ`, with `P(A, W(𝔡) ∩ 𝒟 = 𝔡) > 0`. Suppose that the occurrence of `A` does not depend on the
orientations of the edges that are incident to a trap with at most `m_β` vertices whose designated vertex belongs to `𝔡`, as
long as the set `𝒟` does not change. Then the conditional probability, given `A` and `W(𝔡) ∩ 𝒟 = 𝔡`, that `𝔡` is not a
subset of `PNE_N` and that the event in (i) occurs is at most `θ^N`. -/
theorem lemma_3_4_corrected (η : ∀ N, Vertex N → Ω → ℝ) {Z : ℕ → Type*} [∀ N, MeasurableSpace (Z N)]
    (ζ : ∀ N, Ω → Z N) (hη : ∀ N, 2 ≤ N → ∀ v, Measurable (η N v)) (hζ : ∀ N, 2 ≤ N → Measurable (ζ N))
    (hind : ∀ N, 2 ≤ N →
      IndepFun (fun ω (a : Fin N × Vertex N) ↦ g N a.1 a.2 ω) (fun ω ↦ (fun v ↦ η N v ω, ζ N ω)) P) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop,
      P.real {ω | ¬IsUncrowded (beta ν) (orientedCube (g N) ω)} ≤ θ ^ N ∧
      ∀ (𝔡 : Finset (Vertex N)) (A : Set (Vertex N × Vertex N) → (Vertex N → ℝ) → Z N → Prop),
        𝔡.card ≤ mBeta (beta ν) → (∀ H, MeasurableSet {z : (Vertex N → ℝ) × Z N | A H z.1 z.2}) →
        (∀ (g₁ g₂ : Fin N → Vertex N → ℝ) (y : Vertex N → ℝ) (z : Z N) (T : Finset (Vertex N)) (v : Vertex N),
          A (orientedEdges g₁) y z → IsTrap (orientedEdges g₁) T → T.card ≤ mBeta (beta ν) → IsDesignated y T v →
          v ∈ 𝔡 → (∀ u w, u ∉ T → w ∉ T → ((u, w) ∈ orientedEdges g₂ ↔ (u, w) ∈ orientedEdges g₁)) →
          designatedSet (beta ν) (orientedEdges g₂) y = designatedSet (beta ν) (orientedEdges g₁) y →
          A (orientedEdges g₂) y z) →
        0 < P {ω | A (orientedCube (g N) ω) (fun v ↦ η N v ω) (ζ N ω) ∧
          neighbourhood (beta ν) 𝔡 ∩ designatedSet (beta ν) (orientedCube (g N) ω) (fun v ↦ η N v ω) = 𝔡} →
        (ProbabilityTheory.cond P {ω | A (orientedCube (g N) ω) (fun v ↦ η N v ω) (ζ N ω) ∧
          neighbourhood (beta ν) 𝔡 ∩ designatedSet (beta ν) (orientedCube (g N) ω) (fun v ↦ η N v ω) = 𝔡}).real
          {ω | ¬(𝔡 : Set (Vertex N)) ⊆ pneSet (orientedCube (g N) ω) ∧
            IsUncrowded (beta ν) (orientedCube (g N) ω)} ≤ θ ^ N := by
  have h0 := beta_pos ν hα
  have h1 := beta_lt_half ν hα
  obtain ⟨θ₁, hθ₁, h2⟩ := exists_pow_bound_of_expSmall P ν g hg rfl h0.le h1.le
    (RandomGames.expSmall_not_uncrowded h0 h1)
  obtain ⟨θ₂, hθ₂, h3⟩ := RandomGames.expSmall_comparisonConst h0 h1 (mBeta (beta ν))
  refine ⟨max θ₁ θ₂, ⟨lt_max_of_lt_left hθ₁.1, max_lt hθ₁.2 hθ₂.2⟩, ?_⟩
  filter_upwards [h2, h3, eventually_ge_atTop 2] with N h4 h5 hN
  constructor
  · refine le_trans (le_of_eq ?_) (h4.trans (pow_le_pow_left₀ hθ₁.1.le (le_max_left _ _) N))
    simp only [orientedCube_eq, isUncrowded_edgeSet]
    rfl
  · intro 𝔡 A h𝔡 hA hinv hpos
    obtain ⟨h6, h7⟩ := measureReal_not_isPNE_le (hg N hN) h0 h1 (by omega) (hη N hN) (hζ N hN) (hind N hN) 𝔡 A h𝔡 hA
      hinv
    rw [measureReal_def, cond_apply h6, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_le_iff₀
      (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)), mul_comm]
    refine h7.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    exact h5.trans (pow_le_pow_left₀ hθ₂.1.le (le_max_right _ _) N)

variable {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (η : ∀ N, Vertex N → Ω → ℝ)
  (p : ∀ N, Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ) (D : ∀ N, Ω → Set (Vertex N))
  (X : ∀ N, ℕ → Ω → Vertex N) (S : ℕ → ℕ → Ω → ℕ∞)
  (h : ∀ N, 2 ≤ N → IsConstruction P (beta ν) κ₁ κ₂ (g N) (η N) (p N) (D N) (X N) (S N))

include hα hg hκ₁ h in
/-- **Lemma 3.3.** There is `θ ∈ (0, 1)` such that `P(⋂_{k = 1}^{q_N} 𝒥_k) ≥ 1 - θ^N` for all sufficiently large `N`: with this
probability, `S_k < ∞` and the cluster of `X̃_{S_k}` is good for `1 ≤ k ≤ q_N`. -/
theorem lemma_3_3 : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop,
    1 - θ ^ N ≤ P.real (⋂ k ∈ Finset.Icc 1 (clusterNumber N), eventJ (beta ν) (D N) (X N) (S N) k) := by
  have h0 := beta_pos ν hα
  have h1 := beta_lt_half ν hα
  obtain ⟨f, ⟨θ, hθ, hf⟩, hf'⟩ := RandomGames.expSmall_not_discovers h0 h1 RandomGames.subExp_clusterNumber
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hf, eventually_ge_atTop 2] with N hN hN2
  have h2 := h N hN2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h3 := h2.measureReal_le (hg N hN2) hα (by omega) h0.le h1.le
    (𝓔 := NotAllGood (mBeta (beta ν)) (RandomGames.clusterNumber N)) (measurableSet_notAllGood _ _)
    fun y ↦ hf' N (by omega) _ _ (h2.transition.isTransition (hg N hN2) hα) (by positivity) _
      fun U hU ↦ RandomGames.minClock_mem y hU
  refine one_sub_le_measureReal P (fun ω hω ↦ ?_) (h3.trans hN)
  by_contra hcon
  refine hω (Set.mem_iInter₂.2 fun k hk ↦ ?_)
  rw [Finset.mem_Icc] at hk
  have h4 := h2.times ω
  rw [h2.designated_coe] at h4
  exact (mem_eventJ_iff (h2.designated_coe ω)).2
    ((h4.discovers_iff k).1 (not_not.1 hcon k hk.2) k hk.1 le_rfl)

include hα hg hκ₁ h in
/-- **Lemma 3.5.** There is `θ ∈ (0, 1)` such that `P(⋂_{k = 1}^{q_N} (ℬ_k ∩ 𝒥_k)) ≥ 1 - θ^N` for all sufficiently large
`N`. -/
theorem lemma_3_5 : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop,
    1 - θ ^ N ≤ P.real (⋂ k ∈ Finset.Icc 1 (clusterNumber N),
      eventB (beta ν) (orientedCube (g N)) (D N) (X N) (S N) k ∩ eventJ (beta ν) (D N) (X N) (S N) k) := by
  have h0 := beta_pos ν hα
  have h1 := beta_lt_half ν hα
  obtain ⟨f, ⟨θ, hθ, hf⟩, hf'⟩ := RandomGames.expSmall_not_only_equilibria h0 h1 RandomGames.subExp_clusterNumber
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hf, eventually_ge_atTop 2] with N hN hN2
  have h2 := h N hN2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h3 := h2.measureReal_le (hg N hN2) hα (by omega) h0.le h1.le
    (𝓔 := NotAllPNE (mBeta (beta ν)) (RandomGames.clusterNumber N)) (measurableSet_notAllPNE _ _)
    fun y ↦ (RandomGames.ProbVec.annealed_mono _ fun o χ ↦ Or.inr).trans
      (hf' N (by omega) _ _ (h2.transition.isTransition (hg N hN2) hα) (by positivity) _
        fun U hU ↦ RandomGames.minClock_mem y hU)
  refine one_sub_le_measureReal P (fun ω hω ↦ ?_) (h3.trans hN)
  by_contra hcon
  exact hω ((mem_iInter_eventBJ_iff (orientedCube_eq (g N) ω) (h2.designated_coe ω) (h2.times ω) _).2 hcon)

include hα hg hκ₁ hκ₂ h in
/-- **Lemma 3.6, with one more event in the condition.** There are positive constants `K₁` and `K₂` and `θ ∈ (0, 1)` such that
for all sufficiently large `N` the following holds. We have `P(𝟎 ∈ Π_N) ≤ θ^N`, and for `1 ≤ k ≤ q_N`

`P(𝒜_k ∣ ℬ_k ∩ 𝒥_k ∩ 𝒢_{k-1} ∩ {𝟎 ∉ Π_N}) ≥ K₁ N^(-K₂)`,

if the event in the condition has a positive probability. The event `{𝟎 ∉ Π_N}` does not occur in the manuscript. -/
theorem lemma_3_6 : ∃ K₁ > (0 : ℝ), ∃ K₂ > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N : ℕ in atTop,
    P.real {ω | zero N ∈ neighbourhood (beta ν) (D N ω)} ≤ θ ^ N ∧
    ∀ k ∈ Finset.Icc 1 (clusterNumber N),
      0 < P (eventB (beta ν) (orientedCube (g N)) (D N) (X N) (S N) k ∩ eventJ (beta ν) (D N) (X N) (S N) k ∩
        eventG (beta ν) (orientedCube (g N)) (D N) (X N) (S N) (k - 1) ∩
        {ω | zero N ∉ neighbourhood (beta ν) (D N ω)}) →
      K₁ * (N : ℝ) ^ (-K₂) ≤ (ProbabilityTheory.cond P
        (eventB (beta ν) (orientedCube (g N)) (D N) (X N) (S N) k ∩ eventJ (beta ν) (D N) (X N) (S N) k ∩
        eventG (beta ν) (orientedCube (g N)) (D N) (X N) (S N) (k - 1) ∩
        {ω | zero N ∉ neighbourhood (beta ν) (D N ω)})).real (eventA (beta ν) (D N) (X N) (S N) k) := by
  have h0 := beta_pos ν hα
  have h1 := beta_lt_half ν hα
  have hm := RandomGames.one_le_mBeta h0 h1.le
  have hK₁ : 0 < (beta ν * min κ₁ 1) ^ (mBeta (beta ν) - 1) := pow_pos (mul_pos h0 (lt_min hκ₁ one_pos)) _
  obtain ⟨θ, hθ, h2⟩ := exists_pow_bound_of_expSmall P ν g hg rfl h0.le h1.le
    (RandomGames.expSmall_zero_mem_nearSet h0 h1 (mBeta (beta ν)))
  refine ⟨_, hK₁, (κ₂ + 1) * (mBeta (beta ν) - 1 : ℕ) + 1, by positivity, θ, hθ, ?_⟩
  filter_upwards [h2, eventually_ge_atTop 2] with N h3 hN2
  have h4 := h N hN2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  constructor
  · refine (measureReal_mono fun ω hω ↦ ?_).trans h3
    exact ⟨_, fun U hU ↦ RandomGames.minClock_mem (fun v ↦ η N v ω) hU,
      (zero_mem_neighbourhood_iff (h4.designated_coe ω)).1 hω⟩
  · intro k hk hpos
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Icc.1 hk).1; omega⟩
    rw [Nat.add_sub_cancel] at hpos ⊢
    -- the events for the values of the oriented hypercube, of the set `𝒟` and of the path
    have h5 : eventB (beta ν) (orientedCube (g N)) (D N) (X N) (S N) (j + 1) ∩
        eventJ (beta ν) (D N) (X N) (S N) (j + 1) ∩ eventG (beta ν) (orientedCube (g N)) (D N) (X N) (S N) j ∩
        {ω | zero N ∉ neighbourhood (beta ν) (D N ω)} =
        {ω | ArrivesPNE (mBeta (beta ν)) j (cubeOf (g N) ω)
          (designatedFor (beta ν) (fun v ↦ η N v ω) (cubeOf (g N) ω)) fun t ↦ X N t ω} := Set.ext fun ω ↦
      mem_eventBJG_iff (orientedCube_eq (g N) ω) (h4.designated_coe ω) (h4.times ω) j
    have h6 : {ω | ArrivesPNE (mBeta (beta ν)) j (cubeOf (g N) ω)
          (designatedFor (beta ν) (fun v ↦ η N v ω) (cubeOf (g N) ω)) fun t ↦ X N t ω} ∩
        eventA (beta ν) (D N) (X N) (S N) (j + 1) =
        {ω | ArrivesHits (mBeta (beta ν)) j (cubeOf (g N) ω)
          (designatedFor (beta ν) (fun v ↦ η N v ω) (cubeOf (g N) ω)) fun t ↦ X N t ω} := by
      rw [← h5]
      exact Set.ext fun ω ↦ mem_eventABJG_iff (orientedCube_eq (g N) ω) (h4.designated_coe ω) (h4.times ω) j
    have hp := h4.transition.isTransition (hg N hN2) hα
    have h7 := h4.mul_measureReal_le (hg N hN2) hα (by omega) h0.le h1.le
      (b := (beta ν * min (κ₁ * (N : ℝ) ^ (-κ₂)) (N : ℝ)⁻¹) ^ (mBeta (beta ν) - 1))
      (measurableSet_arrivesPNE (mBeta (beta ν)) j) (measurableSet_arrivesHits (mBeta (beta ν)) j) fun y ↦ by
        have hdes : ∀ U : Finset (Vertex N), U.Nonempty → RandomGames.minClock y U ∈ U := fun U hU ↦
          RandomGames.minClock_mem y hU
        have h8 := RandomGames.mul_annealed_arrivesGood_le h0 h1 (by omega) hm hp (by positivity) hdes j
        refine le_trans (le_of_eq ?_) (h8.trans (RandomGames.ProbVec.annealed_mono _ ?_))
        · congr 1
          refine RandomGames.ProbVec.annealed_congr _ fun o χ ↦ ⟨?_, ?_⟩
          · rintro ⟨⟨t, h9, h10⟩, h11⟩
            exact ⟨t, h9.congr (fun _ _ ↦ rfl) fun r _ hr ↦ ⟨hr.1, fun _ ↦ hr.2⟩, h10, h11⟩
          · rintro ⟨t, h9, h10, h11⟩
            exact ⟨⟨t, h9.goodMiss hm (RandomGames.walk_adj (by omega) hp
              (fun v hv ↦ hv.mem_designated hdes hm) χ), h10⟩, h11⟩
        · rintro o χ ⟨t, ⟨h9, h10, h11⟩, h12⟩
          exact ⟨⟨t, h9.goodMiss hm (RandomGames.walk_adj (by omega) hp
            (fun v hv ↦ hv.mem_designated hdes hm) χ), h10, h12⟩, h11⟩
    rw [h5] at hpos ⊢
    rw [measureReal_def, cond_apply (h4.measurableSet_event (hg N hN2) (measurableSet_arrivesPNE _ j)),
      ENNReal.toReal_mul, ENNReal.toReal_inv, h6,
      le_inv_mul_iff₀ (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg) h7
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hK₁.le)
      (RandomGames.le_hitProb h0 hκ₁ hκ₂ (mBeta (beta ν) - 1) (by omega))
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

end Clusters

/-! ### The appendix -/

section Appendix

variable {Ω S : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Lemma 3.7.** Let `𝒢` be a sub-`σ`-algebra, let `Y` be a random variable with values in a finite set `S` that is
independent of `𝒢`, with `P(Y = s) > 0` for every `s ∈ S`, and let `H` be an event of the `σ`-algebra generated by `𝒢` and
`Y`, with `P(H) > 0`. Let `H_s = {E[1_H 1_{Y = s} ∣ 𝒢] = P(Y = s)}` for `s ∈ S`.

(i) Almost surely, `H_s ∩ {Y = s} = H ∩ {Y = s}` for each `s ∈ S`.

(ii) If there is `s₀ ∈ S` such that almost surely `H_s ⊆ H_{s₀}` for each `s ∈ S`, then `P(Y = s₀ ∣ H) ≥ P(Y = s₀)`. -/
theorem lemma_3_7 (h𝒢 : 𝒢 ≤ mΩ) (Y : Ω → S) (hY : Measurable Y)
    (hind : Indep 𝒢 (MeasurableSpace.comap Y inferInstance) P) (hpos : ∀ s, 0 < P (Y ⁻¹' {s})) (H : Set Ω)
    (hH : MeasurableSet[𝒢 ⊔ MeasurableSpace.comap Y inferInstance] H) (hH0 : 0 < P H) :
    (∀ s, (conditionalEvent P 𝒢 Y H s ∩ Y ⁻¹' {s} : Set Ω) =ᵐ[P] (H ∩ Y ⁻¹' {s} : Set Ω)) ∧
    ∀ s₀, (∀ s, conditionalEvent P 𝒢 Y H s ≤ᵐ[P] conditionalEvent P 𝒢 Y H s₀) →
      P (Y ⁻¹' {s₀}) ≤ ProbabilityTheory.cond P H (Y ⁻¹' {s₀}) :=
  ⟨fun s ↦ RandomGames.slice_inter_ae_eq h𝒢 hY hind (hpos s).ne' hH, fun _ h ↦
    RandomGames.le_cond_of_slice_le h𝒢 hY hind (fun s ↦ (hpos s).ne') hH hH0.ne' h⟩

end Appendix

end StatementCheck
