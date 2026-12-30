module

public import RandomGames.Orientation.Fragment
public import RandomGames.Probability.Monotone
public import StatementCheck.Percolation

/-! # The lemmas of the manuscript

The statements of the numbered lemmas in terms of Mathlib and of the definitions in `Definitions.lean`. They are obtained
from the theorems of the library `RandomGames`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StatementCheck

/-! ### The oriented hypercube and bond percolation (Section 2) -/

section Hypercube

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
  [IsProbabilityMeasure ν] (g : ∀ N, Fin N → Vertex N → Ω → ℝ) (hg : ∀ N, 2 ≤ N → IsRandomGame P ν (g N))

include hg in
/-- An estimate for the oriented hypercubes of the library gives the estimate for the random games. -/
theorem exists_pow_bound_of_expSmall {β : ℝ} (hβ : β = beta ν) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2)
    {p : ∀ N, RandomGames.Orientation N → Prop}
    (h : RandomGames.ExpSmall fun N ↦ (RandomGames.signLaw β h0 h1).pr (p N)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop,
      P.real {ω | p N (RandomGames.ofPayoff fun i u ↦ g N i u ω)} ≤ θ ^ N := by
  subst hβ
  obtain ⟨θ, hθ, h2⟩ := h
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [h2, eventually_ge_atTop 2] with N hN hN2
  have h3 := hg N hN2
  exact (RandomGames.measureReal_ofPayoff_pred h3.measurable h3.indep h3.law h0 h1 (p N)).trans_le hN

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
