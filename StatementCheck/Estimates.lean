module

public import RandomGames.Analysis.ExpSmall
public import RandomGames.Game.Law
public import StatementCheck.Hypercube

/-! # Auxiliary estimates for the lemmas

* `exists_pow_bound_of_expSmall`: an estimate for the oriented hypercubes of the library gives the estimate for the random
  games.
* `one_sub_le_measureReal`: a lower bound for the probability of an event. -/

public section

open Filter MeasureTheory ProbabilityTheory

namespace StatementCheck

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
  [IsProbabilityMeasure ν]

section Hypercube

variable (g : ∀ N, Fin N → Vertex N → Ω → ℝ) (hg : ∀ N, 2 ≤ N → IsRandomGame P ν (g N))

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

end Hypercube

section Beta

variable (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1)

omit [IsProbabilityMeasure ν] in
include hα in
theorem beta_pos : 0 < beta ν := by rw [beta]; linarith [hα.2]

omit [IsProbabilityMeasure ν] in
include hα in
theorem beta_lt_half : beta ν < 1 / 2 := by rw [beta]; linarith [hα.1]

end Beta

/-- A lower bound for the probability of an event from an upper bound for the complement. -/
theorem one_sub_le_measureReal {A B : Set Ω} {b : ℝ} (h : Aᶜ ⊆ B) (hb : P.real B ≤ b) : 1 - b ≤ P.real A := by
  have h1 := measureReal_union_le (μ := P) A Aᶜ
  rw [Set.union_compl_self, probReal_univ] at h1
  have h2 := measureReal_mono (μ := P) h
  linarith

end StatementCheck
