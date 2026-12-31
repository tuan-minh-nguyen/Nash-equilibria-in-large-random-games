module

public import StatementCheck.Conditional

/-! # The main theorem of the manuscript

The statement of Theorem 1.3 in terms of Mathlib and of the definitions in `Definitions.lean`. It is obtained from the
theorems of the library `RandomGames`.

* `theorem_1_3`: Theorem 1.3.
* `assumption_formulations`: two formulations of Assumption 1.2, by transition probabilities for all vertices and by
  conditional probabilities, are equivalent.
* `theorem_1_3_conditional`: Theorem 1.3 for the second formulation. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StatementCheck

/-- **Theorem 1.3.** Let `α ∈ (0, 1)`. For each `N ≥ 2` let the payoffs of the game `Γ_N` be independent copies of a random
variable `Z` with `P(Z₁ = Z₂) = α`, and let the quenched law of the process `X^(N)` satisfy Assumption 1.2 with positive
constants `κ₁` and `κ₂` that do not depend on `N`. The games and the processes for different `N` can depend on each
other. Then the events `{τ^(N) < ξ^(N)}`, `N ≥ 2`, hold with high probability. Consequently, almost surely there is `N₀`
such that for every `N ≥ N₀` the process `X^(N)` hits a PNE before hitting any trap. -/
theorem theorem_1_3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) (g : ∀ N, Fin N → Vertex N → Ω → ℝ)
    (hg : ∀ N, 2 ≤ N → IsRandomGame P ν (g N)) (X : ∀ N, ℕ → Ω → Vertex N)
    (hX : ∀ N, 2 ≤ N → ∀ t, Measurable (X N t)) (κ₁ κ₂ : ℝ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (h : ∀ N, 2 ≤ N → SatisfiesAssumption P κ₁ κ₂ (orientedCube (g N)) (X N)) :
    WithHighProbability P (fun N ↦ {ω | pneTime (orientedCube (g N)) (X N) ω < trapTime (orientedCube (g N)) (X N) ω}) ∧
      ∀ᵐ ω ∂P, ∃ N₀ ≥ 2, ∀ N ≥ N₀,
        pneTime (orientedCube (g N)) (X N) ω < trapTime (orientedCube (g N)) (X N) ω := by
  have h1 : ∀ N : ℕ, ∃ p, 2 ≤ N → RandomGames.IsTransition p (κ₁ * (N : ℝ) ^ (-κ₂)) ∧
      RandomGames.IsQuenchedChain P (fun ω ↦ RandomGames.ofPayoff fun i u ↦ g N i u ω) (X N) p := fun N ↦ by
    by_cases hN : 2 ≤ N
    · obtain ⟨p, hp⟩ := (h N hN).exists_chain (hg N hN) hα (hX N hN)
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨fun _ _ _ ↦ 0, fun hN' ↦ absurd hN' hN⟩
  choose p hp using h1
  have h2 : ∀ N ω, pneTime (orientedCube (g N)) (X N) ω < trapTime (orientedCube (g N)) (X N) ω ↔
      RandomGames.HitsPNEFirst (RandomGames.ofPayoff fun i u ↦ g N i u ω) fun t ↦ X N t ω := fun N ω ↦ by
    rw [hitsPNEFirst_iff, ← orientedCube_eq]
    rfl
  constructor
  · have h3 := RandomGames.summable_not_hitsPNEFirst hα.1 hα.2 hκ₁ hκ₂ (fun N hN ↦ (hg N hN).isIIDPayoff) hX
      (fun N hN ↦ (hp N hN).1) fun N hN ↦ (hp N hN).2
    refine lt_of_le_of_lt ?_ h3.tsum_ofReal_ne_top.lt_top
    refine (ENNReal.tsum_le_tsum fun N ↦ ?_).trans
      (ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun N : ℕ ↦ 2 ≤ N)) _)
    rw [ofReal_measureReal]
    exact measure_mono fun ω hω ↦ ⟨N.2, fun h4 ↦ hω ((h2 N ω).2 h4)⟩
  · filter_upwards [RandomGames.ae_eventually_hitsPNEFirst hα.1 hα.2 hκ₁ hκ₂
      (fun N hN ↦ (hg N hN).isIIDPayoff) hX (fun N hN ↦ (hp N hN).1) fun N hN ↦ (hp N hN).2] with ω hω
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hω
    exact ⟨max N₀ 2, le_max_right _ _, fun N hN ↦ (h2 N ω).2 (hN₀ N ((le_max_left _ _).trans hN))⟩

/-- **Two formulations of Assumption 1.2.** In `SatisfiesAssumption` there are transition probabilities `p H x y` for all
vertices `x`. In `SatisfiesConditionalAssumption` the conditions concern the conditional probabilities given `X_t = x`, if
this event has a positive probability under `P_H`. For a random game with `α ∈ (0, 1)` the two formulations are
equivalent. -/
theorem assumption_formulations {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) (g : Fin N → Vertex N → Ω → ℝ)
    (hg : IsRandomGame P ν g) (X : ℕ → Ω → Vertex N) (hX : ∀ t, Measurable (X t)) (κ₁ κ₂ : ℝ) :
    SatisfiesAssumption P κ₁ κ₂ (orientedCube g) X ↔ SatisfiesConditionalAssumption P κ₁ κ₂ (orientedCube g) X :=
  ⟨fun h ↦ h.conditional hX, fun h ↦ h.satisfiesAssumption (by omega) (h.le_inv hα hg (by omega) hX) hX⟩

/-- **Theorem 1.3**, if the conditions in Assumption 1.2 are imposed only on the conditional probabilities given `X_t = x`
for the vertices `x` and the times `t` for which `X_t = x` has a positive probability under `P_H`. -/
theorem theorem_1_3_conditional {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) (g : ∀ N, Fin N → Vertex N → Ω → ℝ)
    (hg : ∀ N, 2 ≤ N → IsRandomGame P ν (g N)) (X : ∀ N, ℕ → Ω → Vertex N)
    (hX : ∀ N, 2 ≤ N → ∀ t, Measurable (X N t)) (κ₁ κ₂ : ℝ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (h : ∀ N, 2 ≤ N → SatisfiesConditionalAssumption P κ₁ κ₂ (orientedCube (g N)) (X N)) :
    WithHighProbability P (fun N ↦ {ω | pneTime (orientedCube (g N)) (X N) ω < trapTime (orientedCube (g N)) (X N) ω}) ∧
      ∀ᵐ ω ∂P, ∃ N₀ ≥ 2, ∀ N ≥ N₀,
        pneTime (orientedCube (g N)) (X N) ω < trapTime (orientedCube (g N)) (X N) ω :=
  theorem_1_3 P ν hα g hg X hX κ₁ κ₂ hκ₁ hκ₂ fun N hN ↦
    (assumption_formulations P ν hα hN (g N) (hg N hN) (X N) (hX N hN) κ₁ κ₂).2 (h N hN)

end StatementCheck
