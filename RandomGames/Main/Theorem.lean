module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import RandomGames.Game.Payoff
public import RandomGames.Game.Transfer

/-! # Theorem 1.3

For each `N` the payoffs of the game with `N` players are independent with the law `ν`, and the process satisfies
Assumption 1.2. The games and the processes for different values of `N` are defined on the same probability space, and
they can depend on each other in an arbitrary way.

* `IsIIDPayoff`: the payoffs are independent with the law `ν`.
* `exists_expSmall_not_hitsPNEFirst`: the probability of `{τ ≥ ξ}` is exponentially small, uniformly over all processes
  that satisfy Assumption 1.2 with given constants.
* `summable_not_hitsPNEFirst`, `ae_eventually_hitsPNEFirst`: the two assertions of Theorem 1.3.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RandomGames

universe u

/-- The payoffs `g i u` are independent random variables with the law `ν`. -/
structure IsIIDPayoff {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ)
    (g : Fin N → Profile N → Ω → ℝ) : Prop where
  measurable : ∀ i u, Measurable (g i u)
  indep : iIndepFun (fun a : Fin N × Profile N ↦ g a.1 a.2) P
  law : ∀ i u, P.map (g i u) = ν

/-- The probability that the process does not hit a PNE before it hits a trap is exponentially small. The bound depends
only on the law `ν` of the payoffs and on the constants `κ₁` and `κ₂` in Assumption 1.2. -/
theorem exists_expSmall_not_hitsPNEFirst (ν : Measure ℝ) [IsProbabilityMeasure ν] (hα0 : 0 < tieProb ν)
    (hα1 : tieProb ν < 1) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    ∃ f : ℕ → ℝ, ExpSmall f ∧ ∀ N, 1 ≤ N → ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (g : Fin N → Profile N → Ω → ℝ) (X : ℕ → Ω → Profile N)
      (p : Orientation N → Profile N → Profile N → ℝ), IsIIDPayoff P ν g → (∀ t, Measurable (X t)) →
      IsTransition p (κ₁ * (N : ℝ) ^ (-κ₂)) → IsQuenchedChain P (fun ω ↦ ofPayoff fun i u ↦ g i u ω) X p →
      P.real {ω | ¬HitsPNEFirst (ofPayoff fun i u ↦ g i u ω) fun t ↦ X t ω} ≤ f N := by
  have h0 : 0 < (1 - tieProb ν) / 2 := by linarith
  have h1 : (1 - tieProb ν) / 2 < 1 / 2 := by linarith
  obtain ⟨f, hf, hf'⟩ := expSmall_not_hitsPNEFirst h0 h1 hκ₁ hκ₂
  refine ⟨f, hf, fun N hN Ω _ P _ g X p hg hX hp hchain ↦ ?_⟩
  rw [hchain.measureReal_not_hitsPNEFirst hN hp (fun t v ↦ hX t (measurableSet_singleton v))
    (measurableSet_ofPayoff_eq hg.measurable)
    (measureReal_ofPayoff hg.measurable hg.indep hg.law h0.le h1.le)]
  exact hf' N hN p hp

section Sequence

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ}
  [IsProbabilityMeasure ν] {κ₁ κ₂ : ℝ} {g : ∀ N, Fin N → Profile N → Ω → ℝ} {X : ∀ N, ℕ → Ω → Profile N}
  {p : ∀ N, Orientation N → Profile N → Profile N → ℝ}

/-- **Theorem 1.3**, the first assertion: the probabilities of the events `{τ^N ≥ ξ^N}` are summable. -/
theorem summable_not_hitsPNEFirst (hα0 : 0 < tieProb ν) (hα1 : tieProb ν < 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hg : ∀ N, 2 ≤ N → IsIIDPayoff P ν (g N)) (hX : ∀ N, 2 ≤ N → ∀ t, Measurable (X N t))
    (hp : ∀ N, 2 ≤ N → IsTransition (p N) (κ₁ * (N : ℝ) ^ (-κ₂)))
    (hchain : ∀ N, 2 ≤ N → IsQuenchedChain P (fun ω ↦ ofPayoff fun i u ↦ g N i u ω) (X N) (p N)) :
    Summable fun N ↦ P.real {ω | 2 ≤ N ∧ ¬HitsPNEFirst (ofPayoff fun i u ↦ g N i u ω) fun t ↦ X N t ω} := by
  obtain ⟨f, hf, hf'⟩ := exists_expSmall_not_hitsPNEFirst.{u} ν hα0 hα1 hκ₁ hκ₂
  refine ExpSmall.summable (hf.of_le ?_) fun N ↦ measureReal_nonneg
  filter_upwards [eventually_ge_atTop 2] with N hN
  refine (measureReal_mono fun ω hω ↦ hω.2).trans (hf' N (by omega) P (g N) (X N) (p N) (hg N hN) (hX N hN)
    (hp N hN) (hchain N hN))

/-- **Theorem 1.3**, the second assertion: almost surely, the process with `N` players hits a PNE before it hits any trap,
for all sufficiently large `N`. -/
theorem ae_eventually_hitsPNEFirst (hα0 : 0 < tieProb ν) (hα1 : tieProb ν < 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hg : ∀ N, 2 ≤ N → IsIIDPayoff P ν (g N)) (hX : ∀ N, 2 ≤ N → ∀ t, Measurable (X N t))
    (hp : ∀ N, 2 ≤ N → IsTransition (p N) (κ₁ * (N : ℝ) ^ (-κ₂)))
    (hchain : ∀ N, 2 ≤ N → IsQuenchedChain P (fun ω ↦ ofPayoff fun i u ↦ g N i u ω) (X N) (p N)) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, HitsPNEFirst (ofPayoff fun i u ↦ g N i u ω) fun t ↦ X N t ω := by
  have h1 := summable_not_hitsPNEFirst hα0 hα1 hκ₁ hκ₂ hg hX hp hchain
  have h2 : ∑' N, P {ω | 2 ≤ N ∧ ¬HitsPNEFirst (ofPayoff fun i u ↦ g N i u ω) fun t ↦ X N t ω} ≠ ∞ := by
    refine (tsum_congr fun N ↦ ?_).trans_ne h1.tsum_ofReal_ne_top
    exact (ofReal_measureReal (measure_ne_top P _)).symm
  filter_upwards [ae_eventually_notMem h2] with ω hω
  filter_upwards [hω, eventually_ge_atTop 2] with N h4 h5
  by_contra h6
  exact h4 ⟨h5, h6⟩

end Sequence

end RandomGames
