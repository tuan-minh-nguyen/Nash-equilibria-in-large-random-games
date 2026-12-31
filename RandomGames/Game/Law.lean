module

public import RandomGames.Game.Payoff

/-! # Probabilities of events that depend on finitely many edges

* `ProbVec.measureReal_eq_pr`: if a random configuration has the law of the finite product space, then the probabilities
  of its events are those in the finite product space.
* `measureReal_ofPayoff_pred`: the probabilities of the events that depend on the oriented hypercube of a random game.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped Classical

namespace RandomGames

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- If a random configuration `G` has the law of the finite product space, then `P(p(G))` is the probability of `p` in the
finite product space. -/
theorem ProbVec.measureReal_eq_pr {E S : Type*} [Fintype E] [Fintype S] (ρ : ProbVec S) {G : Ω → E → S}
    (hG : ∀ o, MeasurableSet {ω | G ω = o}) (hlaw : ∀ o, P.real {ω | G ω = o} = ρ.wt o) (p : (E → S) → Prop) :
    P.real {ω | p (G ω)} = ρ.pr p := by
  have h1 : {ω | p (G ω)} = ⋃ o ∈ univ.filter p, {ω | G ω = o} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, Set.mem_iUnion, exists_prop, exists_eq_right']
  rw [h1, measureReal_biUnion_finset (fun o _ o' _ hoo' ↦ Set.disjoint_left.2 fun ω h2 h3 ↦ hoo' (h2.symm.trans h3))
    fun o _ ↦ hG o, sum_filter, pr, ex]
  refine sum_congr rfl fun o _ ↦ ?_
  by_cases ho : p o
  · rw [if_pos ho, ind_pos ho, mul_one, hlaw]
  · rw [if_neg ho, ind_neg ho, mul_zero]

/-- If a random configuration `G` has the law of the finite product space and if `ζ` is independent of `G`, then the
probability of an event that depends on `G` and `ζ` is an integral over the values of `ζ`. -/
theorem ProbVec.measureReal_eq_integral_pr {E S Z : Type*} [Fintype E] [Fintype S] [MeasurableSpace Z]
    (ρ : ProbVec S) {G : Ω → E → S} (hG : ∀ o, MeasurableSet {ω | G ω = o})
    (hlaw : ∀ o, P.real {ω | G ω = o} = ρ.wt o) {ζ : Ω → Z} (hζ : Measurable ζ)
    (hind : ∀ o (B : Set Z), MeasurableSet B →
      P.real ({ω | G ω = o} ∩ ζ ⁻¹' B) = P.real {ω | G ω = o} * P.real (ζ ⁻¹' B))
    {A : (E → S) → Z → Prop} (hA : ∀ o, MeasurableSet {z | A o z}) :
    P.real {ω | A (G ω) (ζ ω)} = ∫ ω, ρ.pr (fun o ↦ A o (ζ ω)) ∂P ∧
      Integrable (fun ω ↦ ρ.pr fun o ↦ A o (ζ ω)) P := by
  have hint : ∀ o, Integrable (fun ω ↦ ρ.wt o * ind (A o (ζ ω))) P := fun o ↦
    Integrable.const_mul ((integrable_const (1 : ℝ)).indicator (hζ (hA o))) _
  have h1 : {ω | A (G ω) (ζ ω)} = ⋃ o ∈ (univ : Finset (E → S)), ({ω | G ω = o} ∩ ζ ⁻¹' {z | A o z}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_univ, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, exists_prop,
      true_and, exists_eq_left']
  constructor
  · rw [h1, measureReal_biUnion_finset
      (fun o _ o' _ hoo' ↦ Set.disjoint_left.2 fun ω h2 h3 ↦ hoo' (h2.1.symm.trans h3.1))
      fun o _ ↦ (hG o).inter (hζ (hA o))]
    simp only [pr, ex]
    rw [integral_finsetSum _ fun o _ ↦ hint o]
    refine sum_congr rfl fun o _ ↦ ?_
    rw [hind o _ (hA o), hlaw, integral_const_mul]
    congr 1
    exact (integral_indicator_one (hζ (hA o))).symm
  · simp only [pr, ex]
    exact integrable_finsetSum _ fun o _ ↦ hint o

variable {N : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : Fin N → Profile N → Ω → ℝ}

/-- The probability of an event that depends on the oriented hypercube of a random game. -/
theorem measureReal_ofPayoff_pred (hmeas : ∀ i u, Measurable (g i u))
    (hind : iIndepFun (fun a : Fin N × Profile N ↦ g a.1 a.2) P) (hlaw : ∀ i u, P.map (g i u) = ν)
    (h0 : 0 ≤ (1 - tieProb ν) / 2) (h1 : (1 - tieProb ν) / 2 ≤ 1 / 2) (p : Orientation N → Prop) :
    P.real {ω | p (ofPayoff fun i u ↦ g i u ω)} = (signLaw ((1 - tieProb ν) / 2) h0 h1).pr p :=
  ProbVec.measureReal_eq_pr _ (measurableSet_ofPayoff_eq hmeas) (measureReal_ofPayoff hmeas hind hlaw h0 h1) p

end RandomGames
