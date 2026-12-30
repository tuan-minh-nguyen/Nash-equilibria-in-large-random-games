module

public import RandomGames.Process.Walk

/-! # The annealed probability

The orientations of the edges and the clocks are independent. The probability of an event `E o χ`, where `o` is the
oriented hypercube and `χ` are the clocks, is `ρ.annealed E`.

* `ProbVec.annealed_le_mul`: an inequality for the probabilities of two events that holds for each value of the clocks
  implies the inequality for the annealed probabilities.
* `ProbVec.annealed_exists_le_mul`: a sum over the values of a random time, or of another random variable with
  countably many values.
* `ProbVec.pr_mul_pr_le`: if an event is preserved when the values of the coordinates in `F` are replaced by `s`,
  then the conditional probability that these coordinates are equal to `s` is at least the unconditional one. This
  is Lemma 3.7 (ii) for product spaces.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace RandomGames

variable {N : ℕ}

namespace ProbVec

variable {E S : Type*} [Fintype E] [Fintype S] (ρ : ProbVec S)

/-- If the event `p` is preserved when the coordinates in `F` are replaced by those of `s`, then `p` and the event that
these coordinates are equal to those of `s` are positively correlated. -/
theorem pr_mul_pr_le (F : Finset E) [∀ e, Decidable (e ∈ F)] (s : E → S) {p : (E → S) → Prop}
    (h : ∀ x, p x → p (F.piecewise s x)) :
    ρ.pr (fun x ↦ ∀ e ∈ F, x e = s e) * ρ.pr p ≤ ρ.pr fun x ↦ p x ∧ ∀ e ∈ F, x e = s e := by
  rw [pr, pr, pr, ← ρ.ex_resample F fun x ↦ ind (p x ∧ ∀ e ∈ F, x e = s e), ← ex_const_mul]
  refine ρ.ex_mono fun x ↦ ?_
  by_cases hx : p x
  · rw [ind_pos hx, mul_one]
    refine ρ.ex_mono fun y ↦ ind_mono fun hy ↦ ⟨?_, fun e he ↦ ?_⟩
    · have h1 : F.piecewise y x = F.piecewise s x := by
        ext e
        by_cases he : e ∈ F
        · rw [piecewise_eq_of_mem _ _ _ he, piecewise_eq_of_mem _ _ _ he, hy e he]
        · rw [piecewise_eq_of_notMem _ _ _ he, piecewise_eq_of_notMem _ _ _ he]
      rw [h1]
      exact h x hx
    · rw [piecewise_eq_of_mem _ _ _ he, hy e he]
  · rw [ind_neg hx, mul_zero]
    exact ρ.ex_nonneg fun y ↦ ind_nonneg _

/-- The annealed probability of the event `A o χ`. -/
noncomputable def annealed (A : (E → S) → Clocks N → Prop) : ℝ :=
  ρ.ex fun o ↦ (clocksLaw N).real {χ | A o χ}

variable {A B : (E → S) → Clocks N → Prop}

theorem annealed_eq_sum (A : (E → S) → Clocks N → Prop) (J : Finset (E → S)) (hJ : ∀ o, o ∈ J) :
    ρ.annealed A = ∑ o ∈ J, ρ.wt o * (clocksLaw N).real {χ | A o χ} := by
  rw [annealed, ex]
  exact sum_congr (Finset.ext fun o ↦ ⟨fun _ ↦ hJ o, fun _ ↦ mem_univ o⟩) fun o _ ↦ rfl

theorem annealed_nonneg (A : (E → S) → Clocks N → Prop) : 0 ≤ ρ.annealed A :=
  ρ.ex_nonneg fun _ ↦ measureReal_nonneg

theorem annealed_mono (h : ∀ o χ, A o χ → B o χ) : ρ.annealed A ≤ ρ.annealed B :=
  ρ.ex_mono fun o ↦ measureReal_mono fun χ hχ ↦ h o χ hχ

theorem annealed_mono_ae (h : ∀ o, ∀ᵐ χ ∂clocksLaw N, A o χ → B o χ) : ρ.annealed A ≤ ρ.annealed B :=
  ρ.ex_mono fun o ↦ ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (h o))

theorem annealed_congr (h : ∀ o χ, A o χ ↔ B o χ) : ρ.annealed A = ρ.annealed B :=
  le_antisymm (ρ.annealed_mono fun o χ ↦ (h o χ).1) (ρ.annealed_mono fun o χ ↦ (h o χ).2)

theorem annealed_le_one (A : (E → S) → Clocks N → Prop) : ρ.annealed A ≤ 1 :=
  (ρ.ex_mono fun _ ↦ measureReal_le_one).trans_eq (ρ.ex_const 1)

theorem annealed_or_le (A B : (E → S) → Clocks N → Prop) :
    ρ.annealed (fun o χ ↦ A o χ ∨ B o χ) ≤ ρ.annealed A + ρ.annealed B := by
  rw [annealed, annealed, annealed, ← ex_add]
  exact ρ.ex_mono fun o ↦ measureReal_union_le _ _

theorem annealed_exists_le {ι : Type*} (J : Finset ι) (A : ι → (E → S) → Clocks N → Prop) :
    ρ.annealed (fun o χ ↦ ∃ i ∈ J, A i o χ) ≤ ∑ i ∈ J, ρ.annealed (A i) := by
  simp only [annealed]
  rw [← ex_sum]
  refine ρ.ex_mono fun o ↦ ?_
  have h1 : {χ : Clocks N | ∃ i ∈ J, A i o χ} = ⋃ i ∈ J, {χ | A i o χ} := by
    ext χ
    simp
  rw [h1]
  exact measureReal_biUnion_finset_le _ _

/-- The annealed probability of an event that depends only on the orientations. -/
theorem annealed_env (p : (E → S) → Prop) : (ρ.annealed fun o (_ : Clocks N) ↦ p o) = ρ.pr p := by
  refine ρ.ex_congr fun o ↦ ?_
  by_cases h : p o <;> simp [h, ind]

theorem annealed_split (A B : (E → S) → Clocks N → Prop) (hB : ∀ o, MeasurableSet {χ | B o χ}) :
    ρ.annealed A = ρ.annealed (fun o χ ↦ A o χ ∧ B o χ) + ρ.annealed fun o χ ↦ A o χ ∧ ¬B o χ := by
  rw [annealed, annealed, annealed, ← ex_add]
  exact ρ.ex_congr fun o ↦ (measureReal_inter_add_sdiff (s := {χ | A o χ}) (hB o)).symm

/-- The annealed probability is the integral over the clocks. -/
theorem annealed_eq_integral (hA : ∀ o, MeasurableSet {χ | A o χ}) :
    ρ.annealed A = ∫ χ, ρ.pr (fun o ↦ A o χ) ∂clocksLaw N := by
  have h1 : ∀ o : E → S, Integrable (fun χ ↦ ρ.wt o * ind (A o χ)) (clocksLaw N) := fun o ↦ by
    refine Integrable.const_mul ?_ _
    exact (integrable_const (1 : ℝ)).indicator (hA o)
  simp only [pr, ex]
  rw [integral_finsetSum _ fun o _ ↦ h1 o]
  simp only [annealed, ex]
  refine sum_congr rfl fun o _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  have h2 : (fun χ ↦ ind (A o χ)) = Set.indicator {χ | A o χ} 1 := by
    ext χ
    rfl
  rw [h2, integral_indicator_one (hA o)]

theorem integrable_pr (hA : ∀ o, MeasurableSet {χ | A o χ}) :
    Integrable (fun χ ↦ ρ.pr fun o ↦ A o χ) (clocksLaw N) := by
  simp only [pr, ex]
  refine integrable_finsetSum _ fun o _ ↦ Integrable.const_mul ?_ _
  exact (integrable_const (1 : ℝ)).indicator (hA o)

/-- An inequality that holds for each value of the clocks. -/
theorem annealed_le_mul (hA : ∀ o, MeasurableSet {χ | A o χ}) (hB : ∀ o, MeasurableSet {χ | B o χ}) {κ : ℝ}
    (h : ∀ χ, ρ.pr (fun o ↦ A o χ) ≤ κ * ρ.pr fun o ↦ B o χ) : ρ.annealed A ≤ κ * ρ.annealed B := by
  rw [ρ.annealed_eq_integral hA, ρ.annealed_eq_integral hB, ← integral_const_mul]
  exact integral_mono (ρ.integrable_pr hA) ((ρ.integrable_pr hB).const_mul κ) h

theorem mul_annealed_le (hA : ∀ o, MeasurableSet {χ | A o χ}) (hB : ∀ o, MeasurableSet {χ | B o χ}) {κ : ℝ}
    (h : ∀ χ, κ * ρ.pr (fun o ↦ A o χ) ≤ ρ.pr fun o ↦ B o χ) : κ * ρ.annealed A ≤ ρ.annealed B := by
  rw [ρ.annealed_eq_integral hA, ρ.annealed_eq_integral hB, ← integral_const_mul]
  exact integral_mono ((ρ.integrable_pr hA).const_mul κ) (ρ.integrable_pr hB) h

/-- Countable additivity. -/
theorem hasSum_annealed {ι : Type*} [Countable ι] {A : ι → (E → S) → Clocks N → Prop}
    (hA : ∀ i o, MeasurableSet {χ | A i o χ}) (hd : ∀ i j o χ, A i o χ → A j o χ → i = j) :
    HasSum (fun i ↦ ρ.annealed (A i)) (ρ.annealed fun o χ ↦ ∃ i, A i o χ) := by
  refine hasSum_sum fun o _ ↦ HasSum.mul_left _ ?_
  have h1 : {χ : Clocks N | ∃ i, A i o χ} = ⋃ i, {χ | A i o χ} := by
    ext χ
    simp
  have h2 := measure_iUnion (μ := clocksLaw N) (f := fun i ↦ {χ | A i o χ})
    (fun i j hij ↦ Set.disjoint_left.2 fun χ h h' ↦ hij (hd i j o χ h h')) fun i ↦ hA i o
  have h3 : ∑' i, clocksLaw N {χ | A i o χ} ≠ ⊤ := h2 ▸ measure_ne_top _ _
  simp only [h1, measureReal_def, h2]
  rw [ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top _ _]
  exact (ENNReal.summable_toReal h3).hasSum

/-- An inequality that holds for each value of a random variable with countably many values. -/
theorem annealed_exists_le_mul {ι : Type*} [Countable ι] {A B : ι → (E → S) → Clocks N → Prop}
    (hA : ∀ i o, MeasurableSet {χ | A i o χ}) (hAd : ∀ i j o χ, A i o χ → A j o χ → i = j)
    (hB : ∀ i o, MeasurableSet {χ | B i o χ}) (hBd : ∀ i j o χ, B i o χ → B j o χ → i = j) {κ : ℝ}
    (h : ∀ i, ρ.annealed (A i) ≤ κ * ρ.annealed (B i)) :
    ρ.annealed (fun o χ ↦ ∃ i, A i o χ) ≤ κ * ρ.annealed fun o χ ↦ ∃ i, B i o χ :=
  hasSum_le h (ρ.hasSum_annealed hA hAd) ((ρ.hasSum_annealed hB hBd).mul_left κ)

theorem mul_annealed_exists_le {ι : Type*} [Countable ι] {A B : ι → (E → S) → Clocks N → Prop}
    (hA : ∀ i o, MeasurableSet {χ | A i o χ}) (hAd : ∀ i j o χ, A i o χ → A j o χ → i = j)
    (hB : ∀ i o, MeasurableSet {χ | B i o χ}) (hBd : ∀ i j o χ, B i o χ → B j o χ → i = j) {κ : ℝ}
    (h : ∀ i, κ * ρ.annealed (A i) ≤ ρ.annealed (B i)) :
    κ * ρ.annealed (fun o χ ↦ ∃ i, A i o χ) ≤ ρ.annealed fun o χ ↦ ∃ i, B i o χ :=
  hasSum_le h ((ρ.hasSum_annealed hA hAd).mul_left κ) (ρ.hasSum_annealed hB hBd)

end ProbVec

end RandomGames
