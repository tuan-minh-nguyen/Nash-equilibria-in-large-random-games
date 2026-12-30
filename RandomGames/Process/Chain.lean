module

public import RandomGames.Process.Clock

/-! # Chains that are driven by clocks

At each time `t` and for each pair `(u, v)` of vertices there is a clock `χ t u v`, the random variable
`χ_t^{(u,v)}`. All clocks are independent. If the chain is at `u` at time `t`, then the clocks `χ t u v` decide
about the next vertex. (In the manuscript the clocks are indexed by the number of the crossings from `u` to `v`.
With this choice the next step depends on the past, since only the clock of the chosen edge would be replaced.)

The state of the chain is a pair `(x, h)`, where `x` is the position and `h` records whether the set `D` has been
visited. The transition probabilities `R x h` can depend on `h`.

* `clocksLaw N`: the law of the clocks.
* `chain R D χ`: the chain.
* `UpTo t 𝒜`: the event `𝒜` depends only on the states up to time `t`.
* `clocksLaw_step`: the Markov property.
* `clocksLaw_follow`: a lower bound for the probability that the chain follows a given path after time `t`.
* `ae_frequently_visits`: if a vertex can be reached from each state, then it is visited infinitely often.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal

namespace RandomGames

variable {N : ℕ}

/-- The clocks `χ t u v`. -/
abbrev Clocks (N : ℕ) : Type := ℕ → Profile N → Profile N → ℝ

/-- The law of the clocks at one time. -/
noncomputable def stepLaw (N : ℕ) : Measure (Profile N → Profile N → ℝ) := Measure.pi fun _ ↦ clockLaw N

instance : IsProbabilityMeasure (stepLaw N) := by
  rw [stepLaw]
  infer_instance

/-- The law of the clocks. -/
noncomputable def clocksLaw (N : ℕ) : Measure (Clocks N) := Measure.infinitePi fun _ ↦ stepLaw N

instance : IsProbabilityMeasure (clocksLaw N) := by
  rw [clocksLaw]
  infer_instance

/-- An event for the clocks before time `t` and an event for the clocks at time `t` are independent. -/
theorem clocksLaw_inter {t : ℕ} {E : Set (Clocks N)} (hE : MeasurableSet E)
    (hE' : ∀ χ χ' : Clocks N, (∀ r < t, χ r = χ' r) → χ ∈ E → χ' ∈ E)
    {B : Set (Profile N → Profile N → ℝ)} (hB : MeasurableSet B) :
    (clocksLaw N).real (E ∩ {χ | χ t ∈ B}) = (clocksLaw N).real E * (stepLaw N).real B := by
  have hind : iIndepFun (fun (n : ℕ) (χ : Clocks N) ↦ χ n) (clocksLaw N) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepLaw N) (X := fun _ ω ↦ ω) fun _ ↦ measurable_id
  have h1 := hind.indepFun_finset (range t) {t} (by simp) fun n ↦ measurable_pi_apply n
  -- `E` is the preimage of an event for the first `t` coordinates
  let ext' : (range t → Profile N → Profile N → ℝ) → Clocks N := fun v n ↦
    if h : n ∈ range t then v ⟨n, h⟩ else 0
  have hext : Measurable ext' := by
    refine measurable_pi_lambda _ fun n ↦ ?_
    by_cases h : n ∈ range t
    · have h2 : (fun v ↦ ext' v n) = fun v ↦ v ⟨n, h⟩ := by
        ext1 v
        simp only [ext', h, dif_pos]
      rw [h2]
      exact measurable_pi_apply (⟨n, h⟩ : range t)
    · have h2 : (fun v ↦ ext' v n) = fun _ ↦ 0 := by
        ext1 v
        simp only [ext', h, dif_neg, not_false_iff]
      rw [h2]
      exact measurable_const
  have h2 : E = (fun (χ : Clocks N) (i : range t) ↦ χ i) ⁻¹' (ext' ⁻¹' E) := by
    ext χ
    simp only [Set.mem_preimage]
    constructor
    · exact hE' _ _ fun r hr ↦ by simp [ext', hr]
    · exact hE' _ _ fun r hr ↦ by simp [ext', hr]
  have h3 : {χ : Clocks N | χ t ∈ B} =
      (fun (χ : Clocks N) (i : ({t} : Finset ℕ)) ↦ χ i) ⁻¹' {v | v ⟨t, by simp⟩ ∈ B} := rfl
  have hev : Measurable fun v : ({t} : Finset ℕ) → Profile N → Profile N → ℝ ↦ v ⟨t, by simp⟩ :=
    measurable_pi_apply _
  have h4 := h1.measure_inter_preimage_eq_mul (ext' ⁻¹' E) {v | v ⟨t, by simp⟩ ∈ B} (hext hE) (hev hB)
  rw [← h2, ← h3] at h4
  have h5 : (clocksLaw N) {χ | χ t ∈ B} = stepLaw N B :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stepLaw N) t).measure_preimage hB.nullMeasurableSet
  rw [h5] at h4
  rw [measureReal_def, h4, ENNReal.toReal_mul]
  rfl

/-- The state of the chain: the position, and whether the set `D` has been visited. -/
abbrev State (N : ℕ) : Type := Profile N × Bool

/-- The state after a step to `y`. -/
noncomputable def nextState (D : Finset (Profile N)) (s : State N) (y : Profile N) : State N :=
  (y, s.2 || decide (y ∈ D))

/-- The chain that is driven by the clocks `χ`. -/
noncomputable def chain (R : Profile N → Bool → Profile N → ℝ) (D : Finset (Profile N)) (χ : Clocks N) :
    ℕ → State N
  | 0 => (Profile.zero, decide (Profile.zero ∈ D))
  | t + 1 =>
    nextState D (chain R D χ t)
      (clockChoice (R (chain R D χ t).1 (chain R D χ t).2) (χ t (chain R D χ t).1))

/-- The rows of `R` are probability vectors. -/
structure IsStochastic (R : Profile N → Bool → Profile N → ℝ) : Prop where
  nonneg : ∀ x h y, 0 ≤ R x h y
  sum_eq_one : ∀ x h, ∑ y, R x h y = 1

/-- The event `𝒜` depends only on the states up to time `t`. -/
def UpTo (t : ℕ) (𝒜 : (ℕ → State N) → Prop) : Prop :=
  ∀ z z' : ℕ → State N, (∀ r ≤ t, z r = z' r) → 𝒜 z → 𝒜 z'

theorem UpTo.mono {s t : ℕ} (h : s ≤ t) {𝒜 : (ℕ → State N) → Prop} (h𝒜 : UpTo s 𝒜) : UpTo t 𝒜 :=
  fun z z' hz ↦ h𝒜 z z' fun r hr ↦ hz r (hr.trans h)

theorem UpTo.and {t : ℕ} {𝒜 ℬ : (ℕ → State N) → Prop} (h𝒜 : UpTo t 𝒜) (hℬ : UpTo t ℬ) :
    UpTo t fun z ↦ 𝒜 z ∧ ℬ z := fun z z' hz h ↦ ⟨h𝒜 z z' hz h.1, hℬ z z' hz h.2⟩

theorem upTo_apply {r t : ℕ} (hr : r ≤ t) (p : State N → Prop) : UpTo t fun z ↦ p (z r) :=
  fun z z' hz h ↦ by simpa only [hz r hr] using h

section Chain

variable {R : Profile N → Bool → Profile N → ℝ} {D : Finset (Profile N)}

/-- The states up to time `t` depend only on the clocks before time `t`. -/
theorem chain_congr {t : ℕ} {χ χ' : Clocks N} (h : ∀ r < t, χ r = χ' r) :
    ∀ r ≤ t, chain R D χ r = chain R D χ' r := by
  intro r
  induction r with
  | zero => exact fun _ ↦ rfl
  | succ r ih =>
    intro hr
    rw [chain, chain, ih (by omega), h r (by omega)]

theorem measurableSet_chain_eq (hR : IsStochastic R) (t : ℕ) (s : State N) :
    MeasurableSet {χ : Clocks N | chain R D χ t = s} := by
  induction t generalizing s with
  | zero =>
    simp only [chain]
    exact MeasurableSet.const _
  | succ t ih =>
    have h1 : {χ : Clocks N | chain R D χ (t + 1) = s} = ⋃ s' : State N, ⋃ y : Profile N,
        ({χ | chain R D χ t = s'} ∩ {χ | clockChoice (R s'.1 s'.2) (χ t s'.1) = y}) ∩
          {_χ | nextState D s' y = s} := by
      ext χ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
      · rintro ⟨s', y, ⟨rfl, rfl⟩, h⟩
        exact h
    rw [h1]
    refine MeasurableSet.iUnion fun s' ↦ MeasurableSet.iUnion fun y ↦ ((ih s').inter ?_).inter
      (MeasurableSet.const _)
    have h2 : Measurable fun χ : Clocks N ↦ χ t s'.1 := (measurable_pi_apply s'.1).comp (measurable_pi_apply t)
    exact h2 (measurableSet_clockChoice (hR.sum_eq_one _ _) y)

theorem measurable_chain (hR : IsStochastic R) (t : ℕ) : Measurable fun χ : Clocks N ↦ chain R D χ t :=
  measurable_to_countable' fun s ↦ measurableSet_chain_eq hR t s

/-- An event that depends only on the states up to a given time is measurable. -/
theorem UpTo.measurableSet (hR : IsStochastic R) {t : ℕ} {𝒜 : (ℕ → State N) → Prop} (h : UpTo t 𝒜) :
    MeasurableSet {χ : Clocks N | 𝒜 (chain R D χ)} := by
  have h1 : Measurable fun (χ : Clocks N) (r : Fin (t + 1)) ↦ chain R D χ r :=
    measurable_pi_lambda _ fun r ↦ measurable_chain hR r
  have h2 : {χ : Clocks N | 𝒜 (chain R D χ)} = (fun (χ : Clocks N) (r : Fin (t + 1)) ↦ chain R D χ r) ⁻¹'
      {z | 𝒜 fun r ↦ if hr : r < t + 1 then z ⟨r, hr⟩ else (Profile.zero, false)} := by
    ext χ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · exact h _ _ fun r hr ↦ by rw [dif_pos (by omega)]
    · exact h _ _ fun r hr ↦ by rw [dif_pos (by omega)]
  rw [h2]
  exact h1 (Set.toFinite _).measurableSet

/-- The Markov property. -/
theorem clocksLaw_step (hR : IsStochastic R) {t : ℕ} {𝒜 : (ℕ → State N) → Prop} (h𝒜 : UpTo t 𝒜)
    (s : State N) (y : Profile N) :
    (clocksLaw N).real {χ | (𝒜 (chain R D χ) ∧ chain R D χ t = s) ∧ (chain R D χ (t + 1)).1 = y} =
      (clocksLaw N).real {χ | 𝒜 (chain R D χ) ∧ chain R D χ t = s} * R s.1 s.2 y := by
  have hE : UpTo t fun z ↦ 𝒜 z ∧ z t = s := h𝒜.and (upTo_apply le_rfl (· = s))
  have hB : MeasurableSet {ξ : Profile N → Profile N → ℝ | clockChoice (R s.1 s.2) (ξ s.1) = y} :=
    (measurable_pi_apply s.1 : Measurable fun ξ : Profile N → Profile N → ℝ ↦ ξ s.1)
      (measurableSet_clockChoice (hR.sum_eq_one s.1 s.2) y)
  have h1 := clocksLaw_inter (t := t) (hE.measurableSet (D := D) hR)
    (fun χ χ' h hχ ↦ hE _ _ (chain_congr h) hχ) hB
  have h2 : {χ : Clocks N | (𝒜 (chain R D χ) ∧ chain R D χ t = s) ∧ (chain R D χ (t + 1)).1 = y} =
      {χ | 𝒜 (chain R D χ) ∧ chain R D χ t = s} ∩
        {χ | χ t ∈ {ξ : Profile N → Profile N → ℝ | clockChoice (R s.1 s.2) (ξ s.1) = y}} := by
    ext χ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine and_congr_right fun h ↦ ?_
    rw [chain, h.2]
    rfl
  rw [h2, h1]
  congr 1
  have h3 := (measurePreserving_eval (fun _ : Profile N ↦ clockLaw N) s.1).measure_preimage
    (measurableSet_clockChoice (hR.sum_eq_one s.1 s.2) y).nullMeasurableSet
  rw [← clockLaw_clockChoice (hR.nonneg s.1 s.2) (hR.sum_eq_one s.1 s.2) y, measureReal_def, measureReal_def,
    ← h3]
  rfl

/-- The probability of an event is the sum over the states at time `t`. -/
theorem clocksLaw_eq_sum (hR : IsStochastic R) (t : ℕ) {E : Set (Clocks N)} (hE : MeasurableSet E) :
    (clocksLaw N).real E = ∑ s, (clocksLaw N).real {χ | χ ∈ E ∧ chain R D χ t = s} := by
  rw [← measureReal_biUnion_finset (s := univ)]
  · congr 1
    ext χ
    simp
  · intro s _ s' _ hs
    exact Set.disjoint_left.2 fun χ h h' ↦ hs (h.2.symm.trans h'.2)
  · exact fun s _ ↦ hE.inter (measurableSet_chain_eq hR t s)

/-- A lower bound for the probability of one step. -/
theorem clocksLaw_step_ge (hR : IsStochastic R) {t : ℕ} {𝒜 : (ℕ → State N) → Prop} (h𝒜 : UpTo t 𝒜)
    {ε : ℝ} {y : Profile N} (h : ∀ z, 𝒜 z → ε ≤ R (z t).1 (z t).2 y) :
    ε * (clocksLaw N).real {χ | 𝒜 (chain R D χ)} ≤
      (clocksLaw N).real {χ | 𝒜 (chain R D χ) ∧ (chain R D χ (t + 1)).1 = y} := by
  have h1 : UpTo (t + 1) fun z : ℕ → State N ↦ 𝒜 z ∧ (z (t + 1)).1 = y :=
    (h𝒜.mono (by omega)).and (upTo_apply le_rfl fun s ↦ s.1 = y)
  rw [clocksLaw_eq_sum hR t (h𝒜.measurableSet (D := D) hR), clocksLaw_eq_sum hR t (h1.measurableSet (D := D) hR),
    mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  have h2 : {χ : Clocks N | χ ∈ {χ | 𝒜 (chain R D χ) ∧ (chain R D χ (t + 1)).1 = y} ∧ chain R D χ t = s} =
      {χ | (𝒜 (chain R D χ) ∧ chain R D χ t = s) ∧ (chain R D χ (t + 1)).1 = y} := by
    ext χ
    simp only [Set.mem_ofPred_eq]
    tauto
  rw [h2, clocksLaw_step hR h𝒜 s y, mul_comm]
  by_cases hs : ∃ χ, 𝒜 (chain R D χ) ∧ chain R D χ t = s
  · obtain ⟨χ, hχ, rfl⟩ := hs
    exact mul_le_mul_of_nonneg_left (h _ hχ) measureReal_nonneg
  · have h3 : {χ : Clocks N | χ ∈ {χ | 𝒜 (chain R D χ)} ∧ chain R D χ t = s} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      exact fun χ hχ ↦ hs ⟨χ, hχ⟩
    have h4 : {χ : Clocks N | 𝒜 (chain R D χ) ∧ chain R D χ t = s} = ∅ := h3
    rw [h3, h4]
    simp

/-- A lower bound for the probability that the chain follows the path `y 0, y 1, …, y ℓ` after time `t`. -/
theorem clocksLaw_follow (hR : IsStochastic R) {t : ℕ} {𝒜 : (ℕ → State N) → Prop} (h𝒜 : UpTo t 𝒜)
    {ε : ℝ} (hε : 0 ≤ ε) (y : ℕ → Profile N) (h0 : ∀ z, 𝒜 z → (z t).1 = y 0) (ℓ : ℕ)
    (h : ∀ j < ℓ, ∀ b, ε ≤ R (y j) b (y (j + 1))) :
    ε ^ ℓ * (clocksLaw N).real {χ | 𝒜 (chain R D χ)} ≤
      (clocksLaw N).real {χ | 𝒜 (chain R D χ) ∧ ∀ j ≤ ℓ, (chain R D χ (t + j)).1 = y j} := by
  induction ℓ with
  | zero =>
    rw [pow_zero, one_mul]
    refine measureReal_mono fun χ hχ ↦ ⟨hχ, fun j hj ↦ ?_⟩
    rw [Nat.le_zero.1 hj]
    exact h0 _ hχ
  | succ ℓ ih =>
    have h1 : UpTo (t + ℓ) fun z : ℕ → State N ↦ 𝒜 z ∧ ∀ j ≤ ℓ, (z (t + j)).1 = y j := by
      refine (h𝒜.mono (by omega)).and fun z z' hz h j hj ↦ ?_
      rw [← hz _ (by omega)]
      exact h j hj
    have h2 := clocksLaw_step_ge (D := D) hR h1 (ε := ε) (y := y (ℓ + 1)) fun z hz ↦ by
      rw [hz.2 ℓ le_rfl]
      exact h ℓ (by omega) _
    have h3 := mul_le_mul_of_nonneg_left (ih fun j hj ↦ h j (by omega)) hε
    rw [← mul_assoc, ← pow_succ'] at h3
    refine (h3.trans h2).trans (measureReal_mono fun χ hχ ↦ ⟨hχ.1.1, fun j hj ↦ ?_⟩)
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · exact hχ.1.2 j hj
    · exact hχ.2

/-! ### Recurrence -/

/-- A step with positive probability. -/
def PosStep (R : Profile N → Bool → Profile N → ℝ) (D : Finset (Profile N)) (s s' : State N) : Prop :=
  0 < R s.1 s.2 s'.1 ∧ s' = nextState D s s'.1

/-- The probability that the vertex `z` is not visited in the next `n` steps, if the state is `s`. -/
noncomputable def avoidProb (R : Profile N → Bool → Profile N → ℝ) (D : Finset (Profile N)) (z : Profile N) :
    ℕ → State N → ℝ
  | 0, _ => 1
  | n + 1, s => ∑ y ∈ univ.erase z, R s.1 s.2 y * avoidProb R D z n (nextState D s y)

theorem avoidProb_nonneg (hR : IsStochastic R) (z : Profile N) (n : ℕ) (s : State N) :
    0 ≤ avoidProb R D z n s := by
  induction n generalizing s with
  | zero => exact zero_le_one
  | succ n ih => exact sum_nonneg fun y _ ↦ mul_nonneg (hR.nonneg _ _ _) (ih _)

theorem avoidProb_le_one (hR : IsStochastic R) (z : Profile N) (n : ℕ) (s : State N) :
    avoidProb R D z n s ≤ 1 := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    calc avoidProb R D z (n + 1) s ≤ ∑ y ∈ univ.erase z, R s.1 s.2 y :=
          sum_le_sum fun y _ ↦ mul_le_of_le_one_right (hR.nonneg _ _ _) (ih _)
      _ ≤ ∑ y, R s.1 s.2 y := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun y _ _ ↦ hR.nonneg _ _ _
      _ = 1 := hR.sum_eq_one _ _

/-- If the vertex `z` can be reached from `s`, then it is visited with positive probability. -/
theorem exists_avoidProb_lt_one (hR : IsStochastic R) {z : Profile N} {s s' : State N}
    (h : Relation.TransGen (PosStep R D) s s') (hs' : s'.1 = z) : ∃ n, avoidProb R D z n s < 1 := by
  induction h using Relation.TransGen.head_induction_on with
  | @single a ha =>
    refine ⟨1, ?_⟩
    have h1 : 0 < R a.1 a.2 z := hs' ▸ ha.1
    have h2 := add_sum_erase univ (R a.1 a.2) (mem_univ z)
    rw [hR.sum_eq_one] at h2
    simp only [avoidProb, mul_one]
    linarith
  | @head a c hac _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    have h2 := add_sum_erase univ (R a.1 a.2) (mem_univ z)
    rw [hR.sum_eq_one] at h2
    have hle : ∀ y ∈ univ.erase z, R a.1 a.2 y * avoidProb R D z n (nextState D a y) ≤ R a.1 a.2 y :=
      fun y _ ↦ mul_le_of_le_one_right (hR.nonneg _ _ _) (avoidProb_le_one hR z n _)
    by_cases hcz : c.1 = z
    · have h3 : 0 < R a.1 a.2 z := hcz ▸ hac.1
      have := sum_le_sum hle
      rw [avoidProb]
      linarith
    · have h3 : ∑ y ∈ univ.erase z, R a.1 a.2 y * avoidProb R D z n (nextState D a y) <
          ∑ y ∈ univ.erase z, R a.1 a.2 y := by
        refine sum_lt_sum hle ⟨c.1, mem_erase.2 ⟨hcz, mem_univ _⟩, ?_⟩
        rw [← hac.2]
        exact mul_lt_of_lt_one_right hac.1 hn
      have := hR.nonneg a.1 a.2 z
      rw [avoidProb]
      linarith

theorem avoidProb_add_le (hR : IsStochastic R) (z : Profile N) {ρ : ℝ} (k : ℕ)
    (h : ∀ s, avoidProb R D z k s ≤ ρ) (n : ℕ) (s : State N) :
    avoidProb R D z (n + k) s ≤ ρ * avoidProb R D z n s := by
  induction n generalizing s with
  | zero => simpa [avoidProb] using h s
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by ring, avoidProb, avoidProb, mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    calc R s.1 s.2 y * avoidProb R D z (n + k) (nextState D s y)
        ≤ R s.1 s.2 y * (ρ * avoidProb R D z n (nextState D s y)) :=
          mul_le_mul_of_nonneg_left (ih _) (hR.nonneg _ _ _)
      _ = _ := by ring

theorem avoidProb_antitone (hR : IsStochastic R) (z : Profile N) (s : State N) :
    Antitone fun n ↦ avoidProb R D z n s := by
  intro n k hnk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
  have := avoidProb_add_le hR z j (avoidProb_le_one (D := D) hR z j) n s
  simpa using this

/-- If the vertex `z` can be reached from each state, then the probability that it is not visited in the next `n`
steps tends to zero. -/
theorem tendsto_avoidProb (hR : IsStochastic R) {z : Profile N}
    (h : ∀ s, ∃ s', Relation.TransGen (PosStep R D) s s' ∧ s'.1 = z) (s : State N) :
    Tendsto (fun n ↦ avoidProb R D z n s) atTop (nhds 0) := by
  have h1 : ∀ s, ∃ n, avoidProb R D z n s < 1 := fun s ↦ by
    obtain ⟨s', hs, hz⟩ := h s
    exact exists_avoidProb_lt_one hR hs hz
  choose n hn using h1
  let L := univ.sup n
  obtain ⟨s₀, -, hs₀⟩ := exists_max_image univ (fun s ↦ avoidProb R D z L s) ⟨s, mem_univ s⟩
  set ρ := avoidProb R D z L s₀
  have hρ1 : ρ < 1 := (avoidProb_antitone hR z s₀ (le_sup (mem_univ s₀))).trans_lt (hn s₀)
  have hρ0 : 0 ≤ ρ := avoidProb_nonneg hR z L s₀
  have h2 : ∀ j, avoidProb R D z (j * L) s ≤ ρ ^ j := by
    intro j
    induction j with
    | zero => simp [avoidProb]
    | succ j ih =>
      rw [add_mul, one_mul, pow_succ']
      exact (avoidProb_add_le hR z L (fun s ↦ hs₀ s (mem_univ s)) _ s).trans
        (mul_le_mul_of_nonneg_left ih hρ0)
  have h3 : Tendsto (fun j ↦ avoidProb R D z (j * L) s) atTop (nhds 0) :=
    squeeze_zero (fun j ↦ avoidProb_nonneg hR z _ s) h2 (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
  rw [Metric.tendsto_atTop] at h3 ⊢
  intro ε hε
  obtain ⟨j, hj⟩ := h3 ε hε
  refine ⟨j * L, fun k hk ↦ ?_⟩
  have h4 := hj j le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (avoidProb_nonneg hR z _ s)] at h4 ⊢
  exact (avoidProb_antitone hR z s hk).trans_lt h4

/-- The probability that `z` is not visited in the next `n` steps. -/
theorem clocksLaw_avoid (hR : IsStochastic R) (z : Profile N) (n : ℕ) {t : ℕ} {𝒜 : (ℕ → State N) → Prop}
    (h𝒜 : UpTo t 𝒜) (s : State N) :
    (clocksLaw N).real {χ | (𝒜 (chain R D χ) ∧ chain R D χ t = s) ∧
      ∀ j < n, (chain R D χ (t + 1 + j)).1 ≠ z} =
      (clocksLaw N).real {χ | 𝒜 (chain R D χ) ∧ chain R D χ t = s} * avoidProb R D z n s := by
  induction n generalizing t 𝒜 s with
  | zero => simp [avoidProb]
  | succ n ih =>
    have hs : UpTo t fun z ↦ 𝒜 z ∧ z t = s := h𝒜.and (upTo_apply le_rfl (· = s))
    have h1 : ∀ y, UpTo (t + 1) fun z : ℕ → State N ↦ (𝒜 z ∧ z t = s) ∧ (z (t + 1)).1 = y := fun y ↦
      (hs.mono (by omega)).and (upTo_apply le_rfl fun s ↦ s.1 = y)
    have h2 : ∀ y, UpTo (t + 1 + n) fun z' : ℕ → State N ↦
        ((𝒜 z' ∧ z' t = s) ∧ (z' (t + 1)).1 = y) ∧ ∀ j < n, (z' (t + 1 + 1 + j)).1 ≠ z := fun y ↦
      ((h1 y).mono (by omega)).and fun z₁ z₂ hz h j hj ↦ by
        rw [← hz _ (by omega)]
        exact h j hj
    have h3 : {χ : Clocks N | (𝒜 (chain R D χ) ∧ chain R D χ t = s) ∧
        ∀ j < n + 1, (chain R D χ (t + 1 + j)).1 ≠ z} = ⋃ y ∈ univ.erase z,
        {χ | ((𝒜 (chain R D χ) ∧ chain R D χ t = s) ∧ (chain R D χ (t + 1)).1 = y) ∧
          ∀ j < n, (chain R D χ (t + 1 + 1 + j)).1 ≠ z} := by
      ext χ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_erase, mem_univ, and_true, exists_prop]
      constructor
      · rintro ⟨h4, h5⟩
        refine ⟨_, h5 0 (by omega), ⟨h4, rfl⟩, fun j hj ↦ ?_⟩
        have := h5 (j + 1) (by omega)
        rwa [show t + 1 + 1 + j = t + 1 + (j + 1) by ring]
      · rintro ⟨y, hy, ⟨h4, rfl⟩, h5⟩
        refine ⟨h4, fun j hj ↦ ?_⟩
        rcases j with _ | j
        · exact hy
        · have := h5 j (by omega)
          rwa [show t + 1 + (j + 1) = t + 1 + 1 + j by ring]
    rw [h3, measureReal_biUnion_finset, avoidProb, mul_sum]
    · refine sum_congr rfl fun y _ ↦ ?_
      have h4 := ih (h1 y) (nextState D s y)
      have h5 : ∀ χ : Clocks N, ((𝒜 (chain R D χ) ∧ chain R D χ t = s) ∧ (chain R D χ (t + 1)).1 = y) ∧
          chain R D χ (t + 1) = nextState D s y ↔
          (𝒜 (chain R D χ) ∧ chain R D χ t = s) ∧ (chain R D χ (t + 1)).1 = y := by
        intro χ
        refine and_iff_left_of_imp fun h ↦ ?_
        have hst : chain R D χ t = s := h.1.2
        have h6 := h.2
        rw [chain, hst] at h6 ⊢
        simp only [nextState] at h6 ⊢
        rw [h6]
      simp only [h5] at h4
      rw [h4, clocksLaw_step hR h𝒜 s y, mul_assoc]
    · intro y _ y' _ hy
      exact Set.disjoint_left.2 fun χ h h' ↦ hy (h.1.2.symm.trans h'.1.2)
    · exact fun y _ ↦ (h2 y).measurableSet hR

/-- If the vertex `z` can be reached from each state, then it is visited infinitely often. -/
theorem ae_frequently_visits (hR : IsStochastic R) {z : Profile N}
    (h : ∀ s, ∃ s', Relation.TransGen (PosStep R D) s s' ∧ s'.1 = z) :
    ∀ᵐ χ ∂clocksLaw N, ∀ t, ∃ r > t, (chain R D χ r).1 = z := by
  rw [ae_all_iff]
  intro t
  have h1 : ∀ s, (clocksLaw N).real {χ : Clocks N | chain R D χ t = s ∧
      ∀ j, (chain R D χ (t + 1 + j)).1 ≠ z} = 0 := by
    intro s
    refine le_antisymm (ge_of_tendsto' (tendsto_avoidProb hR h s) fun n ↦ ?_) measureReal_nonneg
    have h2 := clocksLaw_avoid hR z n (D := D) (t := t) (𝒜 := fun _ ↦ True) (fun _ _ _ h ↦ h) s
    simp only [true_and] at h2
    calc (clocksLaw N).real {χ : Clocks N | chain R D χ t = s ∧ ∀ j, (chain R D χ (t + 1 + j)).1 ≠ z}
        ≤ (clocksLaw N).real {χ : Clocks N | chain R D χ t = s ∧
            ∀ j < n, (chain R D χ (t + 1 + j)).1 ≠ z} :=
          measureReal_mono fun χ hχ ↦ ⟨hχ.1, fun j _ ↦ hχ.2 j⟩
      _ = _ := h2
      _ ≤ 1 * avoidProb R D z n s :=
          mul_le_mul_of_nonneg_right measureReal_le_one (avoidProb_nonneg hR z n s)
      _ = _ := one_mul _
  have h2 : ∀ s, ∀ᵐ χ ∂clocksLaw N, ¬(chain R D χ t = s ∧ ∀ j, (chain R D χ (t + 1 + j)).1 ≠ z) := by
    intro s
    rw [ae_iff]
    simp only [not_not]
    exact (measureReal_eq_zero_iff).1 (h1 s)
  filter_upwards [ae_all_iff.2 h2] with χ hχ
  have h3 := hχ (chain R D χ t)
  push Not at h3
  obtain ⟨j, hj⟩ := h3 rfl
  exact ⟨t + 1 + j, by omega, hj⟩

end Chain

end RandomGames
