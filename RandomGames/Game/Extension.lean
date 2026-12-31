module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import RandomGames.Game.Transfer

/-! # The extension of the process on an arbitrary probability space

Let `G` be a random partially oriented hypercube, let `𝒟` be the set of the designated vertices, and let `X̃` be a process
that, given `G` and `𝒟`, moves like the extension of Definition 3.1. The probabilities of the events that depend on `G`,
`𝒟` and `X̃` are integrals of annealed probabilities for the canonical construction.

* `map_path_eq`: two processes with the same finite-dimensional laws have the same law on the space of paths.
* `IsExtendedChain`: the condition on the process.
* `IsExtendedChain.cond_path`: the conditional law of the path is the one of the canonical construction.
* `IsExtendedChain.measureReal_eq_integral`: the formula for the probabilities, if the designated vertices are chosen
  independently of `G`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace RandomGames

/-! ### The law of a process on the space of paths -/

section Path

variable {Ω Ω' V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype V] [MeasurableSpace V]
  [MeasurableSingletonClass V]

/-- An event that depends on finitely many steps is a measurable subset of the space of paths. -/
theorem measurableSet_path (t : ℕ) {𝒜 : (ℕ → V) → Prop} (h𝒜 : ∀ x x', (∀ s ≤ t, x s = x' s) → 𝒜 x → 𝒜 x') :
    MeasurableSet {x : ℕ → V | 𝒜 x} := by
  have h1 : {x : ℕ → V | 𝒜 x} = (fun (x : ℕ → V) (i : Fin (t + 1)) ↦ x i) ⁻¹' {y | 𝒜 (stopPath y)} := by
    ext x
    exact ⟨h𝒜 _ _ fun s hs ↦ (stopPath_apply x hs).symm, h𝒜 _ _ fun s hs ↦ stopPath_apply x hs⟩
  rw [h1]
  exact (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _) (Set.toFinite _).measurableSet

/-- Two processes with the same finite-dimensional laws have the same law on the space of paths. -/
theorem map_path_eq {Q : Measure Ω} [IsProbabilityMeasure Q] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {X : ℕ → Ω → V} {X' : ℕ → Ω' → V} (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (h : ∀ t (x : ℕ → V), Q {ω | ∀ s ≤ t, X s ω = x s} = Q' {ω | ∀ s ≤ t, X' s ω = x s}) :
    Q.map (fun ω t ↦ X t ω) = Q'.map (fun ω t ↦ X' t ω) := by
  have h1 : Measurable fun ω t ↦ X t ω := measurable_pi_lambda _ hX
  have h2 : Measurable fun ω t ↦ X' t ω := measurable_pi_lambda _ hX'
  have := Measure.isProbabilityMeasure_map (μ := Q) h1.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := Q') h2.aemeasurable
  refine ext_of_generate_finite (measurableCylinders fun _ : ℕ ↦ V) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun A hA ↦ ?_) (by rw [measure_univ, measure_univ])
  obtain ⟨I, B, hB, rfl⟩ := (mem_measurableCylinders _).1 hA
  have hAm : MeasurableSet (cylinder (α := fun _ : ℕ ↦ V) I B) := MeasurableSet.cylinder I hB
  rw [Measure.map_apply h1 hAm, Measure.map_apply h2 hAm]
  refine measure_eq_of_cylinder (fun t v ↦ hX t (measurableSet_singleton v))
    (fun t v ↦ hX' t (measurableSet_singleton v)) h (I.sup id) (𝒜 := fun x ↦ x ∈ cylinder (α := fun _ : ℕ ↦ V) I B)
    fun x x' hx hxA ↦ ?_
  rw [mem_cylinder] at hxA ⊢
  have h3 : I.restrict x' = I.restrict x := by
    funext i
    exact (hx i (le_sup (f := id) i.2)).symm
  rwa [h3]

end Path

/-- The integral of a function of a random variable with finitely many values. -/
theorem integral_comp_finite {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype α]
    {f : Ω → α} (hf : ∀ a, MeasurableSet {ω | f ω = a}) (q : α → ℝ) :
    ∫ ω, q (f ω) ∂P = ∑ a, P.real {ω | f ω = a} * q a := by
  have h1 : (fun ω ↦ q (f ω)) = fun ω ↦ ∑ a, {ω | f ω = a}.indicator (fun _ ↦ q a) ω := by
    funext ω
    simp [Set.indicator_apply]
  rw [h1, integral_finsetSum _ fun a _ ↦ (integrable_const _).indicator (hf a)]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [integral_indicator_const _ (hf a), smul_eq_mul]

theorem integrable_comp_finite {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype α]
    {f : Ω → α} (hf : ∀ a, MeasurableSet {ω | f ω = a}) (q : α → ℝ) : Integrable (fun ω ↦ q (f ω)) P := by
  have h1 : (fun ω ↦ q (f ω)) = fun ω ↦ ∑ a, {ω | f ω = a}.indicator (fun _ ↦ q a) ω := by
    funext ω
    simp [Set.indicator_apply]
  rw [h1]
  exact integrable_finsetSum _ fun a _ ↦ (integrable_const _).indicator (hf a)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Given that `G = o` and `𝒟 = D`, the process `X` starts from `0`, moves with the transition probabilities `p o` until
the first visit of `D`, and like the simple random walk on the hypercube afterwards. -/
structure IsExtendedChain (P : Measure Ω) (G : Ω → Orientation N) (𝒟 : Ω → Finset (Profile N))
    (X : ℕ → Ω → Profile N) (p : Orientation N → Profile N → Profile N → ℝ) : Prop where
  start : ∀ o D, P {ω | G ω = o ∧ 𝒟 ω = D} ≠ 0 →
    ProbabilityTheory.cond P {ω | G ω = o ∧ 𝒟 ω = D} {ω | X 0 ω = Profile.zero} = 1
  step : ∀ o D, P {ω | G ω = o ∧ 𝒟 ω = D} ≠ 0 → ∀ (t : ℕ) (x : ℕ → Profile N),
    ProbabilityTheory.cond P {ω | G ω = o ∧ 𝒟 ω = D} {ω | ∀ s ≤ t + 1, X s ω = x s} =
      ProbabilityTheory.cond P {ω | G ω = o ∧ 𝒟 ω = D} {ω | ∀ s ≤ t, X s ω = x s} *
        ENNReal.ofReal (row p o (x t) (decide (∃ s ≤ t, x s ∈ D)) (x (t + 1)))

variable {p : Orientation N → Profile N → Profile N → ℝ} {c : ℝ}

theorem measurable_walk (hN : 1 ≤ N) (hp : IsTransition p c) (o : Orientation N) (D : Finset (Profile N)) (t : ℕ) :
    Measurable fun χ : Clocks N ↦ walk p o D χ t :=
  measurable_fst.comp (measurable_chain (isStochastic_row hN hp o) t)

/-- The finite-dimensional laws of the extended process that is constructed from the clocks. -/
theorem clocksLaw_cylinder_walk (hN : 1 ≤ N) (hp : IsTransition p c) (o : Orientation N) (D : Finset (Profile N))
    (t : ℕ) (x : ℕ → Profile N) :
    clocksLaw N {χ | ∀ s ≤ t + 1, walk p o D χ s = x s} =
      clocksLaw N {χ | ∀ s ≤ t, walk p o D χ s = x s} *
        ENNReal.ofReal (row p o (x t) (decide (∃ s ≤ t, x s ∈ D)) (x (t + 1))) := by
  have h1 := clocksLaw_step (D := D) (isStochastic_row hN hp o) (t := t) (𝒜 := fun z ↦ ∀ s ≤ t, (z s).1 = x s)
    (fun z z' hz h s hs ↦ hz s hs ▸ h s hs) (x t, decide (∃ s ≤ t, x s ∈ D)) (x (t + 1))
  -- the second component of the state is determined by the path
  have h0 : ∀ χ : Clocks N, (∀ s ≤ t, walk p o D χ s = x s) →
      chain (row p o) D χ t = (x t, decide (∃ s ≤ t, x s ∈ D)) := fun χ h ↦ by
    refine Prod.ext (h t le_rfl) ?_
    rw [Bool.eq_iff_iff, chain_snd_iff, decide_eq_true_iff]
    exact exists_congr fun s ↦ and_congr_right fun hs ↦ by rw [h s hs]
  have h2 : {χ : Clocks N | (∀ s ≤ t, (chain (row p o) D χ s).1 = x s) ∧
      chain (row p o) D χ t = (x t, decide (∃ s ≤ t, x s ∈ D))} = {χ | ∀ s ≤ t, walk p o D χ s = x s} :=
    Set.ext fun χ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h0 χ h⟩⟩
  have h3 : {χ : Clocks N | ((∀ s ≤ t, (chain (row p o) D χ s).1 = x s) ∧
      chain (row p o) D χ t = (x t, decide (∃ s ≤ t, x s ∈ D))) ∧ (chain (row p o) D χ (t + 1)).1 = x (t + 1)} =
      {χ | ∀ s ≤ t + 1, walk p o D χ s = x s} := by
    ext χ
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩ s hs
      rcases Nat.le_succ_iff.1 hs with hs | rfl
      · exact h s hs
      · exact h'
    · intro h
      have h4 : ∀ s ≤ t, walk p o D χ s = x s := fun s hs ↦ h s (by omega)
      exact ⟨⟨h4, h0 χ h4⟩, h (t + 1) le_rfl⟩
  rw [h2, h3] at h1
  rw [← ofReal_measureReal (μ := clocksLaw N) (s := {χ | ∀ s ≤ t + 1, walk p o D χ s = x s}), h1,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Orientation N} {𝒟 : Ω → Finset (Profile N)}
  {X : ℕ → Ω → Profile N}

theorem IsExtendedChain.cond_cylinder (h : IsExtendedChain P G 𝒟 X p) (hN : 1 ≤ N) (hp : IsTransition p c)
    (hX : ∀ t, Measurable (X t)) {o : Orientation N} {D : Finset (Profile N)}
    (hoD : P {ω | G ω = o ∧ 𝒟 ω = D} ≠ 0) (t : ℕ) (x : ℕ → Profile N) :
    ProbabilityTheory.cond P {ω | G ω = o ∧ 𝒟 ω = D} {ω | ∀ s ≤ t, X s ω = x s} =
      clocksLaw N {χ | ∀ s ≤ t, walk p o D χ s = x s} := by
  induction t with
  | zero =>
    have := cond_isProbabilityMeasure (μ := P) hoD
    simp only [Nat.le_zero, forall_eq, walk_zero]
    by_cases hx : Profile.zero = x 0
    · rw [← hx, h.start o D hoD]
      simp
    · have h3 : ProbabilityTheory.cond P {ω | G ω = o ∧ 𝒟 ω = D} {ω | X 0 ω = Profile.zero}ᶜ = 0 :=
        (prob_compl_eq_zero_iff (hX 0 (measurableSet_singleton _))).2 (h.start o D hoD)
      have h4 : ProbabilityTheory.cond P {ω | G ω = o ∧ 𝒟 ω = D} {ω | X 0 ω = x 0} = 0 :=
        measure_mono_null (fun ω (hω : X 0 ω = x 0) (hω' : X 0 ω = Profile.zero) ↦ hx (hω'.symm.trans hω)) h3
      rw [h4]
      simp [hx]
  | succ t ih => rw [h.step o D hoD, clocksLaw_cylinder_walk hN hp, ih]

/-- Given that `G = o` and `𝒟 = D`, the law of the path is the one of the canonical construction. -/
theorem IsExtendedChain.cond_path (h : IsExtendedChain P G 𝒟 X p) (hN : 1 ≤ N) (hp : IsTransition p c)
    (hX : ∀ t, Measurable (X t)) {o : Orientation N} {D : Finset (Profile N)}
    (hoD : P {ω | G ω = o ∧ 𝒟 ω = D} ≠ 0) {𝒜 : (ℕ → Profile N) → Prop} (h𝒜 : MeasurableSet {x | 𝒜 x}) :
    ProbabilityTheory.cond P {ω | G ω = o ∧ 𝒟 ω = D} {ω | 𝒜 fun t ↦ X t ω} =
      clocksLaw N {χ | 𝒜 (walk p o D χ)} := by
  have := cond_isProbabilityMeasure (μ := P) hoD
  have h1 := map_path_eq hX (measurable_walk hN hp o D) (h.cond_cylinder hN hp hX hoD)
  have h2 := DFunLike.congr_fun h1 {x | 𝒜 x}
  rwa [Measure.map_apply (measurable_pi_lambda _ hX) h𝒜,
    Measure.map_apply (measurable_pi_lambda _ (measurable_walk hN hp o D)) h𝒜] at h2

theorem IsExtendedChain.measureReal_inter (h : IsExtendedChain P G 𝒟 X p) (hN : 1 ≤ N) (hp : IsTransition p c)
    (hX : ∀ t, Measurable (X t)) {o : Orientation N} {D : Finset (Profile N)}
    (hoD : MeasurableSet {ω | G ω = o ∧ 𝒟 ω = D}) {𝒜 : (ℕ → Profile N) → Prop} (h𝒜 : MeasurableSet {x | 𝒜 x}) :
    P.real ({ω | G ω = o ∧ 𝒟 ω = D} ∩ {ω | 𝒜 fun t ↦ X t ω}) =
      P.real {ω | G ω = o ∧ 𝒟 ω = D} * (clocksLaw N).real {χ | 𝒜 (walk p o D χ)} := by
  by_cases h0 : P {ω | G ω = o ∧ 𝒟 ω = D} = 0
  · rw [measureReal_def, measureReal_def, h0, measure_mono_null Set.inter_subset_left h0]
    simp
  · rw [measureReal_def, ← cond_mul_eq_inter hoD, ENNReal.toReal_mul, mul_comm, h.cond_path hN hp hX h0 h𝒜]
    rfl

/-- The choice of the designated vertices: `a ω o` is the set of the designated vertices for the oriented hypercube `o`.
It is independent of `G`. The probability of an event is the integral of the annealed probabilities for the given values
of `a`. -/
theorem IsExtendedChain.measureReal_eq_integral (h : IsExtendedChain P G 𝒟 X p) (hN : 1 ≤ N)
    (hp : IsTransition p c) (hX : ∀ t, Measurable (X t)) {ρ : ProbVec SignType}
    (hG : ∀ o, MeasurableSet {ω | G ω = o}) (hlaw : ∀ o, P.real {ω | G ω = o} = ρ.wt o)
    {a : Ω → Orientation N → Finset (Profile N)} (ha : ∀ o D, MeasurableSet {ω | a ω o = D})
    (h𝒟 : ∀ ω, 𝒟 ω = a ω (G ω))
    (hind : ∀ o D, P.real {ω | G ω = o ∧ a ω o = D} = P.real {ω | G ω = o} * P.real {ω | a ω o = D})
    {𝓔 : Orientation N → Finset (Profile N) → (ℕ → Profile N) → Prop}
    (h𝓔 : ∀ o D, MeasurableSet {x | 𝓔 o D x}) :
    P.real {ω | 𝓔 (G ω) (𝒟 ω) fun t ↦ X t ω} =
      ∫ ω, ρ.annealed (fun (o : Orientation N) (χ : Clocks N) ↦ 𝓔 o (a ω o) (walk p o (a ω o) χ)) ∂P := by
  have hset : ∀ o D, {ω | G ω = o ∧ 𝒟 ω = D} = {ω | G ω = o ∧ a ω o = D} := fun o D ↦ by
    ext ω
    refine and_congr_right fun ho ↦ ?_
    rw [h𝒟, show G ω = o from ho]
  have hmeas : ∀ o D, MeasurableSet {ω | G ω = o ∧ 𝒟 ω = D} := fun o D ↦ by
    rw [hset]
    exact (hG o).inter (ha o D)
  -- the left-hand side
  let J : Finset (Orientation N × Finset (Profile N)) := univ ×ˢ univ
  have h1 : {ω | 𝓔 (G ω) (𝒟 ω) fun t ↦ X t ω} =
      ⋃ z ∈ J, ({ω | G ω = z.1 ∧ 𝒟 ω = z.2} ∩ {ω | 𝓔 z.1 z.2 fun t ↦ X t ω}) := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · exact fun hω ↦ ⟨(G ω, 𝒟 ω), mem_product.2 ⟨mem_univ _, mem_univ _⟩, ⟨rfl, rfl⟩, hω⟩
    · rintro ⟨⟨o, D⟩, -, ⟨rfl, rfl⟩, hω⟩
      exact hω
  have hpath : ∀ o D, MeasurableSet {ω | 𝓔 o D fun t ↦ X t ω} := fun o D ↦
    (measurable_pi_lambda (fun ω t ↦ X t ω) hX) (h𝓔 o D)
  have h2 := measureReal_biUnion_finset (μ := P) (s := J)
    (f := fun z ↦ {ω | G ω = z.1 ∧ 𝒟 ω = z.2} ∩ {ω | 𝓔 z.1 z.2 fun t ↦ X t ω})
    (fun z _ z' _ hzz' ↦ Set.disjoint_left.2 fun ω h3 h4 ↦
      hzz' (Prod.ext (h3.1.1.symm.trans h4.1.1) (h3.1.2.symm.trans h4.1.2)))
    fun z _ ↦ (hmeas z.1 z.2).inter (hpath z.1 z.2)
  -- the right-hand side
  have h3 : ∀ ω, ρ.annealed (fun (o : Orientation N) (χ : Clocks N) ↦ 𝓔 o (a ω o) (walk p o (a ω o) χ)) =
      ∑ o ∈ (univ : Finset (Orientation N)), ρ.wt o * (clocksLaw N).real {χ | 𝓔 o (a ω o) (walk p o (a ω o) χ)} :=
    fun ω ↦ ρ.annealed_eq_sum _ _ fun o ↦ mem_univ o
  simp only [h3]
  rw [integral_finsetSum _ fun o _ ↦ (integrable_comp_finite (ha o)
    fun D ↦ (clocksLaw N).real {χ | 𝓔 o D (walk p o D χ)}).const_mul _, h1, h2, sum_product]
  refine sum_congr rfl fun o _ ↦ ?_
  rw [integral_const_mul, integral_comp_finite (ha o) fun D ↦ (clocksLaw N).real {χ | 𝓔 o D (walk p o D χ)}, mul_sum]
  refine sum_congr rfl fun D _ ↦ ?_
  rw [h.measureReal_inter hN hp hX (hmeas o D) (h𝓔 o D), hset, hind, hlaw, mul_assoc]

/-- The event that the first `k` clusters are discovered and that a condition holds at their discovery times is a
measurable subset of the space of paths. -/
theorem measurableSet_discovers {m : ℕ} {D : Finset (Profile N)} (Q : (ℕ → Profile N) → ℕ → Prop) (k : ℕ) (e : ℕ := 0)
    (hQ : ∀ x x' t, (∀ s ≤ t + e, x s = x' s) → ∀ r ≤ t, Q x r → Q x' r) :
    MeasurableSet {x : ℕ → Profile N | Discovers m D x (Q x) k} := by
  have h1 : {x : ℕ → Profile N | Discovers m D x (Q x) k} = ⋃ t, {x | ∃ W, Disc m D x (Q x) k t W} := by
    ext x
    simp only [Discovers, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [h1]
  refine MeasurableSet.iUnion fun t ↦ measurableSet_path (t + e) fun x x' hx ⟨W, h⟩ ↦ ⟨W, ?_⟩
  exact h.congr (fun r hr ↦ hx r (by omega)) (hQ x x' t hx)

end RandomGames
