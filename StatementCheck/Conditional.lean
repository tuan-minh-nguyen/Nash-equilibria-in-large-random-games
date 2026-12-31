module

public import StatementCheck.Transition

/-! # Two formulations of Assumption 1.2

In Assumption 1.2 the transition probabilities are conditional probabilities given `X_t = x`. They are defined only if this
event has a positive probability. We show that there are transition probabilities `p H x y` for all vertices `x` that
satisfy the conditions of the assumption.

* `SatisfiesConditionalAssumption.le_inv`: the lower bound `κ₁ N ^ (-κ₂)` in the assumption is at most `1 / N`, since all
  edges at `𝟎` can be oriented away from `𝟎`.
* `SatisfiesConditionalAssumption.satisfiesAssumption`: the conditions on the conditional probabilities are sufficient.
* `SatisfiesAssumption.conditional`: they are also necessary. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace StatementCheck

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {κ₁ κ₂ : ℝ}

/-- The edges that are incident to `x` have the same orientations in `H` and in `H'`. -/
def SameAt (H H' : Set (Vertex N × Vertex N)) (x : Vertex N) : Prop :=
  ∀ y, Adj x y → ((x, y) ∈ H ↔ (x, y) ∈ H') ∧ ((y, x) ∈ H ↔ (y, x) ∈ H')

theorem SameAt.symm {H H' : Set (Vertex N × Vertex N)} {x : Vertex N} (h : SameAt H H' x) : SameAt H' H x :=
  fun y hy ↦ ⟨(h y hy).1.symm, (h y hy).2.symm⟩

theorem SameAt.trans {H H' H'' : Set (Vertex N × Vertex N)} {x : Vertex N} (h : SameAt H H' x) (h' : SameAt H' H'' x) :
    SameAt H H'' x := fun y hy ↦ ⟨(h y hy).1.trans (h' y hy).1, (h y hy).2.trans (h' y hy).2⟩

section Sufficient

variable {g : Fin N → Vertex N → Ω → ℝ} {X : ℕ → Ω → Vertex N}

/-- The outcome `z.1` has the same orientations at `x` as `H`, and the process visits `x` at the time `z.2` with a positive
probability under `P_{z.1}`. -/
def IsWitness (P : Measure Ω) (G : Ω → Set (Vertex N × Vertex N)) (X : ℕ → Ω → Vertex N) (H : Set (Vertex N × Vertex N))
    (x : Vertex N) (z : Set (Vertex N × Vertex N) × ℕ) : Prop :=
  P {ω | G ω = z.1} ≠ 0 ∧ SameAt H z.1 x ∧ quenched P G z.1 {ω | X z.2 ω = x} ≠ 0

/-- The transition probabilities for all vertices. If the vertex `x` is never visited, for all outcomes with the same
orientations at `x`, then they are those of the simple random walk, stopped at the PNEs. -/
noncomputable def fullTransition (P : Measure Ω) (G : Ω → Set (Vertex N × Vertex N)) (X : ℕ → Ω → Vertex N)
    (H : Set (Vertex N × Vertex N)) (x y : Vertex N) : ℝ :=
  if h : ∃ z, IsWitness P G X H x z then
    (ProbabilityTheory.cond (quenched P G h.choose.1) {ω | X h.choose.2 ω = x}).real {ω | X (h.choose.2 + 1) ω = y}
  else simpleWalk H x y

omit [IsProbabilityMeasure P] in
theorem fullTransition_of_witness {G : Ω → Set (Vertex N × Vertex N)} {H : Set (Vertex N × Vertex N)} {x : Vertex N}
    (h : ∃ z, IsWitness P G X H x z) : ∃ z, IsWitness P G X H x z ∧ ∀ y, fullTransition P G X H x y =
      (ProbabilityTheory.cond (quenched P G z.1) {ω | X z.2 ω = x}).real {ω | X (z.2 + 1) ω = y} :=
  ⟨h.choose, h.choose_spec, fun y ↦ by rw [fullTransition, dif_pos h]⟩

omit [IsProbabilityMeasure P] in
theorem fullTransition_of_not {G : Ω → Set (Vertex N × Vertex N)} {H : Set (Vertex N × Vertex N)} {x : Vertex N}
    (h : ¬∃ z, IsWitness P G X H x z) (y : Vertex N) : fullTransition P G X H x y = simpleWalk H x y := by
  rw [fullTransition, dif_neg h]

omit [IsProbabilityMeasure P] in
/-- The PNEs are determined by the orientations of the incident edges. -/
theorem SameAt.mem_pneSet_iff {H H' : Set (Vertex N × Vertex N)} {x : Vertex N}
    (hH : P {ω | orientedCube g ω = H} ≠ 0) (hH' : P {ω | orientedCube g ω = H'} ≠ 0) (h : SameAt H H' x) :
    x ∈ pneSet H ↔ x ∈ pneSet H' := by
  obtain ⟨ω, rfl⟩ := nonempty_of_measure_ne_zero hH
  obtain ⟨ω', rfl⟩ := nonempty_of_measure_ne_zero hH'
  exact pneSet_congr h

/-- The conditional probability that the process moves to `y` if `y` is not a neighbour of `x`. -/
theorem SatisfiesConditionalAssumption.cond_of_not_adj {G : Ω → Set (Vertex N × Vertex N)}
    (h : SatisfiesConditionalAssumption P κ₁ κ₂ G X) (hX : ∀ t, Measurable (X t)) {H : Set (Vertex N × Vertex N)}
    (hH : P {ω | G ω = H} ≠ 0) {t : ℕ} {x : Vertex N} (hx : quenched P G H {ω | X t ω = x} ≠ 0) {y : Vertex N}
    (hy : ¬Adj x y) : ProbabilityTheory.cond (quenched P G H) {ω | X t ω = x} {ω | X (t + 1) ω = y} =
      if x ∈ pneSet H ∧ y = x then 1 else 0 := by
  have := cond_isProbabilityMeasure (μ := P) hH
  have : IsProbabilityMeasure (quenched P G H) := this
  have := cond_isProbabilityMeasure (μ := quenched P G H) hx
  have hm : ∀ s v, MeasurableSet {ω | X s ω = v} := fun s v ↦ hX s (measurableSet_singleton v)
  by_cases hxH : x ∈ pneSet H
  · have h1 := h.of_mem_pneSet H hH t x hxH hx
    by_cases hyx : y = x
    · subst hyx
      rw [h1, if_pos ⟨hxH, rfl⟩]
    · rw [if_neg fun h ↦ hyx h.2]
      refine measure_mono_null (t := {ω | X (t + 1) ω = x}ᶜ) (fun ω hω hω' ↦ hyx ?_)
        ((prob_compl_eq_zero_iff (hm _ _)).2 h1)
      exact (show X (t + 1) ω = y from hω).symm.trans hω'
  · rw [if_neg fun h ↦ hxH h.1]
    have h1 := h.adj H hH t x hxH hx
    have h2 : MeasurableSet {ω | Adj (X (t + 1) ω) (X t ω)} := by
      have h3 : {ω | Adj (X (t + 1) ω) (X t ω)} = ⋃ u, ⋃ v, ⋃ (_ : Adj u v), {ω | X (t + 1) ω = u} ∩ {ω | X t ω = v} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
        exact ⟨fun h ↦ ⟨_, _, h, rfl, rfl⟩, fun ⟨u, v, h, h3, h4⟩ ↦ by rwa [h3, h4]⟩
      rw [h3]
      exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦ (hm _ _).inter (hm _ _)
    have h4 := (prob_compl_eq_zero_iff h2).2 h1
    rw [cond_apply (hm t x)] at h4 ⊢
    have h5 : {ω | X t ω = x} ∩ {ω | X (t + 1) ω = y} ⊆ {ω | X t ω = x} ∩ {ω | Adj (X (t + 1) ω) (X t ω)}ᶜ := by
      rintro ω ⟨h5, h6⟩
      refine ⟨h5, fun hadj ↦ hy ?_⟩
      rw [Set.mem_ofPred_eq] at h5 h6 hadj
      rw [h5, h6] at hadj
      exact adj_symm hadj
    rw [mul_eq_zero] at h4 ⊢
    exact h4.imp_right fun h4 ↦ measure_mono_null h5 h4

/-- The lower bound for the transition probabilities is at most `1 / N`: with a positive probability all `N` edges at `𝟎` are
oriented away from `𝟎`, and the process starts from `𝟎`. -/
theorem SatisfiesConditionalAssumption.le_inv {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : SatisfiesConditionalAssumption P κ₁ κ₂ (orientedCube g) X) (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1)
    (hg : IsRandomGame P ν g) (hN : 1 ≤ N) (hX : ∀ t, Measurable (X t)) : κ₁ * (N : ℝ) ^ (-κ₂) ≤ (N : ℝ)⁻¹ := by
  let g₀ : Fin N → Vertex N → ℝ := fun _ u ↦ if u = zero N then 0 else 1
  have hH : P {ω | orientedCube g ω = orientedEdges g₀} ≠ 0 := by
    rw [orientedEdges_eq, setOf_orientedCube_eq]
    exact hg.measure_ne_zero hα _
  have hinj : Function.Injective (change (zero N)) := RandomGames.Profile.flip_injective _
  have hmem : ∀ i, (zero N, change (zero N) i) ∈ orientedEdges g₀ := fun i ↦ by
    have h1 : change (zero N) i ≠ zero N := RandomGames.Profile.flip_ne _ i
    exact ⟨i, rfl, by simp [g₀, h1]⟩
  have h0 : zero N ∉ pneSet (orientedEdges g₀) := fun h1 ↦ h1 _ (hmem ⟨0, hN⟩)
  have h1 : quenched P (orientedCube g) (orientedEdges g₀) {ω | X 0 ω = zero N} ≠ 0 := by
    rw [h.start _ hH]
    exact one_ne_zero
  have := cond_isProbabilityMeasure (μ := P) hH
  have : IsProbabilityMeasure (quenched P (orientedCube g) (orientedEdges g₀)) := this
  have := cond_isProbabilityMeasure h1
  set ρ := ProbabilityTheory.cond (quenched P (orientedCube g) (orientedEdges g₀)) {ω | X 0 ω = zero N}
  have h2 : ∀ i, κ₁ * (N : ℝ) ^ (-κ₂) ≤ ρ.real (X 1 ⁻¹' {change (zero N) i}) := fun i ↦
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
      (h.le _ hH 0 _ h0 h1 _ (adj_of_mem_orientedEdges (hmem i)) (hmem i))
  have h3 : ∑ y, ρ.real (X 1 ⁻¹' {y}) = 1 := by
    have h4 := sum_measureReal_preimage_singleton (μ := ρ) Finset.univ (f := X 1) fun v _ ↦
      hX _ (measurableSet_singleton v)
    rwa [Finset.coe_univ, Set.preimage_univ, probReal_univ] at h4
  have h5 : (N : ℝ) * (κ₁ * (N : ℝ) ^ (-κ₂)) ≤ 1 := by
    calc (N : ℝ) * (κ₁ * (N : ℝ) ^ (-κ₂)) = ∑ _i : Fin N, κ₁ * (N : ℝ) ^ (-κ₂) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i, ρ.real (X 1 ⁻¹' {change (zero N) i}) := Finset.sum_le_sum fun i _ ↦ h2 i
      _ = ∑ y ∈ Finset.univ.image (change (zero N)), ρ.real (X 1 ⁻¹' {y}) :=
          (Finset.sum_image (f := fun y ↦ ρ.real (X 1 ⁻¹' {y})) fun i _ j _ hij ↦ hinj hij).symm
      _ ≤ ∑ y, ρ.real (X 1 ⁻¹' {y}) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ measureReal_nonneg
      _ = 1 := h3
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [inv_eq_one_div, le_div_iff₀ hN', mul_comm]
  exact h5

/-- The conditions on the conditional probabilities are sufficient for Assumption 1.2. -/
theorem SatisfiesConditionalAssumption.satisfiesAssumption
    (h : SatisfiesConditionalAssumption P κ₁ κ₂ (orientedCube g) X) (hN : 1 ≤ N)
    (hc : κ₁ * (N : ℝ) ^ (-κ₂) ≤ (N : ℝ)⁻¹) (hX : ∀ t, Measurable (X t)) :
    SatisfiesAssumption P κ₁ κ₂ (orientedCube g) X := by
  have hprob : ∀ {H x} {z : Set (Vertex N × Vertex N) × ℕ}, IsWitness P (orientedCube g) X H x z →
      IsProbabilityMeasure (ProbabilityTheory.cond (quenched P (orientedCube g) z.1) {ω | X z.2 ω = x}) := fun hz ↦ by
    have := cond_isProbabilityMeasure (μ := P) hz.1
    have : IsProbabilityMeasure (quenched P (orientedCube g) _) := this
    exact cond_isProbabilityMeasure hz.2.2
  refine ⟨fullTransition P (orientedCube g) X, ⟨fun H hH ↦ ?_, fun H H' hH hH' x hs y hy ↦ ?_⟩, fun H hH ↦ ?_⟩
  · -- the conditions for a fixed outcome
    have hs := isAdmissible_simpleWalk hN H
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hxy hyH ↦ ?_⟩ <;>
      by_cases hw : ∃ z, IsWitness P (orientedCube g) X H x z
    · obtain ⟨z, -, hz⟩ := fullTransition_of_witness hw
      rw [hz]
      exact measureReal_nonneg
    · rw [fullTransition_of_not hw]
      exact hs.nonneg x y
    · obtain ⟨z, hzw, hz⟩ := fullTransition_of_witness hw
      have := hprob hzw
      simp only [hz]
      have h1 := sum_measureReal_preimage_singleton
        (μ := ProbabilityTheory.cond (quenched P (orientedCube g) z.1) {ω | X z.2 ω = x}) Finset.univ
        (f := X (z.2 + 1)) fun v _ ↦ hX _ (measurableSet_singleton v)
      rw [Finset.coe_univ, Set.preimage_univ, probReal_univ] at h1
      exact h1
    · simp only [fullTransition_of_not hw]
      exact hs.sum_eq_one x
    · obtain ⟨z, hzw, hz⟩ := fullTransition_of_witness hw
      rw [hz, measureReal_def, h.of_mem_pneSet z.1 hzw.1 z.2 x ((hzw.2.1.mem_pneSet_iff hH hzw.1).1 hx) hzw.2.2,
        ENNReal.toReal_one]
    · rw [fullTransition_of_not hw]
      exact hs.of_mem_pneSet x hx
    · obtain ⟨z, hzw, hz⟩ := fullTransition_of_witness hw
      by_contra hcon
      refine hy ?_
      rw [hz, measureReal_def, h.cond_of_not_adj hX hzw.1 hzw.2.2 hcon,
        if_neg fun h ↦ hx ((hzw.2.1.mem_pneSet_iff hH hzw.1).2 h.1), ENNReal.toReal_zero]
    · rw [fullTransition_of_not hw] at hy
      exact hs.adj x hx y hy
    · obtain ⟨z, hzw, hz⟩ := fullTransition_of_witness hw
      have := hprob hzw
      rw [hz]
      refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ?_
      exact h.le z.1 hzw.1 z.2 x (fun hx' ↦ hx ((hzw.2.1.mem_pneSet_iff hH hzw.1).2 hx')) hzw.2.2 y hxy
        ((hzw.2.1 y hxy).1.1 hyH)
    · rw [fullTransition_of_not hw]
      refine hc.trans (le_trans (le_of_eq ?_) (hs.le x hx y hxy hyH))
      rw [one_mul, Real.rpow_neg_one]
  · -- the dependence on the orientations at `x`
    have h1 : IsWitness P (orientedCube g) X H x = IsWitness P (orientedCube g) X H' x := by
      funext z
      exact propext ⟨fun hz ↦ ⟨hz.1, SameAt.trans (SameAt.symm hs) hz.2.1, hz.2.2⟩,
        fun hz ↦ ⟨hz.1, SameAt.trans hs hz.2.1, hz.2.2⟩⟩
    have h2 : simpleWalk H x y = simpleWalk H' x y := by
      simp only [simpleWalk, SameAt.mem_pneSet_iff hH hH' hs]
    simp only [fullTransition, h1, h2]
  · -- the Markov property
    refine ⟨h.start H hH, fun t x hx ↦ ?_⟩
    have h1 : quenched P (orientedCube g) H {ω | X t ω = x t} ≠ 0 := fun h2 ↦
      hx (measure_mono_null (fun ω hω ↦ hω t le_rfl) h2)
    obtain ⟨z, hzw, hz⟩ := fullTransition_of_witness (P := P) (G := orientedCube g) (X := X) (H := H) (x := x t)
      ⟨(H, t), hH, fun y _ ↦ ⟨Iff.rfl, Iff.rfl⟩, h1⟩
    have := hprob hzw
    rw [h.markov H hH t x hx, hz, ofReal_measureReal]
    by_cases hy : Adj (x t) (x (t + 1))
    · exact h.congr H z.1 hH hzw.1 t z.2 (x t) h1 hzw.2.2 hzw.2.1 _ hy
    · rw [h.cond_of_not_adj hX hH h1 hy, h.cond_of_not_adj hX hzw.1 hzw.2.2 hy]
      simp only [hzw.2.1.mem_pneSet_iff hH hzw.1]

end Sufficient

section Necessary

variable {X : ℕ → Ω → Vertex N}

/-- If the probabilities of the paths in an event are multiplied by `c` when they are restricted to `B`, then this holds for
the event. -/
theorem restrict_eq_mul {Q : Measure Ω} (hX : ∀ t v, MeasurableSet {ω | X t ω = v}) (t : ℕ) {𝒜 : (ℕ → Vertex N) → Prop}
    (h𝒜 : ∀ x x', (∀ s ≤ t, x s = x' s) → 𝒜 x → 𝒜 x') (B : Set Ω) (c : ℝ≥0∞)
    (h : ∀ z : Fin (t + 1) → Vertex N, 𝒜 (RandomGames.stopPath z) →
      Q.restrict B {ω | ∀ s ≤ t, X s ω = RandomGames.stopPath z s} =
        Q {ω | ∀ s ≤ t, X s ω = RandomGames.stopPath z s} * c) :
    Q.restrict B {ω | 𝒜 fun s ↦ X s ω} = Q {ω | 𝒜 fun s ↦ X s ω} * c := by
  rw [RandomGames.measure_eq_sum_cylinder hX t h𝒜, RandomGames.measure_eq_sum_cylinder hX t h𝒜, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z hz ↦ h z (Finset.mem_filter.1 hz).2

/-- The transition probabilities of a Markov chain are the conditional probabilities given the position at the time `t`. -/
theorem IsMarkovChain.cond_eq {Q : Measure Ω} [IsProbabilityMeasure Q] {x₀ : Vertex N} {p : Vertex N → Vertex N → ℝ}
    (h : IsMarkovChain Q X x₀ p) (hX : ∀ t, Measurable (X t)) {t : ℕ} {x : Vertex N} (hx : Q {ω | X t ω = x} ≠ 0)
    (y : Vertex N) : ProbabilityTheory.cond Q {ω | X t ω = x} {ω | X (t + 1) ω = y} = ENNReal.ofReal (p x y) := by
  have hm : ∀ s v, MeasurableSet {ω | X s ω = v} := fun s v ↦ hX s (measurableSet_singleton v)
  have hcongr : ∀ x' x'' : ℕ → Vertex N, (∀ s ≤ t, x' s = x'' s) → x' t = x → x'' t = x := fun x' x'' h1 h2 ↦
    (h1 t le_rfl) ▸ h2
  -- the probability of a path that ends at `x`, followed by a step to `y`
  have h1 : ∀ z : Fin (t + 1) → Vertex N, RandomGames.stopPath z t = x →
      Q.restrict {ω | X (t + 1) ω = y} {ω | ∀ s ≤ t, X s ω = RandomGames.stopPath z s} =
        Q {ω | ∀ s ≤ t, X s ω = RandomGames.stopPath z s} * ENNReal.ofReal (p x y) := by
    intro z hz
    have h2 : MeasurableSet {ω | ∀ s ≤ t, X s ω = RandomGames.stopPath z s} := by
      have h3 : {ω | ∀ s ≤ t, X s ω = RandomGames.stopPath z s} =
          ⋂ s, ⋂ (_ : s ≤ t), {ω | X s ω = RandomGames.stopPath z s} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [h3]
      exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦ hm s _
    rw [Measure.restrict_apply h2]
    by_cases h4 : Q {ω | ∀ s ≤ t, X s ω = RandomGames.stopPath z s} = 0
    · rw [h4, zero_mul]
      exact measure_mono_null Set.inter_subset_left h4
    · have h5 : {ω | ∀ s ≤ t, X s ω = Function.update (RandomGames.stopPath z) (t + 1) y s} =
          {ω | ∀ s ≤ t, X s ω = RandomGames.stopPath z s} := by
        ext ω
        exact forall₂_congr fun s hs ↦ by rw [Function.update_of_ne (by omega)]
      have h6 := h.step t (Function.update (RandomGames.stopPath z) (t + 1) y)
      rw [h5, Function.update_self, Function.update_of_ne (by omega), hz] at h6
      rw [← cond_mul_eq_inter h2, h6 h4, mul_comm]
  have h4 : Q.restrict {ω | X (t + 1) ω = y} {ω | X t ω = x} = Q {ω | X t ω = x} * ENNReal.ofReal (p x y) :=
    restrict_eq_mul hm t (𝒜 := fun x' ↦ x' t = x) hcongr _ _ h1
  rw [Measure.restrict_apply (hm t x)] at h4
  rw [cond_apply (hm t x), h4, ← mul_assoc, ENNReal.inv_mul_cancel hx (measure_ne_top _ _), one_mul]

/-- Assumption 1.2 implies the conditions on the conditional probabilities. -/
theorem SatisfiesAssumption.conditional {G : Ω → Set (Vertex N × Vertex N)} (h : SatisfiesAssumption P κ₁ κ₂ G X)
    (hX : ∀ t, Measurable (X t)) : SatisfiesConditionalAssumption P κ₁ κ₂ G X := by
  obtain ⟨p, h1, h2⟩ := h
  have hm : ∀ s v, MeasurableSet {ω | X s ω = v} := fun s v ↦ hX s (measurableSet_singleton v)
  have hQ : ∀ H, P {ω | G ω = H} ≠ 0 → IsProbabilityMeasure (quenched P G H) := fun H hH ↦
    cond_isProbabilityMeasure (μ := P) hH
  have hc : ∀ H, P {ω | G ω = H} ≠ 0 → ∀ t x, quenched P G H {ω | X t ω = x} ≠ 0 → ∀ y,
      ProbabilityTheory.cond (quenched P G H) {ω | X t ω = x} {ω | X (t + 1) ω = y} = ENNReal.ofReal (p H x y) :=
    fun H hH t x hx y ↦ by
      have := hQ H hH
      exact (h2 H hH).cond_eq hX hx y
  refine ⟨fun H hH ↦ (h2 H hH).start, fun H hH t x hx y ↦ ?_, fun H hH t t' x hx hx' y ↦ ?_, fun H hH t x hxH hx ↦ ?_,
    fun H hH t x hxH hx ↦ ?_, fun H hH t x hxH hx y hy hyH ↦ ?_, fun H H' hH hH' t t' x hx hx' hs y hy ↦ ?_⟩
  · have h3 : quenched P G H {ω | X t ω = x t} ≠ 0 := fun h4 ↦
      hx (measure_mono_null (fun ω hω ↦ hω t le_rfl) h4)
    have h5 : {ω | ∀ s ≤ t, X s ω = Function.update x (t + 1) y s} = {ω | ∀ s ≤ t, X s ω = x s} := by
      ext ω
      exact forall₂_congr fun s hs ↦ by rw [Function.update_of_ne (by omega)]
    have h6 := (h2 H hH).step t (Function.update x (t + 1) y)
    rw [h5, Function.update_self, Function.update_of_ne (by omega)] at h6
    rw [h6 hx, hc H hH t (x t) h3]
  · rw [hc H hH t x hx, hc H hH t' x hx']
  · rw [hc H hH t x hx, (h1.admissible H hH).of_mem_pneSet x hxH, ENNReal.ofReal_one]
  · have := hQ H hH
    have := cond_isProbabilityMeasure (μ := quenched P G H) hx
    have h3 : (ProbabilityTheory.cond (quenched P G H) {ω | X t ω = x}) {ω | Adj (X (t + 1) ω) (X t ω)}ᶜ = 0 := by
      refine measure_mono_null (t := {ω | X t ω = x}ᶜ ∪ ⋃ y, ⋃ (_ : ¬Adj x y), {ω | X (t + 1) ω = y}) (fun ω hω ↦ ?_)
        (measure_union_null ?_ (measure_iUnion_null fun y ↦ measure_iUnion_null fun hy ↦ ?_))
      · by_cases h4 : X t ω = x
        · refine .inr (Set.mem_iUnion₂.2 ⟨X (t + 1) ω, fun h5 ↦ hω ?_, rfl⟩)
          rw [Set.mem_ofPred_eq, h4]
          exact adj_symm h5
        · exact .inl h4
      · rw [cond_apply (hm t x), Set.inter_compl_self, measure_empty, mul_zero]
      · rw [hc H hH t x hx]
        by_contra h4
        exact hy ((h1.admissible H hH).adj x hxH y fun h5 ↦ h4 (by rw [h5, ENNReal.ofReal_zero]))
    refine le_antisymm prob_le_one ?_
    have h4 := measure_union_le (μ := ProbabilityTheory.cond (quenched P G H) {ω | X t ω = x})
      {ω | Adj (X (t + 1) ω) (X t ω)} {ω | Adj (X (t + 1) ω) (X t ω)}ᶜ
    rwa [Set.union_compl_self, measure_univ, h3, add_zero] at h4
  · rw [hc H hH t x hx]
    exact ENNReal.ofReal_le_ofReal ((h1.admissible H hH).le x hxH y hy hyH)
  · rw [hc H hH t x hx, hc H' hH' t' x hx', h1.congr H H' hH hH' x hs y hy]

end Necessary

end StatementCheck
