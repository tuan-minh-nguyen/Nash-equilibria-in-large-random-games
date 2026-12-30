module

public import RandomGames.Cube.Basic

/-! # Exponential clocks

The strong construction of the process in Section 3.1 uses independent exponential clocks. If `q` is the vector
of the transition probabilities, then the next state is the vertex `v` for which `χ v / q v` is minimal, where
`a / 0 = ∞`.

* `clockLaw N`: the law of independent exponential random variables with parameter one, one for each vertex.
* `clockChoice q χ`: the vertex `v` with the smallest value of `χ v / q v`; ties have probability zero and are
  resolved by the lexicographic order.
* `clockLaw_clockChoice`: the probability that `v` is chosen is `q v`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace RandomGames

variable {N : ℕ}

theorem expMeasure_Ioi {x : ℝ} (hx : 0 ≤ x) : expMeasure 1 (Set.Ioi x) = ENNReal.ofReal (Real.exp (-x)) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have h1 : (expMeasure 1).real (Set.Iic x) = 1 - Real.exp (-x) := by
    rw [← cdf_eq_real, cdf_expMeasure_eq one_pos, if_pos hx, one_mul]
  have h2 : (expMeasure 1).real (Set.Ioi x) = Real.exp (-x) := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, h1, probReal_univ]
    ring
  rw [← h2, ofReal_measureReal]

/-- The Laplace transform of an exponential random variable. -/
theorem lintegral_exp_expMeasure {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-(c * s))) ∂expMeasure 1 = ENNReal.ofReal (1 + c)⁻¹ := by
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have h1 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [h1, lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  have h2 : ∀ s, (exponentialPDF 1 * fun s ↦ ENNReal.ofReal (Real.exp (-(c * s)))) s =
      ENNReal.ofReal (1 + c)⁻¹ * exponentialPDF (1 + c) s := by
    intro s
    simp only [Pi.mul_apply, exponentialPDF_eq]
    split_ifs with hs
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [one_mul, one_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, ← Real.exp_add]
      congr 1
      ring
    · simp
  have hm' : Measurable (exponentialPDF (1 + c)) := (measurable_exponentialPDFReal _).ennreal_ofReal
  rw [lintegral_congr h2, lintegral_const_mul _ hm', lintegral_exponentialPDF_eq_one (by positivity), mul_one]

/-- The law of the clocks at one vertex and one time. -/
noncomputable def clockLaw (N : ℕ) : Measure (Profile N → ℝ) := Measure.pi fun _ ↦ expMeasure 1

instance : IsProbabilityMeasure (clockLaw N) := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [clockLaw]
  infer_instance

/-- The probability that `χ w / q w` is strictly smaller than all other values `χ v / q v`. -/
theorem clockLaw_strict {q : Profile N → ℝ} (h0 : ∀ v, 0 ≤ q v) (h1 : ∑ v, q v = 1) {w : Profile N}
    (hw : 0 < q w) :
    clockLaw N {χ | ∀ v, v ≠ w → χ w * (q v / q w) < χ v} = ENNReal.ofReal (q w) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hmeas : MeasurableSet {z : ({v // v = w} → ℝ) × ({v // ¬v = w} → ℝ) |
      ∀ v : {v // ¬v = w}, z.1 ⟨w, rfl⟩ * (q v / q w) < z.2 v} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun v ↦ measurableSet_lt ?_ ?_ <;> fun_prop
  have h2 := (measurePreserving_piEquivPiSubtypeProd (fun _ : Profile N ↦ expMeasure 1) (· = w)).measure_preimage
    hmeas.nullMeasurableSet
  have h3 : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Profile N ↦ ℝ) (· = w)) ⁻¹'
      {z | ∀ v : {v // ¬v = w}, z.1 ⟨w, rfl⟩ * (q v / q w) < z.2 v} =
      {χ | ∀ v, v ≠ w → χ w * (q v / q w) < χ v} := by
    ext χ
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  rw [h3] at h2
  rw [clockLaw, h2, Measure.prod_apply hmeas]
  -- the probability given the clock of `w`
  have hc : ∑ v : {v // ¬v = w}, q v / q w = (1 - q w) / q w := by
    rw [← sum_div]
    congr 1
    have h4 := Fintype.sum_eq_add_sum_subtype_ne q w
    rw [h1] at h4
    rw [eq_sub_iff_add_eq, add_comm]
    exact h4.symm
  have h4 : ∀ᵐ a ∂Measure.pi fun _ : {v // v = w} ↦ expMeasure 1,
      (Measure.pi fun _ : {v // ¬v = w} ↦ expMeasure 1) (Prod.mk a ⁻¹'
        {z : ({v // v = w} → ℝ) × ({v // ¬v = w} → ℝ) |
          ∀ v : {v // ¬v = w}, z.1 ⟨w, rfl⟩ * (q v / q w) < z.2 v}) =
      ENNReal.ofReal (Real.exp (-((1 - q w) / q w * a ⟨w, rfl⟩))) := by
    have hpos : ∀ᵐ s ∂expMeasure 1, 0 < s := by
      rw [ae_iff]
      have : {s : ℝ | ¬0 < s} = (Set.Ioi 0)ᶜ := by ext; simp
      rw [this, prob_compl_eq_zero_iff measurableSet_Ioi, expMeasure_Ioi le_rfl]
      simp
    have hpos' := (measurePreserving_funUnique (expMeasure 1) {v // v = w}).quasiMeasurePreserving.ae hpos
    filter_upwards [hpos'] with a ha
    have ha' : 0 < a ⟨w, rfl⟩ := ha
    have h5 : Prod.mk a ⁻¹' {z : ({v // v = w} → ℝ) × ({v // ¬v = w} → ℝ) |
        ∀ v : {v // ¬v = w}, z.1 ⟨w, rfl⟩ * (q v / q w) < z.2 v} =
        Set.pi Set.univ fun v : {v // ¬v = w} ↦ Set.Ioi (a ⟨w, rfl⟩ * (q v / q w)) := by
      ext b
      simp
    rw [h5, Measure.pi_pi]
    have h6 : ∀ v : {v // ¬v = w}, expMeasure 1 (Set.Ioi (a ⟨w, rfl⟩ * (q v / q w))) =
        ENNReal.ofReal (Real.exp (-(a ⟨w, rfl⟩ * (q v / q w)))) := fun v ↦
      expMeasure_Ioi (mul_nonneg ha'.le (div_nonneg (h0 _) hw.le))
    simp only [h6]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum, sum_neg_distrib,
      ← mul_sum, hc, mul_comm]
  refine Eq.trans ?_ ((lintegral_congr_ae h4).trans ?_)
  · congr!
  have h7 := (measurePreserving_funUnique (expMeasure 1) {v // v = w}).lintegral_comp
    (f := fun s ↦ ENNReal.ofReal (Real.exp (-((1 - q w) / q w * s)))) (by fun_prop)
  have hqw : q w ≤ 1 := h1 ▸ single_le_sum (fun v _ ↦ h0 v) (mem_univ w)
  refine Eq.trans ?_ (h7.trans ?_)
  · congr!
  rw [lintegral_exp_expMeasure (div_nonneg (by linarith) hw.le)]
  congr 1
  field_simp
  ring

/-- The vertices with positive probability. -/
noncomputable def posSet (q : Profile N → ℝ) : Finset (Profile N) := univ.filter fun v ↦ 0 < q v

/-- The value that is minimised by the chosen vertex. -/
noncomputable def clockKey (q χ : Profile N → ℝ) (v : Profile N) : ℝ ×ₗ Lex (Fin N → Bool) :=
  toLex (χ v / q v, toLex v)

/-- The vertex `v` with `q v > 0` for which `χ v / q v` is minimal. If there are several, then it is the first
one in the lexicographic order. -/
noncomputable def clockChoice (q χ : Profile N → ℝ) : Profile N :=
  if h : (posSet q).Nonempty then (exists_min_image (posSet q) (clockKey q χ) h).choose else Profile.zero

theorem clockKey_injective (q χ : Profile N → ℝ) : Function.Injective (clockKey q χ) := fun x y h ↦ by
  have h' : χ x / q x = χ y / q y ∧ x = y := by simpa [clockKey] using h
  exact h'.2

theorem posSet_nonempty {q : Profile N → ℝ} (h1 : ∑ v, q v = 1) : (posSet q).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, posSet, filter_eq_empty_iff] at h
  have : ∑ v, q v ≤ 0 := sum_nonpos fun v _ ↦ not_lt.1 (h (mem_univ v))
  linarith

theorem clockChoice_eq_iff {q : Profile N → ℝ} (h1 : ∑ v, q v = 1) {χ : Profile N → ℝ} {w : Profile N} :
    clockChoice q χ = w ↔ w ∈ posSet q ∧ ∀ v ∈ posSet q, clockKey q χ w ≤ clockKey q χ v := by
  have h := posSet_nonempty h1
  have h2 := (exists_min_image (posSet q) (clockKey q χ) h).choose_spec
  rw [clockChoice, dif_pos h]
  constructor
  · rintro rfl
    exact h2
  · rintro ⟨h3, h4⟩
    exact clockKey_injective q χ ((h2.2 w h3).antisymm (h4 _ h2.1))

/-- The chosen vertex has positive probability. -/
theorem clockChoice_pos {q : Profile N → ℝ} (h1 : ∑ v, q v = 1) (χ : Profile N → ℝ) :
    0 < q (clockChoice q χ) := (mem_filter.1 ((clockChoice_eq_iff h1).1 rfl).1).2

theorem measurableSet_clockChoice {q : Profile N → ℝ} (h1 : ∑ v, q v = 1) (w : Profile N) :
    MeasurableSet {χ : Profile N → ℝ | clockChoice q χ = w} := by
  simp only [clockChoice_eq_iff h1]
  by_cases hw : w ∈ posSet q
  · simp only [hw, true_and, clockKey, Prod.Lex.toLex_le_toLex, Set.ofPred_forall]
    refine MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.union ?_ ?_
    · exact measurableSet_lt ((measurable_pi_apply w).div_const _) ((measurable_pi_apply v).div_const _)
    · exact (measurableSet_eq_fun ((measurable_pi_apply w).div_const _)
        ((measurable_pi_apply v).div_const _)).inter (MeasurableSet.const _)
  · simp [hw]

/-- The probability that `w` is chosen is `q w`. -/
theorem clockLaw_clockChoice {q : Profile N → ℝ} (h0 : ∀ v, 0 ≤ q v) (h1 : ∑ v, q v = 1) (w : Profile N) :
    (clockLaw N).real {χ | clockChoice q χ = w} = q w := by
  -- the lower bound
  have hle : ∀ v, q v ≤ (clockLaw N).real {χ | clockChoice q χ = v} := by
    intro v
    by_cases hv : 0 < q v
    · have h2 := clockLaw_strict h0 h1 hv
      have h3 : {χ : Profile N → ℝ | ∀ u, u ≠ v → χ v * (q u / q v) < χ u} ⊆ {χ | clockChoice q χ = v} := by
        intro χ hχ
        refine (clockChoice_eq_iff h1).2 ⟨mem_filter.2 ⟨mem_univ v, hv⟩, fun u hu ↦ ?_⟩
        by_cases huv : u = v
        · rw [huv]
        · have hu' : 0 < q u := (mem_filter.1 hu).2
          have h4 := hχ u huv
          refine (Prod.Lex.toLex_lt_toLex.2 (.inl ?_)).le
          rw [div_lt_div_iff₀ hv hu']
          rw [mul_div_assoc', div_lt_iff₀ hv] at h4
          exact h4
      have h5 := measureReal_mono (μ := clockLaw N) h3
      rwa [measureReal_def, h2, ENNReal.toReal_ofReal hv.le] at h5
    · have : q v = 0 := le_antisymm (not_lt.1 hv) (h0 v)
      rw [this]
      exact measureReal_nonneg
  -- both sides have the sum one
  have hsum : ∑ v, (clockLaw N).real {χ | clockChoice q χ = v} = 1 := by
    rw [← measureReal_biUnion_finset (s := univ)]
    · have : (⋃ v ∈ (univ : Finset (Profile N)), {χ : Profile N → ℝ | clockChoice q χ = v}) = Set.univ := by
        ext χ
        simp
      rw [this, probReal_univ]
    · intro u _ v _ huv
      exact Set.disjoint_left.2 fun χ h2 h3 ↦ huv (h2.symm.trans h3)
    · exact fun v _ ↦ measurableSet_clockChoice h1 v
  have h2 := (sum_eq_sum_iff_of_le fun v _ ↦ hle v).1 (h1.trans hsum.symm)
  exact (h2 w (mem_univ w)).symm

end RandomGames
