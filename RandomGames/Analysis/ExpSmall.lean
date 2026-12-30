module

public import Mathlib

/-! # Exponentially small sequences

Many estimates of the paper have the form "there exists a constant `θ ∈ (0, 1)` such that `f N ≤ θ ^ N`
for large enough `N`".

* `ExpSmall f`: this property of the sequence `f`.
* `SubExp g`: `g N ≤ r ^ N` for each `r > 1` and all large enough `N`; for instance, polynomials and
  `q_N = ⌊exp ((log N) ^ 2)⌋` have this property.
-/

@[expose] public section

open Filter Topology

namespace RandomGames

/-- There is `θ ∈ (0, 1)` with `f N ≤ θ ^ N` for all large enough `N`. -/
def ExpSmall (f : ℕ → ℝ) : Prop := ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop, f N ≤ θ ^ N

/-- `g` grows slower than every exponential function. -/
def SubExp (g : ℕ → ℝ) : Prop := ∀ r : ℝ, 1 < r → ∀ᶠ N in atTop, g N ≤ r ^ N

theorem SubExp.of_le {f g : ℕ → ℝ} (hg : SubExp g) (h : ∀ᶠ N in atTop, f N ≤ g N) : SubExp f :=
  fun r hr ↦ by
    filter_upwards [hg r hr, h] with N h1 h2 using h2.trans h1

theorem SubExp.mul {f g : ℕ → ℝ} (hf : SubExp f) (hg : SubExp g) (hg0 : ∀ N, 0 ≤ g N) :
    SubExp fun N ↦ f N * g N := fun r hr ↦ by
  have hs : 1 < √r := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one hr
  filter_upwards [hf _ hs, hg _ hs] with N h1 h2
  calc f N * g N ≤ √r ^ N * √r ^ N := mul_le_mul h1 h2 (hg0 N) (by positivity)
    _ = r ^ N := by rw [← mul_pow, Real.mul_self_sqrt (by linarith)]

theorem subExp_add_one_pow (k : ℕ) : SubExp fun N ↦ ((N : ℝ) + 1) ^ k := fun r hr ↦ by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k hr
  have h1 := h.bound (c := (2 ^ k : ℝ)⁻¹) (by positivity)
  filter_upwards [h1, eventually_ge_atTop 1] with N hN hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hN
  calc ((N : ℝ) + 1) ^ k ≤ (2 * N) ^ k := by gcongr; linarith
    _ = 2 ^ k * (N : ℝ) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * ((2 ^ k)⁻¹ * r ^ N) := by gcongr
    _ = r ^ N := by field_simp

theorem subExp_const (c : ℝ) : SubExp fun _ ↦ c := fun _ hr ↦
  (tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop c

theorem ExpSmall.of_le {f g : ℕ → ℝ} (hg : ExpSmall g) (h : ∀ᶠ N in atTop, f N ≤ g N) : ExpSmall f := by
  obtain ⟨θ, hθ, h1⟩ := hg
  exact ⟨θ, hθ, by filter_upwards [h, h1] with N h2 h3 using h2.trans h3⟩

theorem expSmall_pow {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : ExpSmall fun N ↦ θ ^ N :=
  ⟨θ, ⟨h0, h1⟩, Eventually.of_forall fun _ ↦ le_rfl⟩

/-- A product of a subexponential and an exponentially small sequence is exponentially small. -/
theorem ExpSmall.subExp_mul {f g : ℕ → ℝ} (hf : ExpSmall f) (hg : SubExp g) (hg0 : ∀ N, 0 ≤ g N) :
    ExpSmall fun N ↦ g N * f N := by
  obtain ⟨θ, ⟨h0, h1⟩, h2⟩ := hf
  have hs0 : 0 < √θ := Real.sqrt_pos.2 h0
  have hs1 : √θ < 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt h0.le h1
  refine ⟨√θ, ⟨hs0, hs1⟩, ?_⟩
  filter_upwards [h2, hg (√θ)⁻¹ ((one_lt_inv₀ hs0).2 hs1)] with N h3 h4
  calc g N * f N ≤ (√θ)⁻¹ ^ N * θ ^ N := (mul_le_mul_of_nonneg_left h3 (hg0 N)).trans
        (mul_le_mul_of_nonneg_right h4 (by positivity))
    _ = √θ ^ N := by
      rw [← mul_pow]
      congr 1
      nth_rewrite 2 [← Real.mul_self_sqrt h0.le]
      field_simp

theorem ExpSmall.const_mul {f : ℕ → ℝ} (hf : ExpSmall f) {c : ℝ} (hc : 0 ≤ c) :
    ExpSmall fun N ↦ c * f N := hf.subExp_mul (subExp_const c) fun _ ↦ hc

theorem ExpSmall.pow_mul {f : ℕ → ℝ} (hf : ExpSmall f) (k : ℕ) :
    ExpSmall fun N ↦ ((N : ℝ) + 1) ^ k * f N :=
  hf.subExp_mul (subExp_add_one_pow k) fun _ ↦ by positivity

theorem ExpSmall.add {f g : ℕ → ℝ} (hf : ExpSmall f) (hg : ExpSmall g) :
    ExpSmall fun N ↦ f N + g N := by
  obtain ⟨θ₁, ⟨h0, h1⟩, h2⟩ := hf
  obtain ⟨θ₂, ⟨h3, h4⟩, h5⟩ := hg
  have hm : ExpSmall fun N ↦ 2 * max θ₁ θ₂ ^ N :=
    (expSmall_pow (lt_max_of_lt_left h0) (max_lt h1 h4)).const_mul zero_le_two
  refine hm.of_le ?_
  filter_upwards [h2, h5] with N h6 h7
  have h8 : θ₁ ^ N ≤ max θ₁ θ₂ ^ N := by gcongr; exact le_max_left _ _
  have h9 : θ₂ ^ N ≤ max θ₁ θ₂ ^ N := by gcongr; exact le_max_right _ _
  linarith

theorem ExpSmall.summable {f : ℕ → ℝ} (hf : ExpSmall f) (h0 : ∀ N, 0 ≤ f N) : Summable f := by
  obtain ⟨θ, ⟨h1, h2⟩, h3⟩ := hf
  refine (summable_geometric_of_lt_one h1.le h2).of_norm_bounded_eventually_nat ?_
  filter_upwards [h3] with N hN
  rwa [Real.norm_of_nonneg (h0 N)]

theorem ExpSmall.tendsto_zero {f : ℕ → ℝ} (hf : ExpSmall f) (h0 : ∀ N, 0 ≤ f N) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨θ, ⟨h1, h2⟩, h3⟩ := hf
  exact squeeze_zero' (Eventually.of_forall h0) h3 (tendsto_pow_atTop_nhds_zero_of_lt_one h1.le h2)

end RandomGames
