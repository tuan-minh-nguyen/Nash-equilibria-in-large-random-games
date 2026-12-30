module

public import RandomGames.Analysis.ExpSmall
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The number `q_N` of the clusters

The number `q_N = ⌊exp ((log N) ^ 2)⌋` of the clusters in the proof of Theorem 1.3 grows slower than every exponential
function and faster than every polynomial.

* `clusterNumber N`: the number `q_N`.
* `subExp_clusterNumber`: it grows slower than every exponential function.
* `expSmall_one_sub_pow_clusterNumber`: if `κ_N` is at least `K₁ N ^ (-K₂)`, then `(1 - κ_N) ^ q_N` is exponentially
  small.
-/

@[expose] public section

open Filter Real

namespace RandomGames

/-- The number `q_N = ⌊exp ((log N) ^ 2)⌋`. -/
noncomputable def clusterNumber (N : ℕ) : ℕ := ⌊exp (log N ^ 2)⌋₊

theorem subExp_clusterNumber : SubExp fun N ↦ (clusterNumber N : ℝ) := fun r hr ↦ by
  have h1 := (isLittleO_pow_log_id_atTop (n := 2)).bound (c := log r) (log_pos hr)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1] with N hN
  rw [id, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)] at hN
  calc (clusterNumber N : ℝ) ≤ exp (log N ^ 2) := Nat.floor_le (exp_pos _).le
    _ ≤ exp (N * log r) := exp_le_exp.2 (by linarith)
    _ = r ^ N := by rw [exp_nat_mul, exp_log (by linarith)]

theorem half_exp_le_clusterNumber (N : ℕ) : exp (log N ^ 2) / 2 ≤ clusterNumber N := by
  have h1 : 1 ≤ exp (log N ^ 2) := one_le_exp (by positivity)
  have h2 : (1 : ℝ) ≤ clusterNumber N := by
    exact_mod_cast (Nat.one_le_floor_iff _).2 h1
  have h3 := Nat.lt_floor_add_one (exp (log N ^ 2))
  rw [clusterNumber] at h2 ⊢
  linarith

/-- The number `q_N` grows faster than every polynomial. -/
theorem eventually_le_mul_clusterNumber {K₁ : ℝ} (hK₁ : 0 < K₁) (K₂ : ℝ) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ≤ K₁ * (N : ℝ) ^ (-K₂) * clusterNumber N := by
  have hL : Tendsto (fun N : ℕ ↦ log N) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually_ge_atTop (K₂ + 2), hL.eventually_ge_atTop (-log (K₁ / 2)),
    hL.eventually_ge_atTop 0, eventually_ge_atTop 1] with N h1 h2 h3 hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h4 : log N ≤ log (K₁ / 2) + (-K₂) * log N + log N ^ 2 := by nlinarith
  calc (N : ℝ) = exp (log N) := (exp_log hN0).symm
    _ ≤ exp (log (K₁ / 2) + (-K₂) * log N + log N ^ 2) := exp_le_exp.2 h4
    _ = K₁ * (N : ℝ) ^ (-K₂) * (exp (log N ^ 2) / 2) := by
        rw [exp_add, exp_add, exp_log (by positivity), rpow_def_of_pos hN0, mul_comm (log (N : ℝ)) (-K₂)]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (half_exp_le_clusterNumber N) (by positivity)

theorem expSmall_one_sub_pow_clusterNumber {κ : ℕ → ℝ} (hκ1 : ∀ᶠ N in atTop, κ N ≤ 1) {K₁ : ℝ} (hK₁ : 0 < K₁)
    (K₂ : ℝ) (hκ : ∀ᶠ N : ℕ in atTop, K₁ * (N : ℝ) ^ (-K₂) ≤ κ N) :
    ExpSmall fun N ↦ (1 - κ N) ^ clusterNumber N := by
  refine (expSmall_pow (exp_pos (-1)) (exp_lt_one_iff.2 (by norm_num))).of_le ?_
  filter_upwards [hκ1, hκ, eventually_le_mul_clusterNumber hK₁ K₂] with N h1 h2 h3
  calc (1 - κ N) ^ clusterNumber N ≤ exp (-κ N) ^ clusterNumber N := by
        refine pow_le_pow_left₀ (by linarith) ?_ _
        have := add_one_le_exp (-κ N)
        linarith
    _ = exp (-(κ N * clusterNumber N)) := by
        rw [← exp_nat_mul]
        congr 1
        ring
    _ ≤ exp (-N) := by
        refine exp_le_exp.2 (neg_le_neg (h3.trans ?_))
        exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    _ = exp (-1) ^ N := by
        rw [← exp_nat_mul]
        congr 1
        ring

/-- The conditional probabilities in Lemma 3.6 are at least `K₁ N ^ (-K₂)`. -/
theorem le_hitProb {β κ₁ κ₂ : ℝ} (h0 : 0 < β) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ℓ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (β * min κ₁ 1) ^ ℓ * (N : ℝ) ^ (-((κ₂ + 1) * ℓ)) ≤ (β * min (κ₁ * (N : ℝ) ^ (-κ₂)) (N : ℝ)⁻¹) ^ ℓ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : (N : ℝ) ^ (-((κ₂ + 1) * ℓ)) = ((N : ℝ) ^ (-(κ₂ + 1))) ^ ℓ := by
    rw [← rpow_natCast, ← rpow_mul hN0.le]
    congr 1
    ring
  have h2 : 0 < min κ₁ 1 := lt_min hκ₁ one_pos
  rw [h1, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ ℓ
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) h0.le
  · exact mul_le_mul (min_le_left _ _) (rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity) hκ₁.le
  · calc min κ₁ 1 * (N : ℝ) ^ (-(κ₂ + 1)) ≤ 1 * (N : ℝ) ^ (-1 : ℝ) :=
          mul_le_mul (min_le_right _ _) (rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
            zero_le_one
      _ = (N : ℝ)⁻¹ := by rw [one_mul, rpow_neg_one]

end RandomGames
