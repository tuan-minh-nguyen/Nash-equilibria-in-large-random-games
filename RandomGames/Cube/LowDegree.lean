module

public import RandomGames.Analysis.ExpSmall
public import RandomGames.Cube.Basic
public import RandomGames.Probability.FiniteProduct

/-! # Vertices of low degree

Each edge of the hypercube has a random state. For a vertex `v` and a direction `i` the condition `c v i`
says when the edge between `v` and `v^(i)` counts for `v`: in a percolation if it is open, and in an
oriented hypercube if it is oriented from `v` to `v^(i)`. The degree of `v` is the number of the edges
that count for `v`.

* `pr_forall_deg_le`: the probability that all vertices of a set `Q` have a degree of at most `K`.
* `pr_exists_ball_le`: the probability that a ball of radius `r` contains more than `m` vertices of a
  degree of at most `K`.
* `exists_expSmall_ball`: if `2 q ^ (m + 1) < 1`, where `q` bounds the probability that an edge does not
  count, then this bound is exponentially small for `r = K = ⌊δ N⌋` with a small `δ > 0`.
-/

@[expose] public section

open Finset Filter
open scoped Classical

namespace RandomGames

variable {N : ℕ} {S : Type*} [Fintype S] (ρ : ProbVec S)

/-- The degree of `v`: the number of the directions `i` with `c v i`. -/
noncomputable def deg (c : Profile N → Fin N → S → Prop) (x : Edge N → S) (v : Profile N) : ℕ :=
  #(univ.filter fun i ↦ c v i (x (edge v i)))

theorem card_flip_mem_le (Q : Finset (Profile N)) (v : Profile N) :
    #(univ.filter fun i ↦ v.flip i ∈ Q) ≤ #Q :=
  card_le_card_of_injOn (fun i ↦ v.flip i) (fun i hi ↦ by simpa using hi)
    fun i _ j _ h ↦ v.flip_injective h

/-- The probability that all vertices of `Q` have a degree of at most `K`. -/
theorem pr_forall_deg_le (c : Profile N → Fin N → S → Prop) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : ∀ v i, ρ.mass (fun s ↦ ¬c v i s) ≤ q) (Q : Finset (Profile N)) (K : ℕ) :
    ρ.pr (fun x ↦ ∀ v ∈ Q, deg c x v ≤ K) ≤
      (#(smallSets N K) : ℝ) ^ #Q * q ^ (#Q * (N - K - #Q)) := by
  have h1 : ∀ x : Edge N → S, (∀ v ∈ Q, deg c x v ≤ K) →
      ∃ F ∈ Fintype.piFinset fun _ : Q ↦ smallSets N K, ∀ v : Q, ∀ i ∉ F v, ¬c v i (x (edge v i)) := by
    intro x hx
    refine ⟨fun v ↦ univ.filter fun i ↦ c v i (x (edge v i)), ?_, fun v i hi ↦ by simpa using hi⟩
    rw [Fintype.mem_piFinset]
    exact fun v ↦ mem_smallSets.2 (hx v v.2)
  refine (ρ.pr_mono h1).trans
    ((ρ.pr_exists_le_card_mul (c := q ^ (#Q * (N - K - #Q))) _ _ fun F hF ↦ ?_).trans_eq ?_)
  · rw [Fintype.mem_piFinset] at hF
    let J : Finset (Q × Fin N) := univ.filter fun z ↦ z.2 ∉ F z.1 ∧ (z.1 : Profile N).flip z.2 ∉ Q
    have hJ : Set.InjOn (fun z : Q × Fin N ↦ edge (z.1 : Profile N) z.2) J := by
      rintro ⟨v, i⟩ hv ⟨w, j⟩ hw h
      obtain ⟨rfl, h | h⟩ := edge_eq_iff.1 h
      · simp only [Prod.mk.injEq, and_true]
        exact (Subtype.ext h).symm
      · simp only [J, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
        exact absurd (h ▸ w.2) hv.2
    have hcard : #Q * (N - K - #Q) ≤ #J := by
      have h2 : #J = ∑ v : Q, #(univ.filter fun i ↦ i ∉ F v ∧ (v : Profile N).flip i ∉ Q) := by
        rw [← card_sigma]
        refine card_bij (fun z _ ↦ ⟨z.1, z.2⟩) (fun z hz ↦ ?_) (fun z _ w _ h ↦ ?_) fun z hz ↦ ?_
        · simpa [J] using hz
        · simp only [Sigma.mk.injEq] at h
          exact Prod.ext h.1 (eq_of_heq h.2)
        · exact ⟨(z.1, z.2), by simpa [J] using hz, rfl⟩
      rw [h2]
      have h3 : ∀ v : Q, N - K - #Q ≤ #(univ.filter fun i ↦ i ∉ F v ∧ (v : Profile N).flip i ∉ Q) := by
        intro v
        have h4 : (univ : Finset (Fin N)) ⊆ (univ.filter fun i ↦ i ∉ F v ∧ (v : Profile N).flip i ∉ Q) ∪
            (F v ∪ univ.filter fun i ↦ (v : Profile N).flip i ∈ Q) := by
          intro i _
          by_cases h5 : i ∈ F v <;> by_cases h6 : (v : Profile N).flip i ∈ Q <;> simp [h5, h6]
        have h5 := card_le_card h4
        have h6 := mem_smallSets.1 (hF v)
        have h7 := card_flip_mem_le Q (v : Profile N)
        have h8 := (card_union_le (univ.filter fun i ↦ i ∉ F v ∧ (v : Profile N).flip i ∉ Q)
          (F v ∪ univ.filter fun i ↦ (v : Profile N).flip i ∈ Q))
        have h9 := card_union_le (F v) (univ.filter fun i ↦ (v : Profile N).flip i ∈ Q)
        rw [card_univ, Fintype.card_fin] at h5
        omega
      calc #Q * (N - K - #Q) = ∑ _v : Q, (N - K - #Q) := by simp
        _ ≤ _ := sum_le_sum fun v _ ↦ h3 v
    have h2 := ρ.pr_forall_le J (fun z : Q × Fin N ↦ edge (z.1 : Profile N) z.2) hJ
      (fun z s ↦ ¬c z.1 z.2 s) fun z _ ↦ hc z.1 z.2
    refine (ρ.pr_mono fun x hx ↦ ?_).trans (h2.trans (pow_le_pow_of_le_one hq0 hq1 hcard))
    intro z hz
    exact hx z.1 z.2 (by simpa [J] using (mem_filter.1 hz).2.1)
  · rw [Fintype.card_piFinset]
    simp

/-- The probability that a ball of radius `r` contains more than `m` vertices of a degree of at most
`K`. -/
theorem pr_exists_ball_le (c : Profile N → Fin N → S → Prop) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : ∀ v i, ρ.mass (fun s ↦ ¬c v i s) ≤ q) (r K m : ℕ) :
    ρ.pr (fun x ↦ ∃ v, m < #((ball r v).filter fun u ↦ deg c x u ≤ K)) ≤
      2 ^ N * ((#(smallSets N r) : ℝ) ^ (m + 1) *
        ((#(smallSets N K) : ℝ) ^ (m + 1) * q ^ ((m + 1) * (N - K - (m + 1))))) := by
  have h1 : ∀ x : Edge N → S, (∃ v, m < #((ball r v).filter fun u ↦ deg c x u ≤ K)) →
      ∃ v ∈ (univ : Finset (Profile N)), ∃ Q ∈ powersetCard (m + 1) (ball r v), ∀ u ∈ Q, deg c x u ≤ K := by
    rintro x ⟨v, hv⟩
    obtain ⟨Q, hQ, hQm⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hv)
    refine ⟨v, mem_univ v, Q, mem_powersetCard.2 ⟨hQ.trans (filter_subset _ _), hQm⟩, fun u hu ↦ ?_⟩
    exact (mem_filter.1 (hQ hu)).2
  refine (ρ.pr_mono h1).trans ((ρ.pr_exists_le_card_mul (c := (#(smallSets N r) : ℝ) ^ (m + 1) *
    ((#(smallSets N K) : ℝ) ^ (m + 1) * q ^ ((m + 1) * (N - K - (m + 1))))) _ _ fun v _ ↦ ?_).trans_eq ?_)
  · refine (ρ.pr_exists_le_card_mul (c := (#(smallSets N K) : ℝ) ^ (m + 1) *
      q ^ ((m + 1) * (N - K - (m + 1)))) _ _ fun Q hQ ↦ ?_).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have := pr_forall_deg_le ρ c hq0 hq1 hc Q K
      rwa [(mem_powersetCard.1 hQ).2] at this
    · rw [card_powersetCard, card_ball]
      exact_mod_cast Nat.choose_le_pow _ _
    · positivity
  · rw [card_univ, card_profile]
    push_cast
    ring

/-! ### Asymptotics -/

/-- There are at most `r ^ N` sets with at most `⌊δ N⌋` elements if `r > 1` and `δ > 0` is small. -/
theorem exists_smallSets_le {r : ℝ} (hr : 1 < r) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≤ δ₀, ∀ N : ℕ, (#(smallSets N ⌊δ * N⌋₊) : ℝ) ≤ r ^ N := by
  -- we take `x > 0` with `1 + x ≤ √r` and then `δ` with `x ^ (-δ) ≤ √r`
  have hs : 1 < √r := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one hr
  obtain ⟨x, hx0, hx1, hx⟩ : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 1 + x ≤ √r :=
    ⟨min (1 / 2) (√r - 1), lt_min (by norm_num) (by linarith),
      (min_le_left _ _).trans_lt (by norm_num), by linarith [min_le_right (1 / 2) (√r - 1)]⟩
  have hlx : 0 < -Real.log x := by linarith [Real.log_neg hx0 hx1]
  refine ⟨Real.log √r / -Real.log x, div_pos (Real.log_pos hs) hlx, fun δ hδ N ↦ ?_⟩
  have h1 := card_smallSets_le_rpow N ⌊δ * N⌋₊ hx0 hx1.le
  have h2 : (√r ^ N)⁻¹ ≤ x ^ ⌊δ * N⌋₊ := by
    rw [← Real.exp_log (show 0 < √r by linarith), ← Real.exp_log hx0, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
    rw [le_div_iff₀ hlx] at hδ
    by_cases hN : 0 ≤ δ * N
    · have h3 : (⌊δ * N⌋₊ : ℝ) ≤ δ * N := Nat.floor_le hN
      have h4 : (⌊δ * N⌋₊ : ℝ) * -Real.log x ≤ δ * N * -Real.log x := by gcongr
      have h5 : N * (δ * -Real.log x) ≤ N * Real.log √r := by gcongr
      nlinarith
    · rw [Nat.floor_of_nonpos (by linarith)]
      have := Real.log_pos hs
      simp only [CharP.cast_eq_zero, zero_mul]
      have : 0 ≤ (N : ℝ) * Real.log √r := by positivity
      linarith
  have h3 : 0 < √r ^ N := by positivity
  calc (#(smallSets N ⌊δ * N⌋₊) : ℝ) = #(smallSets N ⌊δ * N⌋₊) * (√r ^ N)⁻¹ * √r ^ N := by
        field_simp
    _ ≤ #(smallSets N ⌊δ * N⌋₊) * x ^ ⌊δ * N⌋₊ * √r ^ N := by gcongr
    _ ≤ (1 + x) ^ N * √r ^ N := by gcongr
    _ ≤ √r ^ N * √r ^ N := by gcongr
    _ = r ^ N := by rw [← mul_pow, Real.mul_self_sqrt (by linarith)]

/-- If `a q ^ j < 1`, then the bound in `pr_exists_ball_le` for `a = 2` and `j = m + 1`, and the bound in
`pr_forall_deg_le` for one vertex, `a = 1` and `j = 1`, are exponentially small for the radius `⌊δ N⌋` and
the degree `⌊δ N⌋`. -/
theorem exists_expSmall_ball {a q : ℝ} (ha : 0 < a) (hq0 : 0 < q) (hq1 : q ≤ 1) {j : ℕ}
    (hj : a * q ^ j < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ExpSmall fun N ↦ a ^ N * ((#(smallSets N ⌊δ * N⌋₊) : ℝ) ^ j *
        ((#(smallSets N ⌊δ * N⌋₊) : ℝ) ^ j * q ^ (j * (N - ⌊δ * N⌋₊ - j)))) := by
  -- we choose `r > 1` with `a q ^ j r ^ (2 j + 1) < 1`
  obtain ⟨r, hr1, hr⟩ : ∃ r : ℝ, 1 < r ∧ a * q ^ j * r ^ (2 * j + 1) < 1 := by
    have h1 : Tendsto (fun r : ℝ ↦ a * q ^ j * r ^ (2 * j + 1)) (nhdsWithin 1 (Set.Ioi 1))
        (nhds (a * q ^ j * 1 ^ (2 * j + 1))) :=
      ((continuous_const.mul (continuous_pow _)).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow, mul_one] at h1
    obtain ⟨r, h2, h3⟩ := ((h1.eventually_lt_const hj).and self_mem_nhdsWithin).exists
    exact ⟨r, h3, h2⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_smallSets_le hr1
  have hr0 : 0 < r := by linarith
  have hlr : 0 < Real.log r := Real.log_pos hr1
  have hlq : 0 ≤ -Real.log q := by linarith [Real.log_nonpos hq0.le hq1]
  -- and then `δ` with `q ^ (- j δ) ≤ r`
  refine ⟨min δ₁ (min (1 / 2) (Real.log r / ((j + 1) * (-Real.log q + 1)))), by positivity,
    fun δ hδ0 hδ ↦ ?_⟩
  have hδ1 : δ ≤ δ₁ := hδ.trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / 2 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ * ((j + 1) * (-Real.log q + 1)) ≤ Real.log r := by
    rw [← le_div_iff₀ (by positivity)]
    exact hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2 : ExpSmall fun N ↦ (q ^ (j * j))⁻¹ * (a * q ^ j * r ^ (2 * j + 1)) ^ N :=
    (expSmall_pow (by positivity) hr).const_mul (by positivity)
  refine h2.of_le ?_
  filter_upwards [eventually_ge_atTop (2 * j)] with N hN
  have h3 : (⌊δ * N⌋₊ : ℝ) ≤ δ * N := Nat.floor_le (by positivity)
  have h4 : ⌊δ * N⌋₊ + j ≤ N := by
    have h5 : (⌊δ * N⌋₊ : ℝ) + j ≤ N := by
      have h6 : δ * N ≤ 1 / 2 * N := by gcongr
      have h7 : (2 * j : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    exact_mod_cast h5
  -- the power of `q`
  have h5 : q ^ (j * (N - ⌊δ * N⌋₊ - j)) ≤ (q ^ (j * j))⁻¹ * (q ^ j) ^ N * r ^ N := by
    have h6 : j * N = j * (N - ⌊δ * N⌋₊ - j) + j * j + j * ⌊δ * N⌋₊ := by
      zify [show ⌊δ * N⌋₊ ≤ N by omega, show j ≤ N - ⌊δ * N⌋₊ by omega]
      ring
    have h7 : (r ^ N)⁻¹ ≤ q ^ (j * ⌊δ * N⌋₊) := by
      rw [← Real.exp_log hr0, ← Real.exp_log hq0, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        ← Real.exp_neg, Real.exp_le_exp]
      push_cast
      have h8 : (j : ℝ) * ⌊δ * N⌋₊ * -Real.log q ≤ j * (δ * N) * -Real.log q := by gcongr
      have h9 : N * (δ * (j * -Real.log q)) ≤ N * Real.log r := by
        gcongr
        refine le_trans ?_ hδ3
        gcongr <;> linarith
      nlinarith
    rw [← pow_mul, h6, pow_add, pow_add]
    have h8 : 0 < q ^ (j * (N - ⌊δ * N⌋₊ - j)) := by positivity
    have h9 : 1 ≤ q ^ (j * ⌊δ * N⌋₊) * r ^ N := by
      have : 0 < r ^ N := by positivity
      calc (1 : ℝ) = (r ^ N)⁻¹ * r ^ N := by field_simp
        _ ≤ _ := by gcongr
    calc q ^ (j * (N - ⌊δ * N⌋₊ - j)) = q ^ (j * (N - ⌊δ * N⌋₊ - j)) * 1 := (mul_one _).symm
      _ ≤ q ^ (j * (N - ⌊δ * N⌋₊ - j)) * (q ^ (j * ⌊δ * N⌋₊) * r ^ N) := by gcongr
      _ = _ := by field_simp
  have h6 := h1 δ hδ1 N
  calc a ^ N * ((#(smallSets N ⌊δ * N⌋₊) : ℝ) ^ j *
        ((#(smallSets N ⌊δ * N⌋₊) : ℝ) ^ j * q ^ (j * (N - ⌊δ * N⌋₊ - j))))
      ≤ a ^ N * ((r ^ N) ^ j * ((r ^ N) ^ j * ((q ^ (j * j))⁻¹ * (q ^ j) ^ N * r ^ N))) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, ← pow_mul r (2 * j + 1) N, ← pow_mul r N j]
      have : r ^ ((2 * j + 1) * N) = r ^ (N * j) * r ^ (N * j) * r ^ N := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
      rw [this]
      ring

end RandomGames
