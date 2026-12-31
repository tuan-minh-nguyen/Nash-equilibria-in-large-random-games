module

public import RandomGames.Percolation.Basic

/-! # The giant component of the percolation on the hypercube

* `mBeta β`: the number `m_β = ⌊(-log₂ (1 - β))⁻¹⌋`.
* `expSmall_ball_sdiff_cluster`: for small `δ > 0`, with a probability that is exponentially close to one,
  each ball of radius `δ N` contains at most `m_β` vertices outside of the component of `0`. This is
  Theorem 2(a) of McDiarmid, Scott and Withers, together with the fact that `0` belongs to the giant
  component.
* `eq_cluster_of_isLargest`: in this case the component of `0` is the only component of largest size.
* `expSmall_ball_sdiff_largestCluster`: the same estimate for the vertices outside of the largest component.
-/

@[expose] public section

open Finset Filter
open scoped Classical

namespace RandomGames

variable {N : ℕ}

/-- The number `m_β = ⌊(-log₂ (1 - β))⁻¹⌋`. -/
noncomputable def mBeta (β : ℝ) : ℕ := ⌊(-Real.logb 2 (1 - β))⁻¹⌋₊

theorem neg_logb_pos {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : 0 < -Real.logb 2 (1 - β) := by
  have := Real.logb_neg (b := 2) (x := 1 - β) (by norm_num) (by linarith) (by linarith)
  linarith

/-- The defining property of `m_β` that is used in the proofs. -/
theorem two_mul_pow_mBeta_lt {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    2 * (1 - β) ^ (mBeta β + 1) < 1 := by
  have hL := neg_logb_pos h0 h1
  have h2 : (-Real.logb 2 (1 - β))⁻¹ < mBeta β + 1 := Nat.lt_floor_add_one _
  have h3 : 1 < ((mBeta β : ℝ) + 1) * -Real.logb 2 (1 - β) := by
    rwa [inv_lt_iff_one_lt_mul₀ hL] at h2
  have h4 : Real.logb 2 ((1 - β) ^ (mBeta β + 1)) < -1 := by
    rw [Real.logb_pow]
    push_cast
    linarith
  have h5 : (1 - β) ^ (mBeta β + 1) < 2 ^ (-1 : ℝ) := by
    rwa [Real.logb_lt_iff_lt_rpow (by norm_num) (by have : 0 < 1 - β := by linarith
                                                    positivity)] at h4
  rw [Real.rpow_neg_one] at h5
  linarith

theorem one_le_mBeta {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) : 1 ≤ mBeta β := by
  have hL := neg_logb_pos h0 (by linarith)
  rw [mBeta, Nat.one_le_floor_iff, one_le_inv₀ hL]
  have h2 : Real.logb 2 (1 / 2) ≤ Real.logb 2 (1 - β) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have h3 : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  linarith

/-- The bound in `pr_not_connected_le` is exponentially small. -/
theorem expSmall_not_connected {β δ : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (hδ : 0 < δ) :
    ExpSmall fun N ↦ 2 ^ N * (N * (2 ^ N * (2 ^ N *
      (1 - β ^ 3) ^ ((⌊δ * N⌋₊ / 2) * (⌊δ * N⌋₊ / 2))))) := by
  have hq0 : 0 ≤ 1 - β ^ 3 := by linarith [pow_le_one₀ (n := 3) h0.le h1]
  have hq1 : 1 - β ^ 3 < 1 := by linarith [pow_pos h0 3]
  obtain ⟨C, hC⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 32 by norm_num) hq1
  refine (expSmall_pow (θ := 1 / 2) (by norm_num) (by norm_num)).of_le ?_
  filter_upwards [eventually_ge_atTop ⌈16 / δ⌉₊, eventually_ge_atTop ⌈16 * C / δ ^ 2⌉₊] with N hN1 hN2
  have hN1' : 16 ≤ δ * N := by
    have := Nat.ceil_le.1 hN1
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have hN2' : 16 * C ≤ δ ^ 2 * N := by
    have := Nat.ceil_le.1 hN2
    rwa [div_le_iff₀ (by positivity), mul_comm (N : ℝ)] at this
  have h3 : δ * N / 4 ≤ (⌊δ * N⌋₊ / 2 : ℕ) := by
    have h4 : δ * N < ⌊δ * N⌋₊ + 1 := Nat.lt_floor_add_one _
    have h5 : ⌊δ * N⌋₊ ≤ 2 * (⌊δ * N⌋₊ / 2) + 1 := by omega
    have h6 : (⌊δ * N⌋₊ : ℝ) ≤ 2 * (⌊δ * N⌋₊ / 2 : ℕ) + 1 := by exact_mod_cast h5
    linarith
  have h4 : C * N ≤ (⌊δ * N⌋₊ / 2) * (⌊δ * N⌋₊ / 2) := by
    have h5 : (C : ℝ) * N ≤ (⌊δ * N⌋₊ / 2 : ℕ) * (⌊δ * N⌋₊ / 2 : ℕ) := by
      calc (C : ℝ) * N ≤ δ ^ 2 * N / 16 * N := by gcongr; linarith
        _ = (δ * N / 4) * (δ * N / 4) := by ring
        _ ≤ _ := by gcongr
    exact_mod_cast h5
  have h5 : (1 - β ^ 3) ^ ((⌊δ * N⌋₊ / 2) * (⌊δ * N⌋₊ / 2)) ≤ (1 / 32) ^ N := by
    calc (1 - β ^ 3) ^ ((⌊δ * N⌋₊ / 2) * (⌊δ * N⌋₊ / 2)) ≤ (1 - β ^ 3) ^ (C * N) :=
          pow_le_pow_of_le_one hq0 hq1.le h4
      _ = ((1 - β ^ 3) ^ C) ^ N := pow_mul _ _ _
      _ ≤ _ := by gcongr
  have h6 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
  calc 2 ^ N * (N * (2 ^ N * (2 ^ N * (1 - β ^ 3) ^ ((⌊δ * N⌋₊ / 2) * (⌊δ * N⌋₊ / 2)))))
      ≤ 2 ^ N * (2 ^ N * (2 ^ N * (2 ^ N * (1 / 32 : ℝ) ^ N))) := by gcongr
    _ = (1 / 2) ^ N := by
      simp only [← mul_pow]
      norm_num

/-- With a probability that is exponentially close to one, each ball of radius `δ N` contains at most `m`
vertices outside of the component of `0`. -/
theorem expSmall_ball_sdiff_cluster {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {m : ℕ}
    (hm : 2 * (1 - β) ^ (m + 1) < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≤ δ₀, ExpSmall fun N ↦ (bernoulli β h0.le h1.le).pr
      fun b : Edge N → Bool ↦ ∃ v, m < #(ball ⌊δ * N⌋₊ v \ cluster b Profile.zero) := by
  have hq0 : 0 < 1 - β := by linarith
  have hq1 : 1 - β ≤ 1 := by linarith
  obtain ⟨δ₁, hδ₁, H1⟩ := exists_expSmall_ball zero_lt_two hq0 hq1 hm
  obtain ⟨δ₂, hδ₂, H2⟩ := exists_expSmall_ball (j := 1) zero_lt_one hq0 hq1 (by linarith)
  have hδ₀ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine ⟨min δ₁ δ₂, hδ₀, fun δ hδ ↦ ?_⟩
  set d := min δ₁ δ₂
  have e1 := H1 d hδ₀ (min_le_left _ _)
  have e2 := H2 d hδ₀ (min_le_right _ _)
  refine ((e1.add e2).add (expSmall_not_connected h0 h1.le hδ₀)).of_le ?_
  filter_upwards [eventually_ge_atTop ⌈3 / d⌉₊, eventually_gt_atTop (m + 2)] with N hN1 hN2
  have hr : 3 ≤ ⌊d * N⌋₊ := by
    refine Nat.le_floor ?_
    have := Nat.ceil_le.1 hN1
    rw [div_le_iff₀ hδ₀] at this
    push_cast
    linarith
  have hc : ∀ (v : Profile N) (i : Fin N),
      (bernoulli β h0.le h1.le).mass (fun s ↦ ¬s = true) ≤ 1 - β := fun _ _ ↦ (mass_closed _ _).le
  have p1 := pr_exists_ball_le (N := N) (bernoulli β h0.le h1.le) (fun _ _ s ↦ s = true) hq0.le hq1 hc
    ⌊d * N⌋₊ ⌊d * N⌋₊ m
  have p2 := pr_forall_deg_le (N := N) (bernoulli β h0.le h1.le) (fun _ _ s ↦ s = true) hq0.le hq1 hc
    {Profile.zero} ⌊d * N⌋₊
  have p3 := pr_not_connected_le (N := N) h0.le h1.le (K := ⌊d * N⌋₊) (k := ⌊d * N⌋₊ / 2) (by omega)
  have hS : (1 : ℝ) ≤ #(smallSets N ⌊d * N⌋₊) := by exact_mod_cast one_le_card_smallSets N _
  have p2' : (bernoulli β h0.le h1.le).pr (fun b : Edge N → Bool ↦
      ∀ v ∈ ({Profile.zero} : Finset (Profile N)), deg (fun _ _ s ↦ s = true) b v ≤ ⌊d * N⌋₊) ≤
      1 ^ N * ((#(smallSets N ⌊d * N⌋₊) : ℝ) ^ 1 * ((#(smallSets N ⌊d * N⌋₊) : ℝ) ^ 1 *
        (1 - β) ^ (1 * (N - ⌊d * N⌋₊ - 1)))) := by
    simp only [card_singleton, one_pow, one_mul, pow_one] at p2 ⊢
    exact p2.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hS) (by positivity))
  refine le_trans ?_ (add_le_add (add_le_add p1 p2') p3)
  refine le_trans ?_ (add_le_add_left (ProbVec.pr_or_le _ _ _) _)
  refine le_trans ?_ (ProbVec.pr_or_le _ _ _)
  refine ProbVec.pr_mono _ fun b ↦ ?_
  rintro ⟨v, hv⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
  obtain ⟨z, hz, c2⟩ := c2
  rw [mem_singleton] at hz
  subst hz
  -- all vertices of high degree are connected to `0`
  have hconn : ∀ u, ⌊d * N⌋₊ < openDeg b u → Connected b Profile.zero u := fun u hu ↦ by
    refine connected_of_high (H := fun u ↦ ⌊d * N⌋₊ < openDeg b u) hN2 (fun v ↦ ?_)
      (fun x a hx hy ↦ c3 x a hx hy) c2 hu
    refine (card_le_card fun u hu ↦ ?_).trans (c1 v)
    obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨ball_mono hr v hu1, not_lt.1 hu2⟩
  refine absurd hv (not_lt.2 ((card_le_card fun u hu ↦ ?_).trans (c1 v)))
  rw [Finset.mem_sdiff, mem_cluster] at hu
  refine mem_filter.2 ⟨ball_mono (Nat.floor_le_floor (by gcongr)) v hu.1, ?_⟩
  by_contra h
  exact hu.2 (hconn u (not_le.1 h))

/-- `S` is the vertex set of a connected component of largest size. -/
def IsLargestCluster (b : Edge N → Bool) (S : Finset (Profile N)) : Prop :=
  (∃ u, S = cluster b u) ∧ ∀ v, #(cluster b v) ≤ #S

theorem exists_isLargestCluster (b : Edge N → Bool) : ∃ S, IsLargestCluster b S := by
  obtain ⟨u, -, hu⟩ := exists_max_image univ (fun u ↦ #(cluster b u)) ⟨Profile.zero, mem_univ _⟩
  exact ⟨_, ⟨u, rfl⟩, fun v ↦ hu v (mem_univ v)⟩

theorem cluster_eq_or_disjoint (b : Edge N → Bool) (u v : Profile N) :
    cluster b u = cluster b v ∨ Disjoint (cluster b u) (cluster b v) := by
  by_cases h : Connected b u v
  · left
    ext w
    simp only [mem_cluster]
    exact ⟨h.symm.trans, h.trans⟩
  · right
    refine disjoint_left.2 fun w h1 h2 ↦ h ?_
    exact (mem_cluster.1 h1).trans (mem_cluster.1 h2).symm

/-- A set that contains at most `m` vertices of each ball of radius one contains less than half of the
vertices if `2 m < N`. -/
theorem two_mul_card_lt {F : Finset (Profile N)} {m : ℕ} (hm : 2 * m < N)
    (h : ∀ v, #(ball 1 v ∩ F) ≤ m) : 2 * #F < 2 ^ N := by
  have h1 : #F * N ≤ m * 2 ^ N := by
    calc #F * N = ∑ _u ∈ F, N := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ F, #(univ.filter fun v ↦ u ∈ ball 1 v) := by
        refine sum_le_sum fun u _ ↦ ?_
        calc N = #(univ.image fun i ↦ u.flip i) := by
              rw [card_image_of_injective _ u.flip_injective, card_univ, Fintype.card_fin]
          _ ≤ _ := card_le_card fun v hv ↦ by
              obtain ⟨i, -, rfl⟩ := mem_image.1 hv
              simp [hammingDist_flip_self]
      _ = ∑ v : Profile N, #(ball 1 v ∩ F) := by
        simp only [card_eq_sum_ones, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [← sum_filter]
        congr 1
        ext u
        simp [and_comm]
      _ ≤ ∑ _v : Profile N, m := sum_le_sum fun v _ ↦ h v
      _ = m * 2 ^ N := by rw [sum_const, card_univ, card_profile, smul_eq_mul, mul_comm]
  have h2 : 0 < 2 ^ N := by positivity
  by_contra hcon
  rw [not_lt] at hcon
  have h3 : 2 ^ N * N ≤ 2 * m * 2 ^ N := by
    calc 2 ^ N * N ≤ 2 * #F * N := Nat.mul_le_mul_right N hcon
      _ = 2 * (#F * N) := by ring
      _ ≤ 2 * (m * 2 ^ N) := by omega
      _ = _ := by ring
  have h4 : N ≤ 2 * m := by
    rw [mul_comm] at h3
    exact Nat.le_of_mul_le_mul_right h3 h2
  omega

/-- If each ball of radius one contains at most `m` vertices outside of the component of `0`, then this
component is the only one of largest size. -/
theorem eq_cluster_of_isLargest {b : Edge N → Bool} {m : ℕ} (hm : 2 * m < N)
    (h : ∀ v, #(ball 1 v \ cluster b Profile.zero) ≤ m) {S : Finset (Profile N)}
    (hS : IsLargestCluster b S) : S = cluster b Profile.zero := by
  obtain ⟨⟨u, rfl⟩, hmax⟩ := hS
  refine (cluster_eq_or_disjoint b u Profile.zero).resolve_right fun hd ↦ ?_
  have h1 := two_mul_card_lt (F := (cluster b Profile.zero)ᶜ) hm fun v ↦ by
    simpa only [sdiff_eq_inter_compl] using h v
  have h2 := card_le_card (subset_compl_iff_disjoint_right.2 hd)
  have h3 := hmax Profile.zero
  have h4 := card_add_card_compl (cluster b (Profile.zero : Profile N))
  rw [card_profile] at h4
  omega

/-- For large `N` we have `r ≤ ⌊δ N⌋`. -/
theorem eventually_le_floor {δ : ℝ} (hδ : 0 < δ) (r : ℕ) : ∀ᶠ N : ℕ in atTop, r ≤ ⌊δ * N⌋₊ := by
  filter_upwards [eventually_ge_atTop ⌈r / δ⌉₊] with N hN
  refine Nat.le_floor ?_
  have := Nat.ceil_le.1 hN
  rw [div_le_iff₀ hδ] at this
  linarith

/-- Theorem 2(a) of McDiarmid, Scott and Withers, in the form that is used in the proof of Lemma 2.3: for a small
`δ > 0`, with a probability that is exponentially close to one, each ball of radius `δ N` contains at most `m`
vertices outside of the largest component. -/
theorem expSmall_ball_sdiff_largestCluster {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {m : ℕ}
    (hm : 2 * (1 - β) ^ (m + 1) < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ExpSmall fun N ↦ (bernoulli β h0.le h1.le).pr
      fun b : Edge N → Bool ↦ ∃ S, IsLargestCluster b S ∧ ∃ v, m < #(ball ⌊δ * N⌋₊ v \ S) := by
  obtain ⟨δ, hδ, h⟩ := expSmall_ball_sdiff_cluster h0 h1 hm
  refine ⟨δ, hδ, (h δ le_rfl).of_le ?_⟩
  filter_upwards [eventually_le_floor hδ 1, eventually_gt_atTop (2 * m)] with N hN1 hN2
  refine ProbVec.pr_mono _ fun b ↦ ?_
  rintro ⟨S, hS, v, hv⟩
  by_contra hcon
  push Not at hcon
  have h2 : S = cluster b Profile.zero := eq_cluster_of_isLargest hN2
    (fun w ↦ (card_le_card (sdiff_subset_sdiff (ball_mono hN1 w) Subset.rfl)).trans (hcon w)) hS
  rw [h2] at hv
  exact absurd hv (not_lt.2 (hcon v))

end RandomGames
