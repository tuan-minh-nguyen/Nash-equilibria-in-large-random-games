module

public import RandomGames.Analysis.ClusterNumber
public import RandomGames.Main.HitEquilibrium

/-! # The process hits an equilibrium before it hits a trap: the canonical construction

This is the last part of the proof of Theorem 1.3, for the process `X` that is constructed from the clocks.

* `HitsPNEFirst o x`: the path `x` hits a PNE before it hits any trap, that is, `τ < ξ`.
* `hitsPNEFirst_of_hits`: the deterministic argument at the end of the proof.
* `expSmall_not_hitsPNEFirst`: the probability of `τ ≥ ξ` is exponentially small, uniformly over all processes that
  satisfy Assumption 1.2 with given constants `κ₁` and `κ₂`.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Classical

namespace RandomGames

variable {N : ℕ} {β : ℝ}

/-- The path `x` hits a PNE before it hits any trap. -/
def HitsPNEFirst (o : Orientation N) (x : ℕ → Profile N) : Prop :=
  ∃ σ, IsPNE o (x σ) ∧ ∀ r ≤ σ, ∀ T, IsTrap o T → x r ∉ T

theorem HitsPNEFirst.congr {o : Orientation N} {x x' : ℕ → Profile N} {σ : ℕ} (hx : ∀ r ≤ σ, x' r = x r)
    (h1 : IsPNE o (x σ)) (h2 : ∀ r ≤ σ, ∀ T, IsTrap o T → x r ∉ T) : HitsPNEFirst o x' :=
  ⟨σ, by rwa [hx σ le_rfl], fun r hr T hT ↦ by rw [hx r hr]; exact h2 r hr T hT⟩

variable {m : ℕ} {D : Finset (Profile N)} {o : Orientation N} {x : ℕ → Profile N}

/-- If the event `𝒜_{k+1}` occurs, then each vertex of `Π_N` that is visited between the times `1` and
`S_{k+1} + m - 1` belongs to one of the first `k + 1` clusters. -/
theorem exists_mem_clusterOf (hm : 1 ≤ m) (hx : ∀ r, Adj (x r) (x (r + 1))) {k t : ℕ} {W : Finset (Profile N)}
    (h : Disc m D x (GoodPNE m D o x) (k + 1) t W) (hhit : Hits m D x t) {r : ℕ} (h1 : 1 ≤ r)
    (hr : r ≤ t + (m - 1)) (hmem : x r ∈ nearSet m D) :
    ∃ s, GoodPNE m D o x s ∧ x r ∈ comp m D (x s) ∧ clusterOf m D (x s) = comp m D (x s) := by
  by_cases hrt : r ≤ t
  · obtain ⟨s, -, -, hs, hsmem, hrs, -⟩ := h.exists_of_mem (h.visited hm h1 hrt hmem)
    exact ⟨s, hs, clusterOf_subset_comp m D _ hrs, hs.1.clusterOf_eq hm hsmem⟩
  · -- after the time `S_{k+1}` the path does not leave the cluster number `k + 1`
    cases h with
    | succ _ ht hQ =>
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
      have h3 := hammingDist_path_le hx r j
      rw [← hj] at h3
      have h4 := mem_inter.1 hhit
      exact ⟨t, hQ, mem_comp_of_dist_le h4.1 (clusterOf_subset_comp m D _ h4.2) (h3.trans (by omega)),
        hQ.1.clusterOf_eq hm ht.mem⟩

variable {p : Orientation N → Profile N → Profile N → ℝ} {c : ℝ} {des : Finset (Profile N) → Profile N}

/-- The deterministic argument at the end of the proof of Theorem 1.3. If `0 ∉ Π_N`, if all absorbing sets have at most
`m` elements, if the first `k + 1` clusters are good and contain only PNEs and if the event `𝒜_{k+1}` occurs, then the
process `X` hits a PNE before it hits any trap. -/
theorem hitsPNEFirst_of_hits (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : IsTransition p c)
    (hdes : ∀ U, U.Nonempty → des U ∈ U) {χ : Clocks N} (h0 : Profile.zero ∉ nearSet m (designated m des o))
    (habs : ∀ U, IsAbs o U → #U ≤ m) {k t : ℕ} {W : Finset (Profile N)}
    (h : Disc m (designated m des o) (walk p o (designated m des o) χ)
      (GoodPNE m (designated m des o) o (walk p o (designated m des o) χ)) (k + 1) t W)
    (hhit : Hits m (designated m des o) (walk p o (designated m des o) χ) t) :
    HitsPNEFirst o (origWalk p o χ) := by
  set D := designated m des o
  set x := walk p o D χ
  have hadj : ∀ r, Adj (x r) (x (r + 1)) := walk_adj hN hp (fun v hv ↦ hv.mem_designated hdes hm) χ
  have hpos : ∀ r, x r ∈ nearSet m D → 1 ≤ r := fun r hr ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr'
    · exact absurd hr h0
    · exact hr'
  -- the designated vertices that are visited until the time `S_{k+1} + m - 1` are PNEs
  have hpne : ∀ r ≤ t + (m - 1), x r ∈ D → IsPNE o (x r) := fun r hr hrD ↦ by
    have hmem := subset_nearSet m D hrD
    obtain ⟨s, hs, hrs, heq⟩ := exists_mem_clusterOf hm hadj h hhit (hpos r hmem) hr hmem
    exact hs.2 _ (mem_inter.2 ⟨hrD, heq ▸ hrs⟩)
  -- no trap is visited until the time `S_{k+1} + m - 1`
  have htrap : ∀ r ≤ t + (m - 1), ∀ T, IsTrap o T → x r ∉ T := fun r hr T hT hrT ↦ by
    have hTm := habs T hT.isAbs
    have hdT := hdes T hT.nonempty
    have hd : des T ∈ D := mem_designated.2 ⟨T, hT.isAbs, hTm, rfl⟩
    have h2 := hT.hammingDist_add_two_le hrT hdT
    have h3 : hammingDist (x r) (des T) ≤ m - 1 := by omega
    have hmem : x r ∈ nearSet m D := mem_nearSet.2 ⟨des T, hd, h3⟩
    obtain ⟨s, hs, hrs, heq⟩ := exists_mem_clusterOf hm hadj h hhit (hpos r hmem) hr hmem
    refine hT.not_isPNE hdT (hs.2 _ (mem_inter.2 ⟨hd, ?_⟩))
    rw [heq, ← comp_eq_of_mem hrs]
    exact mem_comp.2 ⟨subset_nearSet m D hd, (nearConn_of_mem hd h3).symm⟩
  -- the first visit of a designated vertex
  have hσ : ∃ r, x r ∈ D := ⟨_, (mem_inter.1 hhit).1⟩
  have h4 : Nat.find hσ ≤ t + (m - 1) := Nat.find_min' hσ (mem_inter.1 hhit).1
  exact HitsPNEFirst.congr (origWalk_eq_walk o D χ fun r hr ↦ Nat.find_min hσ hr)
    (hpne _ h4 (Nat.find_spec hσ)) fun r hr ↦ htrap r (hr.trans h4)

/-- If the first `q` clusters are good and contain only PNEs, and if the event `GoodMiss` fails for one of them, then
one of the events `𝒜_k` with `k ≤ q` occurs. -/
theorem exists_hits {q : ℕ} (h : ∀ k ≤ q, Discovers m D x (GoodPNE m D o x) k)
    (h' : ¬Discovers m D x (GoodMiss m D o x) q) :
    ∃ k t W, Disc m D x (GoodPNE m D o x) (k + 1) t W ∧ Hits m D x t := by
  have hex : ∃ k, ¬Discovers m D x (GoodMiss m D o x) k := ⟨q, h'⟩
  have hk := Nat.find_spec hex
  have hkq := Nat.find_min' hex h'
  have hmin := fun j ↦ Nat.find_min (H := hex) (m := j)
  generalize Nat.find hex = k at hk hkq hmin
  rcases k with _ | k
  · exact absurd ⟨0, ∅, .zero⟩ hk
  obtain ⟨s, W, h1⟩ := not_not.1 (hmin k (Nat.lt_succ_self k))
  obtain ⟨t, W', h2⟩ := h (k + 1) hkq
  refine ⟨k, t, W', h2, ?_⟩
  by_contra hhit
  cases h2 with
  | succ h3 ht hQ =>
    obtain ⟨rfl, rfl⟩ := h3.unique h1
    exact hk ⟨t, _, h1.succ ht ⟨hQ, hhit⟩⟩

/-- Theorem 1.3 for the canonical construction: the probability that `τ < ξ` fails is exponentially small. The bound is
uniform over all transition probabilities that satisfy Assumption 1.2 with given constants `κ₁` and `κ₂`. -/
theorem expSmall_not_hitsPNEFirst (h0 : 0 < β) (h1 : β < 1 / 2) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    ∃ f : ℕ → ℝ, ExpSmall f ∧ ∀ N, 1 ≤ N → ∀ p : Orientation N → Profile N → Profile N → ℝ,
      IsTransition p (κ₁ * (N : ℝ) ^ (-κ₂)) →
      (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦
        ¬HitsPNEFirst o (origWalk p o χ)) ≤ f N := by
  obtain ⟨f, hf, hf'⟩ := expSmall_not_only_equilibria h0 h1 subExp_clusterNumber
  have hm := one_le_mBeta h0 h1.le
  set m := mBeta β
  have e1 : ExpSmall fun N ↦
      (1 - (β * min (κ₁ * (N : ℝ) ^ (-κ₂)) (N : ℝ)⁻¹) ^ (m - 1)) ^ clusterNumber N := by
    refine expSmall_one_sub_pow_clusterNumber (Eventually.mono (eventually_ge_atTop 1) fun N hN ↦ ?_)
      (K₁ := (β * min κ₁ 1) ^ (m - 1)) (pow_pos (mul_pos h0 (lt_min hκ₁ one_pos)) _) ((κ₂ + 1) * (m - 1 : ℕ))
      (Eventually.mono (eventually_ge_atTop 1) fun N hN ↦ le_hitProb h0 hκ₁ hκ₂ (m - 1) hN)
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : 0 ≤ min (κ₁ * (N : ℝ) ^ (-κ₂)) (N : ℝ)⁻¹ := le_min (by positivity) (by positivity)
    have h3 : min (κ₁ * (N : ℝ) ^ (-κ₂)) (N : ℝ)⁻¹ ≤ 1 := (min_le_right _ _).trans (inv_le_one_of_one_le₀ hN')
    exact pow_le_one₀ (mul_nonneg h0.le h2) (by nlinarith)
  refine ⟨_, hf.add e1, fun N hN p hp ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < κ₁ * (N : ℝ) ^ (-κ₂) := by positivity
  -- the designated vertices for a given value `η` of the clocks
  let des : Finset (Profile N) → Profile N := minClock fun _ ↦ 0
  have hdes : ∀ U, U.Nonempty → des U ∈ U := fun U hU ↦ minClock_mem _ hU
  refine le_trans (ProbVec.annealed_mono _ fun o χ h ↦ ?_) ((ProbVec.annealed_or_le _ _ _).trans
    (add_le_add (hf' N hN p _ hp hc des hdes) (annealed_goodMiss_le h0 h1 hN hm hp hc hdes (clusterNumber N))))
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨ho, h2⟩, h3⟩ := hcon
  have ho' := ho
  simp only [Atypical, not_or, not_exists, not_and, not_not, not_lt] at ho'
  have h4 := ho'.2.2.2.1 des hdes
  obtain ⟨k, t, W, h5, h6⟩ := exists_hits h2 fun h ↦ h4 (h3 h)
  exact h (hitsPNEFirst_of_hits hN hm hp hdes h4 ho'.1 h5 h6)

end RandomGames
