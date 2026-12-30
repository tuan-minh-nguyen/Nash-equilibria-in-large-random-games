module

public import RandomGames.Cluster.Basic

/-! # The discovery of new clusters

For a path `x` the times `S_0 = 0`, `S_1`, `S_2`, … are defined recursively in Section 3.2: `S_k` is the first time
`t > S_{k-1}` at which `x t` belongs to `Π_N` but not to one of the clusters of `x (S_1)`, …, `x (S_{k-1})`.

* `IsNext m D x s W t`: `t` is the first time after `s` at which the path is in `Π_N \ W`.
* `Disc m D x Q k t W`: we have `S_k = t`, the set `W` is the union of the clusters of `x (S_1)`, …, `x (S_k)`, and
  the condition `Q (S_j)` holds for `1 ≤ j ≤ k`.
* `Disc.visited`: all vertices of `Π_N` that are visited between the times `1` and `S_k` belong to `W`.
* `Disc.notMem_cluster`: if the clusters are good, then the path does not visit the `k`-th cluster before `S_k`.
* `exists_disc`: if the path visits all vertices infinitely often, if all clusters are good and if there are more than
  `q m` designated vertices, then `S_q < ∞`.
* `Arrives m D x Q k t`: we have `S_{k+1} = t`, and `Q (S_j)` holds for `1 ≤ j ≤ k`.
-/

@[expose] public section

open Finset
open scoped Classical

namespace RandomGames

variable {N : ℕ} {m : ℕ} {D : Finset (Profile N)} {x x' : ℕ → Profile N} {Q Q' : ℕ → Prop}

/-- `t` is the first time after `s` at which the path belongs to `Π_N \ W`. -/
structure IsNext (m : ℕ) (D : Finset (Profile N)) (x : ℕ → Profile N) (s : ℕ) (W : Finset (Profile N))
    (t : ℕ) : Prop where
  lt : s < t
  mem : x t ∈ nearSet m D
  notMem : x t ∉ W
  min : ∀ r, s < r → r < t → x r ∈ nearSet m D → x r ∈ W

/-- `S_k = t`, the set `W` is the union of the clusters of `x (S_1)`, …, `x (S_k)`, and the condition `Q (S_j)` holds
for `1 ≤ j ≤ k`. -/
inductive Disc (m : ℕ) (D : Finset (Profile N)) (x : ℕ → Profile N) (Q : ℕ → Prop) :
    ℕ → ℕ → Finset (Profile N) → Prop
  | zero : Disc m D x Q 0 0 ∅
  | succ {k s t : ℕ} {W : Finset (Profile N)} (h : Disc m D x Q k s W) (ht : IsNext m D x s W t) (hQ : Q t) :
      Disc m D x Q (k + 1) t (W ∪ clusterOf m D (x t))

theorem IsNext.unique {s t t' : ℕ} {W : Finset (Profile N)} (h : IsNext m D x s W t)
    (h' : IsNext m D x s W t') : t = t' := by
  rcases lt_trichotomy t t' with h1 | h1 | h1
  · exact absurd (h'.min t h.lt h1 h.mem) h.notMem
  · exact h1
  · exact absurd (h.min t' h'.lt h1 h'.mem) h'.notMem

theorem IsNext.congr {s t : ℕ} {W : Finset (Profile N)} (h : IsNext m D x s W t)
    (hx : ∀ r ≤ t, x r = x' r) : IsNext m D x' s W t where
  lt := h.lt
  mem := hx t le_rfl ▸ h.mem
  notMem := hx t le_rfl ▸ h.notMem
  min r h1 h2 := hx r h2.le ▸ h.min r h1 h2

theorem exists_isNext {s : ℕ} {W : Finset (Profile N)} (h : ∃ r > s, x r ∈ nearSet m D ∧ x r ∉ W) :
    ∃ t, IsNext m D x s W t := by
  have h1 := Nat.find_spec h
  refine ⟨Nat.find h, h1.1, h1.2.1, h1.2.2, fun r hr hrt hmem ↦ ?_⟩
  by_contra hW
  exact Nat.find_min h hrt ⟨hr, hmem, hW⟩

theorem Disc.unique {k t t' : ℕ} {W W' : Finset (Profile N)} (h : Disc m D x Q k t W)
    (h' : Disc m D x Q' k t' W') : t = t' ∧ W = W' := by
  induction h generalizing t' W' with
  | zero => cases h'; exact ⟨rfl, rfl⟩
  | succ h ht _ ih =>
    cases h' with
    | succ h1 ht' _ =>
      obtain ⟨rfl, rfl⟩ := ih h1
      obtain rfl := ht.unique ht'
      exact ⟨rfl, rfl⟩

theorem Disc.congr {k t : ℕ} {W : Finset (Profile N)} (h : Disc m D x Q k t W)
    (hx : ∀ r ≤ t, x r = x' r) (hQ : ∀ r ≤ t, Q r → Q' r) : Disc m D x' Q' k t W := by
  induction h with
  | zero => exact .zero
  | @succ k s t W h ht hQt ih =>
    have := ht.lt
    rw [hx t le_rfl]
    exact .succ (ih (fun r hr ↦ hx r (by omega)) fun r hr ↦ hQ r (by omega)) (ht.congr hx) (hQ t le_rfl hQt)

theorem Disc.imp {k t : ℕ} {W : Finset (Profile N)} (h : Disc m D x Q k t W)
    (hQ : ∀ r ≤ t, Q r → Q' r) : Disc m D x Q' k t W := h.congr (fun _ _ ↦ rfl) hQ

theorem Disc.and {k t t' : ℕ} {W W' : Finset (Profile N)} (h : Disc m D x Q k t W)
    (h' : Disc m D x Q' k t' W') : Disc m D x (fun r ↦ Q r ∧ Q' r) k t W := by
  induction h generalizing t' W' with
  | zero => exact .zero
  | succ h ht hQ ih =>
    cases h' with
    | succ h1 ht' hQ' =>
      obtain ⟨rfl, rfl⟩ := h.unique h1
      obtain rfl := ht.unique ht'
      exact .succ (ih h1) ht ⟨hQ, hQ'⟩

/-- All vertices of `Π_N` that are visited between the times `1` and `S_k` belong to one of the first `k` clusters. -/
theorem Disc.visited (hm : 1 ≤ m) {k t : ℕ} {W : Finset (Profile N)} (h : Disc m D x Q k t W) {r : ℕ}
    (h1 : 1 ≤ r) (hrt : r ≤ t) (hr : x r ∈ nearSet m D) : x r ∈ W := by
  induction h with
  | zero => omega
  | @succ k s t W h ht _ ih =>
    by_cases hrs : r ≤ s
    · exact mem_union_left _ (ih hrs)
    · by_cases hrt' : r = t
      · rw [hrt'] at hr ⊢
        exact mem_union_right _ (self_mem_clusterOf hm hr)
      · exact mem_union_left _ (ht.min r (by omega) (by omega) hr)

/-- Each vertex of `W` belongs to one of the first `k` clusters. -/
theorem Disc.exists_of_mem {k t : ℕ} {W : Finset (Profile N)} (h : Disc m D x Q k t W) {v : Profile N}
    (hv : v ∈ W) : ∃ s, 1 ≤ s ∧ s ≤ t ∧ Q s ∧ x s ∈ nearSet m D ∧ v ∈ clusterOf m D (x s) ∧
      clusterOf m D (x s) ⊆ W := by
  induction h with
  | zero => simp at hv
  | @succ k s t W h ht hQ ih =>
    have := ht.lt
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := ih hv
      exact ⟨r, h1, by omega, h3, h4, h5, h6.trans subset_union_left⟩
    · exact ⟨t, by omega, le_rfl, hQ, ht.mem, hv, subset_union_right⟩

/-- If the clusters are good, then the first `k` clusters contain at most `k m` designated vertices. -/
theorem Disc.card_inter_le (hm : 1 ≤ m) (hQ : ∀ r, Q r → IsGood m D (x r)) {k t : ℕ} {W : Finset (Profile N)}
    (h : Disc m D x Q k t W) : #(D ∩ W) ≤ k * m := by
  induction h with
  | zero => simp
  | @succ k s t W h ht hQt ih =>
    rw [inter_union_distrib_left, (hQ t hQt).inter_clusterOf hm ht.mem]
    have h1 := card_union_le (D ∩ W) (designatedOf m D (x t))
    have h2 := card_designatedOf_le m D (x t)
    rw [add_mul, one_mul]
    omega

/-- If the clusters are good, then `W` is a union of connected components of `Π_N`. -/
theorem Disc.mem_of_mem_comp (hm : 1 ≤ m) (hQ : ∀ r, Q r → IsGood m D (x r)) {k t : ℕ}
    {W : Finset (Profile N)} (h : Disc m D x Q k t W) {u v : Profile N} (hu : u ∈ W) (hv : v ∈ comp m D u) :
    v ∈ W := by
  obtain ⟨s, -, -, hQs, hs, hus, hsW⟩ := h.exists_of_mem hu
  rw [(hQ s hQs).clusterOf_eq hm hs] at hus hsW
  rw [comp_eq_of_mem hus] at hv
  exact hsW hv

/-- If the clusters are good, then the path does not visit the new cluster before its discovery, except possibly
at time `0`. -/
theorem Disc.notMem_cluster (hm : 1 ≤ m) (hQ : ∀ r, Q r → IsGood m D (x r)) {k s t : ℕ}
    {W : Finset (Profile N)} (h : Disc m D x Q k s W) (ht : IsNext m D x s W t) {r : ℕ} (h1 : 1 ≤ r)
    (hrt : r < t) : x r ∉ comp m D (x t) := by
  intro hr
  have hrW : x r ∈ W := by
    by_cases hrs : r ≤ s
    · exact h.visited hm h1 hrs (mem_comp.1 hr).1
    · exact ht.min r (by omega) hrt (mem_comp.1 hr).1
  refine ht.notMem (h.mem_of_mem_comp hm hQ hrW ?_)
  rw [comp_eq_of_mem hr]
  exact self_mem_comp ht.mem

/-- The new cluster is disjoint from the previous clusters. -/
theorem Disc.disjoint_comp (hm : 1 ≤ m) (hQ : ∀ r, Q r → IsGood m D (x r)) {k s t : ℕ}
    {W : Finset (Profile N)} (h : Disc m D x Q k s W) (ht : IsNext m D x s W t) {v : Profile N}
    (hv : v ∈ comp m D (x t)) : v ∉ W := fun hvW ↦ by
  refine ht.notMem (h.mem_of_mem_comp hm hQ hvW ?_)
  rw [comp_eq_of_mem hv]
  exact self_mem_comp ht.mem

/-- If the path starts outside of `Π_N` and moves to neighbours, then its distance from the designated vertices is
at least `m - 1` when a new cluster is discovered. -/
theorem Disc.le_hammingDist (hm : 1 ≤ m) (hQ : ∀ r, Q r → IsGood m D (x r)) (h0 : x 0 ∉ nearSet m D)
    (hx : ∀ r, Adj (x r) (x (r + 1))) {k s t : ℕ} {W : Finset (Profile N)} (h : Disc m D x Q k s W)
    (ht : IsNext m D x s W t) {d : Profile N} (hd : d ∈ D) : m - 1 ≤ hammingDist (x t) d := by
  by_contra hlt
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by have := ht.lt; omega⟩
  have h1 := (hx r).le_hammingDist d
  have h2 : hammingDist (x r) d ≤ m - 1 := by omega
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact h0 (mem_nearSet.2 ⟨d, hd, h2⟩)
  · refine h.notMem_cluster hm hQ ht hr (Nat.lt_succ_self r) (mem_comp_of_dist_le hd ?_ h2)
    refine mem_comp.2 ⟨subset_nearSet m D hd, ?_⟩
    exact (nearConn_of_mem hd (by omega)).symm

/-- If the path visits all vertices infinitely often, if all clusters are good and if there are more than `q m`
designated vertices, then at least `q` clusters are discovered. -/
theorem exists_disc (hm : 1 ≤ m) (hx : ∀ z, ∀ t, ∃ r > t, x r = z) (hgood : ∀ u ∈ nearSet m D, IsGood m D u)
    {q : ℕ} (hq : q * m < #D) :
    ∀ k ≤ q, ∃ t W, Disc m D x (fun r ↦ x r ∈ nearSet m D ∧ IsGood m D (x r)) k t W := by
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨0, ∅, .zero⟩
  | succ k ih =>
    intro hk
    obtain ⟨s, W, h⟩ := ih (by omega)
    have h1 := h.card_inter_le hm fun r hr ↦ hr.2
    obtain ⟨d, hd, hdW⟩ : ∃ d ∈ D, d ∉ W := by
      by_contra hcon
      push Not at hcon
      rw [inter_eq_left.2 hcon] at h1
      have : k * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
      omega
    obtain ⟨r, hr, hrd⟩ := hx d s
    obtain ⟨t, ht⟩ := exists_isNext (m := m) (D := D) (x := x) (s := s) (W := W)
      ⟨r, hr, by rw [hrd]; exact subset_nearSet m D hd, by rwa [hrd]⟩
    exact ⟨t, _, h.succ ht ⟨ht.mem, hgood _ ht.mem⟩⟩

/-- A version of `Disc.imp` in which the clusters that are discovered are known to be subsets of `W`. -/
theorem Disc.imp_of_subset {k t : ℕ} {W : Finset (Profile N)} (h : Disc m D x Q k t W)
    (hQ : ∀ r ≤ t, x r ∈ nearSet m D → clusterOf m D (x r) ⊆ W → Q r → Q' r) : Disc m D x Q' k t W := by
  induction h with
  | zero => exact .zero
  | succ h ht hQt ih =>
    have := ht.lt
    refine .succ (ih fun r hr hmem hsub ↦ hQ r (by omega) hmem (hsub.trans subset_union_left)) ht ?_
    exact hQ _ le_rfl ht.mem subset_union_right hQt

/-- The distance of two vertices that are visited by a nearest neighbour path. -/
theorem hammingDist_path_le (hx : ∀ r, Adj (x r) (x (r + 1))) (t j : ℕ) : hammingDist (x t) (x (t + j)) ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := (hx (t + j)).hammingDist_le (x t)
    rw [hammingDist_comm _ (x t), hammingDist_comm _ (x t)] at h1
    rw [← add_assoc]
    omega

theorem Disc.exists_of_le {k t : ℕ} {W : Finset (Profile N)} (h : Disc m D x Q k t W) {j : ℕ} (hj : j ≤ k) :
    ∃ s W', Disc m D x Q j s W' := by
  induction h with
  | zero => exact ⟨0, ∅, by rw [Nat.le_zero.1 hj]; exact .zero⟩
  | succ h ht hQt ih =>
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · exact ih hj
    · exact ⟨_, _, h.succ ht hQt⟩

/-- The cluster number `k + 1` is discovered at time `t`, and the condition `Q` holds at the times at which the first
`k` clusters are discovered. -/
def Arrives (m : ℕ) (D : Finset (Profile N)) (x : ℕ → Profile N) (Q : ℕ → Prop) (k t : ℕ) : Prop :=
  ∃ s W, Disc m D x Q k s W ∧ IsNext m D x s W t

theorem Arrives.unique {k t t' : ℕ} (h : Arrives m D x Q k t) (h' : Arrives m D x Q' k t') : t = t' := by
  obtain ⟨s, W, h1, h2⟩ := h
  obtain ⟨s', W', h1', h2'⟩ := h'
  obtain ⟨rfl, rfl⟩ := h1.unique h1'
  exact h2.unique h2'

theorem Arrives.congr {k t : ℕ} (h : Arrives m D x Q k t) (hx : ∀ r ≤ t, x r = x' r)
    (hQ : ∀ r < t, Q r → Q' r) : Arrives m D x' Q' k t := by
  obtain ⟨s, W, h1, h2⟩ := h
  have := h2.lt
  exact ⟨s, W, h1.congr (fun r hr ↦ hx r (by omega)) fun r hr ↦ hQ r (by omega), h2.congr hx⟩

theorem Arrives.pos {k t : ℕ} (h : Arrives m D x Q k t) : 0 < t := by
  obtain ⟨s, W, _, h2⟩ := h
  exact (Nat.zero_le s).trans_lt h2.lt

theorem Arrives.mem {k t : ℕ} (h : Arrives m D x Q k t) : x t ∈ nearSet m D := by
  obtain ⟨s, W, _, h2⟩ := h
  exact h2.mem

/-- If the first `k` clusters are good and if the path starts outside of `Π_N`, then it does not visit the new cluster
before its discovery. -/
theorem Arrives.notMem_comp (hm : 1 ≤ m) (hQ : ∀ r, Q r → IsGood m D (x r)) (h0 : x 0 ∉ nearSet m D) {k t : ℕ}
    (h : Arrives m D x Q k t) {r : ℕ} (hrt : r < t) : x r ∉ comp m D (x t) := by
  obtain ⟨s, W, h1, h2⟩ := h
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact fun hr ↦ h0 (mem_comp.1 hr).1
  · exact h1.notMem_cluster hm hQ h2 hr hrt

theorem Arrives.le_hammingDist (hm : 1 ≤ m) (hQ : ∀ r, Q r → IsGood m D (x r)) (h0 : x 0 ∉ nearSet m D)
    (hx : ∀ r, Adj (x r) (x (r + 1))) {k t : ℕ} (h : Arrives m D x Q k t) {d : Profile N} (hd : d ∈ D) :
    m - 1 ≤ hammingDist (x t) d := by
  obtain ⟨s, W, h1, h2⟩ := h
  exact h1.le_hammingDist hm hQ h0 hx h2 hd

theorem exists_disc_succ_iff {k : ℕ} :
    (∃ t W, Disc m D x Q (k + 1) t W) ↔ ∃ t, Arrives m D x Q k t ∧ Q t := by
  constructor
  · rintro ⟨t, W, h⟩
    cases h with
    | succ h ht hQ => exact ⟨t, ⟨_, _, h, ht⟩, hQ⟩
  · rintro ⟨t, ⟨s, W, h, ht⟩, hQ⟩
    exact ⟨t, _, h.succ ht hQ⟩

end RandomGames
