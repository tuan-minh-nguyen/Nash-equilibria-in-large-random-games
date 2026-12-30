module

public import RandomGames.Cluster.Designated

/-! # Changing the orientations along a shortest path to an equilibrium

This is the deterministic part of the proof of Lemma 3.6. Let `x₁` be a vertex of `Π_N`, and suppose that all
designated vertices in the component of `x₁` are PNEs, and that the distance of `x₁` from the set `𝒟` is `m - 1`.
The edges of a shortest path from `x₁` to a designated vertex `v` are oriented towards `v`, and the orientations of
the other edges are kept. Then the set `𝒟` and the set of the PNEs in `𝒟` do not change.

* `IsGeodesic y i ℓ u v`: `y 0, …, y ℓ` is a shortest path from `u` to `v`.
* `toward v`: all edges are oriented towards `v`.
* `reorient y i ℓ v o`: the orientations after the change.
* `designated_reorient`, `isPNE_reorient_iff`: the set `𝒟` and the PNEs in `𝒟` do not change.
-/

@[expose] public section

open Finset
open scoped Classical

namespace RandomGames

variable {N : ℕ} {m : ℕ}

/-- `y 0, …, y ℓ` is a shortest path from `u` to `v`. The coordinate `i j` is changed in the step from `y j` to
`y (j + 1)`. -/
structure IsGeodesic (y : ℕ → Profile N) (i : ℕ → Fin N) (ℓ : ℕ) (u v : Profile N) : Prop where
  zero : y 0 = u
  last : y ℓ = v
  ne : ∀ j < ℓ, y j (i j) ≠ v (i j)
  succ : ∀ j < ℓ, y (j + 1) = (y j).flip (i j)

theorem exists_isGeodesic (hN : 1 ≤ N) (u v : Profile N) :
    ∃ y i, IsGeodesic y i (hammingDist u v) u v := by
  induction hd : hammingDist u v generalizing u with
  | zero =>
    refine ⟨fun _ ↦ u, fun _ ↦ ⟨0, hN⟩, rfl, hammingDist_eq_zero.1 hd, fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;> omega
  | succ k ih =>
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (show u ≠ v by rintro rfl; simp at hd)
    have h1 := hammingDist_flip_of_ne hi₀
    obtain ⟨y, i, h⟩ := ih (u.flip i₀) (by omega)
    refine ⟨fun j ↦ if j = 0 then u else y (j - 1), fun j ↦ if j = 0 then i₀ else i (j - 1), rfl, ?_, ?_, ?_⟩
    · simpa using h.last
    · intro j hj
      rcases j with _ | j
      · simpa using hi₀
      · simpa using h.ne j (by omega)
    · intro j hj
      rcases j with _ | j
      · simpa using h.zero
      · simpa using h.succ j (by omega)

namespace IsGeodesic

variable {y : ℕ → Profile N} {i : ℕ → Fin N} {ℓ : ℕ} {u v : Profile N}

theorem hammingDist_add (h : IsGeodesic y i ℓ u v) {j : ℕ} (hj : j ≤ ℓ) : hammingDist (y j) v + j = ℓ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction k generalizing j with
  | zero => rw [add_zero] at h ⊢; rw [h.last, hammingDist_self, zero_add]
  | succ k ih =>
    have h1 := hammingDist_flip_of_ne (h.ne j (by omega))
    rw [← h.succ j (by omega)] at h1
    have h2 := ih (j := j + 1) (by rwa [show j + 1 + k = j + (k + 1) by ring])
    omega

theorem hammingDist_le (h : IsGeodesic y i ℓ u v) {j : ℕ} (hj : j ≤ ℓ) : hammingDist u (y j) ≤ j := by
  induction j with
  | zero => rw [h.zero, hammingDist_self]
  | succ j ih =>
    have h1 := (adj_flip (y j) (i j)).hammingDist_le u
    rw [← h.succ j (by omega), hammingDist_comm _ u, hammingDist_comm _ u] at h1
    have := ih (by omega)
    omega

end IsGeodesic

/-- All edges are oriented towards `v`. -/
def toward (v : Profile N) : Orientation N := fun e ↦ sgn (!v e.1.2)

theorem out_toward_iff {v z : Profile N} {i : Fin N} : Out (toward v) z i ↔ z i ≠ v i := by
  have h1 : toward v (edge z i) = sgn (!v i) := rfl
  rw [Out, h1]
  cases z i <;> cases v i <;> simp [sgn]

/-- The edges of the path `y 0, …, y ℓ`. -/
noncomputable def geodesicEdges (y : ℕ → Profile N) (i : ℕ → Fin N) (ℓ : ℕ) : Finset (Edge N) :=
  (range ℓ).image fun j ↦ edge (y j) (i j)

/-- The edges of the path `y 0, …, y ℓ` are oriented towards `v`, and the orientations of the other edges are those
of `o`. -/
noncomputable def reorient (y : ℕ → Profile N) (i : ℕ → Fin N) (ℓ : ℕ) (v : Profile N) (o : Orientation N) :
    Orientation N := (geodesicEdges y i ℓ).piecewise (toward v) o

section Reorient

variable {y : ℕ → Profile N} {i : ℕ → Fin N} {ℓ : ℕ} {u v : Profile N} {o : Orientation N}

theorem reorient_of_notMem {z : Profile N} {j : Fin N} (h : edge z j ∉ geodesicEdges y i ℓ) :
    reorient y i ℓ v o (edge z j) = o (edge z j) := piecewise_eq_of_notMem _ _ _ h

theorem out_reorient_of_mem {z : Profile N} {j : Fin N} (h : edge z j ∈ geodesicEdges y i ℓ) :
    Out (reorient y i ℓ v o) z j ↔ z j ≠ v j := by
  rw [← out_toward_iff, Out, Out, reorient, piecewise_eq_of_mem _ _ _ h]

/-- The vertices that are incident to an edge of the path. -/
theorem IsGeodesic.exists_of_edge_mem (hy : IsGeodesic y i ℓ u v) {z : Profile N} {j : Fin N}
    (h : edge z j ∈ geodesicEdges y i ℓ) : (∃ k < ℓ, z = y k) ∨ ∃ k ≤ ℓ, z = y k := by
  obtain ⟨k, hk, hkz⟩ := mem_image.1 h
  rw [mem_range] at hk
  rcases edge_eq_iff.1 hkz with ⟨rfl, hz | hz⟩
  · exact .inl ⟨k, hk, hz⟩
  · exact .inr ⟨k + 1, hk, by rw [hy.succ k hk, hz]⟩

theorem IsGeodesic.arc_reorient (hy : IsGeodesic y i ℓ u v) {j : ℕ} (hj : j < ℓ) :
    Arc (reorient y i ℓ v o) (y j) (y (j + 1)) := by
  rw [hy.succ j hj, arc_flip_iff, out_reorient_of_mem (mem_image_of_mem _ (mem_range.2 hj))]
  exact hy.ne j hj

theorem IsGeodesic.acc_reorient (hy : IsGeodesic y i ℓ u v) {j : ℕ} (hj : j ≤ ℓ) :
    Acc (reorient y i ℓ v o) (y j) v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h : ∀ n ≤ k, Acc (reorient y i (j + k) v o) (y j) (y (j + n)) := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ .refl _ _
    | succ n ih => exact fun hn ↦ (ih (by omega)).trans (hy.arc_reorient (by omega)).acc
  have h1 := h k le_rfl
  rwa [hy.last] at h1

/-- If `v` is a PNE, then the set of the edges that are oriented away from `z` does not change if `z` is not one of the
vertices `y 0, …, y (ℓ - 1)`. -/
theorem IsGeodesic.out_reorient_iff (hy : IsGeodesic y i ℓ u v) (hv : IsPNE o v) {z : Profile N}
    (hz : ∀ j < ℓ, z ≠ y j) (k : Fin N) : Out (reorient y i ℓ v o) z k ↔ Out o z k := by
  by_cases h : edge z k ∈ geodesicEdges y i ℓ
  · have h1 : z = v := by
      rcases hy.exists_of_edge_mem h with ⟨j, hj, hzj⟩ | ⟨j, hj, hzj⟩
      · exact absurd hzj (hz j hj)
      · rcases hj.lt_or_eq with hj | rfl
        · exact absurd hzj (hz j hj)
        · rw [hzj, hy.last]
    rw [out_reorient_of_mem h, h1]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hv k)⟩
  · rw [Out, reorient_of_notMem h, Out]

theorem IsGeodesic.isPNE_reorient (hy : IsGeodesic y i ℓ u v) (hv : IsPNE o v) :
    IsPNE (reorient y i ℓ v o) v := fun k ↦ by
  rw [hy.out_reorient_iff hv fun j hj h ↦ ?_]
  · exact hv k
  · have := hy.hammingDist_add hj.le
    rw [← h, hammingDist_self] at this
    omega

variable {des : Finset (Profile N) → Profile N}

/-- The vertices of the path belong to the component of `x₁`. -/
theorem IsGeodesic.mem_comp (hy : IsGeodesic y i (m - 1) u v) {D : Finset (Profile N)} (hv : v ∈ D)
    {j : ℕ} (hj : j ≤ m - 1) : y j ∈ comp m D u := by
  have h1 := hy.hammingDist_add (Nat.zero_le _)
  rw [hy.zero] at h1
  have h2 : v ∈ comp m D u := RandomGames.mem_comp.2 ⟨subset_nearSet m D hv, (nearConn_of_mem hv (by omega)).symm⟩
  have := hy.hammingDist_add hj
  exact mem_comp_of_dist_le hv h2 (by omega)

theorem IsGeodesic.mem_comp_of_edge_mem (hy : IsGeodesic y i (m - 1) u v) {D : Finset (Profile N)} (hv : v ∈ D)
    {z : Profile N} {j : Fin N} (h : edge z j ∈ geodesicEdges y i (m - 1)) : z ∈ comp m D u := by
  rcases hy.exists_of_edge_mem h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact hy.mem_comp hv hk.le
  · exact hy.mem_comp hv hk

variable (hdes : ∀ U, U.Nonempty → des U ∈ U) (hy : IsGeodesic y i (m - 1) u v)
  (hv : v ∈ designated m des o) (hfar : ∀ d ∈ designated m des o, m - 1 ≤ hammingDist u d)
  (hpne : ∀ d ∈ designated m des o, d ∈ comp m (designated m des o) u → IsPNE o d)

include hy hfar in
/-- The vertices `y 0, …, y (m - 2)` are not designated vertices. -/
theorem ne_of_mem_designated {d : Profile N} (hd : d ∈ designated m des o) {j : ℕ} (hj : j < m - 1) : d ≠ y j := by
  rintro rfl
  have h1 := hfar _ hd
  have h2 := hy.hammingDist_le hj.le
  omega

include hdes hy hv hfar hpne in
/-- The orientations along the path to a designated vertex do not affect the set `𝒟`. -/
theorem designated_reorient :
    designated m des (reorient y i (m - 1) v o) = designated m des o := by
  have hvp : IsPNE o v := by
    have := hy.mem_comp hv le_rfl
    rw [hy.last] at this
    exact hpne v hv this
  -- the vertices `y 0, …, y (m - 2)` do not belong to small absorbing sets
  have h1 : ∀ U, IsAbs o U → #U ≤ m → ∀ z ∈ U, ∀ j < m - 1, z ≠ y j := by
    rintro U hU hUm z hz j hj rfl
    have hdU := hdes U hU.nonempty
    have hd : des U ∈ designated m des o := mem_designated.2 ⟨U, hU, hUm, rfl⟩
    have h2 : hammingDist (y j) (des U) ≤ m - 1 := by
      rcases hU with ⟨w, _, rfl⟩ | hT
      · rw [mem_singleton.1 hz, mem_singleton.1 hdU, hammingDist_self]
        exact Nat.zero_le _
      · have := hT.hammingDist_add_two_le hz hdU
        omega
    have h3 : des U ∈ comp m (designated m des o) u := by
      rw [← comp_eq_of_mem (hy.mem_comp hv hj.le)]
      exact mem_comp.2 ⟨subset_nearSet m _ hd, (nearConn_of_mem hd h2).symm⟩
    have h4 := hU.eq_singleton hdU (hpne _ hd h3)
    rw [h4, mem_singleton] at hz
    exact ne_of_mem_designated hy hfar hd hj hz.symm
  have h2 : ∀ U, IsAbs (reorient y i (m - 1) v o) U → ∀ z ∈ U, ∀ j < m - 1, z ≠ y j := by
    rintro U hU z hz j hj rfl
    have h3 : v ∈ U := (hU.mem_iff hz).2 (hy.acc_reorient hj.le)
    have h4 := hU.eq_singleton h3 (hy.isPNE_reorient hvp)
    rw [h4, mem_singleton] at hz
    have h5 := hy.hammingDist_add hj.le
    rw [hz, hammingDist_self] at h5
    omega
  ext d
  rw [mem_designated, mem_designated]
  constructor
  · rintro ⟨U, hU, hUm, rfl⟩
    exact ⟨U, hU.congr fun z hz k ↦ hy.out_reorient_iff hvp (h2 U hU z hz) k, hUm, rfl⟩
  · rintro ⟨U, hU, hUm, rfl⟩
    exact ⟨U, hU.congr fun z hz k ↦ (hy.out_reorient_iff hvp (h1 U hU hUm z hz) k).symm, hUm, rfl⟩

include hy hv hfar hpne in
/-- A designated vertex is a PNE after the change if and only if it was a PNE before. -/
theorem isPNE_reorient_iff {d : Profile N} (hd : d ∈ designated m des o) :
    IsPNE (reorient y i (m - 1) v o) d ↔ IsPNE o d := by
  have hvp : IsPNE o v := by
    have := hy.mem_comp hv le_rfl
    rw [hy.last] at this
    exact hpne v hv this
  exact forall_congr' fun k ↦ not_congr
    (hy.out_reorient_iff hvp (fun j hj ↦ ne_of_mem_designated hy hfar hd hj) k)

end Reorient

end RandomGames
