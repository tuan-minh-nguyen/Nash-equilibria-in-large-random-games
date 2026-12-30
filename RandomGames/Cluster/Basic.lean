module

public import RandomGames.Cube.Basic

/-! # Clusters of designated vertices

Let `D` be a set of vertices, the designated vertices of Section 3.2, and let `m = m_β`.

* `nearSet m D`: the set `Π_N` of the vertices whose distance from `D` is at most `m - 1`.
* `comp m D u`: the connected component `V(u)` of `Π_N` that contains `u`.
* `Closer u x y`: the order `x ≪_u y`.
* `designatedOf m D u`: the set `𝒟^(u)` in (3.1), the first `min (j, m)` designated vertices in `V(u)`.
* `clusterOf m D u`: the cluster `𝒞(u)` in (3.2).
* `IsGood m D u`: the cluster of `u` is good (Definition 3.2).
* `IsGood.inter_comp`, `IsGood.clusterOf_eq`: a good cluster is a connected component of `Π_N`, and it contains
  at most `m` designated vertices.
* `isGood_of_sparse`: if each ball of radius `4 m ^ 2` contains at most `m` designated vertices, then all
  clusters are good.
-/

@[expose] public section

open Finset
open scoped Classical

namespace RandomGames

variable {N : ℕ}

/-- A path from a set to its complement contains a step from the set to its complement. -/
theorem exists_step_of_mem_of_notMem {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) {S : α → Prop} (ha : S a) (hb : ¬S b) :
    ∃ x y, Relation.ReflTransGen R a x ∧ R x y ∧ S x ∧ ¬S y := by
  induction h with
  | refl => exact absurd ha hb
  | @tail x y hax hxy ih =>
    by_cases hx : S x
    · exact ⟨x, y, hax, hxy, hx, hb⟩
    · exact ih hx

/-- A vertex on a shortest path. -/
theorem exists_between (u v : Profile N) (k : ℕ) (hk : k ≤ hammingDist u v) :
    ∃ w : Profile N, hammingDist u w = k ∧ hammingDist w v + k = hammingDist u v := by
  induction k with
  | zero => exact ⟨u, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨w, h1, h2⟩ := ih (by omega)
    have hne : w ≠ v := by
      rintro rfl
      simp at h2
      omega
    obtain ⟨i, hi⟩ := exists_flip_closer hne
    refine ⟨w.flip i, ?_, by omega⟩
    have h3 := hammingDist_triangle u (w.flip i) v
    have h4 := (adj_flip w i).hammingDist_le u
    rw [hammingDist_comm _ u, hammingDist_comm _ u] at h4
    omega

/-- The set `Π_N` of the vertices whose distance from `D` is at most `m - 1`. -/
noncomputable def nearSet (m : ℕ) (D : Finset (Profile N)) : Finset (Profile N) :=
  univ.filter fun u ↦ ∃ d ∈ D, hammingDist u d ≤ m - 1

@[simp] theorem mem_nearSet {m : ℕ} {D : Finset (Profile N)} {u : Profile N} :
    u ∈ nearSet m D ↔ ∃ d ∈ D, hammingDist u d ≤ m - 1 := by simp [nearSet]

theorem subset_nearSet (m : ℕ) (D : Finset (Profile N)) : D ⊆ nearSet m D := fun d hd ↦
  mem_nearSet.2 ⟨d, hd, by simp⟩

/-- Two neighbours in `Π_N`. -/
def NearAdj (m : ℕ) (D : Finset (Profile N)) (u v : Profile N) : Prop :=
  Adj u v ∧ u ∈ nearSet m D ∧ v ∈ nearSet m D

theorem NearAdj.symm {m : ℕ} {D : Finset (Profile N)} {u v : Profile N} (h : NearAdj m D u v) :
    NearAdj m D v u := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- `u` and `v` are connected by a path in `Π_N`. -/
def NearConn (m : ℕ) (D : Finset (Profile N)) (u v : Profile N) : Prop :=
  Relation.ReflTransGen (NearAdj m D) u v

theorem NearConn.trans {m : ℕ} {D : Finset (Profile N)} {u v w : Profile N} (h : NearConn m D u v)
    (h' : NearConn m D v w) : NearConn m D u w := Relation.ReflTransGen.trans h h'

theorem NearConn.symm {m : ℕ} {D : Finset (Profile N)} {u v : Profile N} (h : NearConn m D u v) :
    NearConn m D v u := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact Relation.ReflTransGen.head h.symm ih

/-- The connected component `V(u)` of `Π_N` that contains `u`. -/
noncomputable def comp (m : ℕ) (D : Finset (Profile N)) (u : Profile N) : Finset (Profile N) :=
  (nearSet m D).filter (NearConn m D u)

theorem mem_comp {m : ℕ} {D : Finset (Profile N)} {u v : Profile N} :
    v ∈ comp m D u ↔ v ∈ nearSet m D ∧ NearConn m D u v := by simp only [comp, mem_filter]

theorem self_mem_comp {m : ℕ} {D : Finset (Profile N)} {u : Profile N} (h : u ∈ nearSet m D) :
    u ∈ comp m D u := mem_comp.2 ⟨h, .refl⟩

theorem comp_eq_of_mem {m : ℕ} {D : Finset (Profile N)} {u v : Profile N} (h : v ∈ comp m D u) :
    comp m D v = comp m D u := by
  have h1 := (mem_comp.1 h).2
  ext w
  rw [mem_comp, mem_comp]
  exact and_congr_right fun _ ↦ ⟨h1.trans, h1.symm.trans⟩

/-- The ball of radius `m - 1` around a designated vertex is connected in `Π_N`. -/
theorem nearConn_of_mem {m : ℕ} {D : Finset (Profile N)} {d v : Profile N} (hd : d ∈ D)
    (h : hammingDist v d ≤ m - 1) : NearConn m D d v := by
  induction hk : hammingDist v d generalizing v with
  | zero => rw [hammingDist_eq_zero.1 hk]; exact .refl
  | succ k ih =>
    obtain ⟨i, hi⟩ := exists_flip_closer (u := v) (v := d) (by rintro rfl; simp at hk)
    refine (ih (v := v.flip i) (by omega) (by omega)).tail ⟨(adj_flip v i).symm, ?_, ?_⟩
    · exact mem_nearSet.2 ⟨d, hd, by omega⟩
    · exact mem_nearSet.2 ⟨d, hd, h⟩

/-- Two designated vertices with a distance of less than `2 m` are connected in `Π_N`. -/
theorem nearConn_of_lt {m : ℕ} (hm : 1 ≤ m) {D : Finset (Profile N)} {d d' : Profile N} (hd : d ∈ D)
    (hd' : d' ∈ D) (h : hammingDist d d' < 2 * m) : NearConn m D d d' := by
  by_cases h1 : hammingDist d d' ≤ m - 1
  · exact nearConn_of_mem hd (by rwa [hammingDist_comm])
  · obtain ⟨w, hw1, hw2⟩ := exists_between d d' (m - 1) (by omega)
    have h2 : NearConn m D d w := nearConn_of_mem hd (by rw [hammingDist_comm]; omega)
    have hw : w ∈ nearSet m D := mem_nearSet.2 ⟨d, hd, by rw [hammingDist_comm]; omega⟩
    by_cases h3 : hammingDist w d' ≤ m - 1
    · exact h2.trans (nearConn_of_mem hd' h3).symm
    · obtain ⟨i, hi⟩ := exists_flip_closer (u := w) (v := d') (by rintro rfl; simp at h3)
      have h4 : hammingDist (w.flip i) d' ≤ m - 1 := by omega
      refine h2.trans (.trans (.single ⟨adj_flip w i, hw, mem_nearSet.2 ⟨d', hd', h4⟩⟩) ?_)
      exact (nearConn_of_mem hd' h4).symm

/-- The ball of radius `m - 1` around a designated vertex of `V(u)` is a subset of `V(u)`. -/
theorem mem_comp_of_dist_le {m : ℕ} {D : Finset (Profile N)} {u d v : Profile N} (hd : d ∈ D)
    (hdu : d ∈ comp m D u) (h : hammingDist v d ≤ m - 1) : v ∈ comp m D u :=
  mem_comp.2 ⟨mem_nearSet.2 ⟨d, hd, h⟩, (mem_comp.1 hdu).2.trans (nearConn_of_mem hd h)⟩

theorem mem_comp_of_lt {m : ℕ} (hm : 1 ≤ m) {D : Finset (Profile N)} {u d d' : Profile N} (hd : d ∈ D)
    (hdu : d ∈ comp m D u) (hd' : d' ∈ D) (h : hammingDist d d' < 2 * m) : d' ∈ comp m D u :=
  mem_comp.2 ⟨subset_nearSet m D hd', (mem_comp.1 hdu).2.trans (nearConn_of_lt hm hd hd' h)⟩

/-- Each vertex of `V(u)` has a distance of at most `m - 1` from a designated vertex of `V(u)`. -/
theorem exists_designated_of_mem_comp {m : ℕ} {D : Finset (Profile N)} {u v : Profile N}
    (h : v ∈ comp m D u) : ∃ d ∈ D ∩ comp m D u, hammingDist v d ≤ m - 1 := by
  obtain ⟨d, hd, hvd⟩ := mem_nearSet.1 (mem_comp.1 h).1
  refine ⟨d, mem_inter.2 ⟨hd, mem_comp.2 ⟨subset_nearSet m D hd, ?_⟩⟩, hvd⟩
  exact (mem_comp.1 h).2.trans (nearConn_of_mem hd hvd).symm

/-! ### The order `≪_u` and the clusters -/

/-- `x` precedes `y` in the lexicographic order. -/
def LexLt (x y : Profile N) : Prop := ∃ j, x j = false ∧ y j = true ∧ ∀ i < j, x i = y i

theorem lexLt_iff {x y : Profile N} : LexLt x y ↔ toLex x < toLex y := by
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨j, h3, by simp [h1, h2]⟩
  · rintro ⟨j, h1, h2⟩
    refine ⟨j, ?_, ?_, h1⟩ <;> revert h2 <;> cases hx : x j <;> cases hy : y j <;> simp [hx, hy]

/-- The order `x ≪_u y`: `x` is closer to `u` than `y`, or the distances are equal and `x` precedes `y` in the
lexicographic order. -/
def Closer (u x y : Profile N) : Prop :=
  hammingDist x u < hammingDist y u ∨ hammingDist x u = hammingDist y u ∧ LexLt x y

/-- The linear order that defines `≪_u`. -/
def closerKey (u x : Profile N) : ℕ ×ₗ Lex (Fin N → Bool) := toLex (hammingDist x u, toLex x)

theorem closer_iff {u x y : Profile N} : Closer u x y ↔ closerKey u x < closerKey u y := by
  rw [closerKey, closerKey, Prod.Lex.toLex_lt_toLex, Closer, lexLt_iff]

theorem closerKey_injective (u : Profile N) : Function.Injective (closerKey u) := fun x y h ↦ by
  have h' : hammingDist x u = hammingDist y u ∧ x = y := by simpa [closerKey] using h
  exact h'.2

theorem Closer.dist_le {u x y : Profile N} (h : Closer u x y) : hammingDist x u ≤ hammingDist y u := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

/-- The set `𝒟^(u)` in (3.1): the first `min (j, m)` of the `j` designated vertices in `V(u)`, in the ascending
order for `≪_u`. -/
noncomputable def designatedOf (m : ℕ) (D : Finset (Profile N)) (u : Profile N) : Finset (Profile N) :=
  (D ∩ comp m D u).filter fun d ↦ #((D ∩ comp m D u).filter fun d' ↦ Closer u d' d) < m

/-- The cluster `𝒞(u)` in (3.2). -/
noncomputable def clusterOf (m : ℕ) (D : Finset (Profile N)) (u : Profile N) : Finset (Profile N) :=
  univ.filter fun v ↦ ∃ d ∈ designatedOf m D u, hammingDist v d ≤ m - 1

/-- Definition 3.2: the cluster of `u` is good if the distance of `𝒟^(u)` from the other designated vertices is
at least `2 m`. -/
def IsGood (m : ℕ) (D : Finset (Profile N)) (u : Profile N) : Prop :=
  ∀ d ∈ designatedOf m D u, ∀ d' ∈ D \ designatedOf m D u, 2 * m ≤ hammingDist d d'

theorem mem_clusterOf {m : ℕ} {D : Finset (Profile N)} {u v : Profile N} :
    v ∈ clusterOf m D u ↔ ∃ d ∈ designatedOf m D u, hammingDist v d ≤ m - 1 := by simp [clusterOf]

theorem designatedOf_subset (m : ℕ) (D : Finset (Profile N)) (u : Profile N) :
    designatedOf m D u ⊆ D ∩ comp m D u := filter_subset _ _

/-- The set `𝒟^(u)` has at most `m` elements. -/
theorem card_designatedOf_le (m : ℕ) (D : Finset (Profile N)) (u : Profile N) :
    #(designatedOf m D u) ≤ m := by
  set S := D ∩ comp m D u with hS
  have h : Set.InjOn (fun d ↦ #(S.filter fun d' ↦ Closer u d' d)) (designatedOf m D u) := by
    -- the rank is strictly increasing
    have key : ∀ d ∈ S, ∀ e, closerKey u d < closerKey u e →
        #(S.filter fun d' ↦ Closer u d' d) < #(S.filter fun d' ↦ Closer u d' e) := by
      intro d hd e hde
      refine card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · rw [mem_filter, closer_iff] at hx ⊢
        exact ⟨hx.1, hx.2.trans hde⟩
      · have h1 := hsub (mem_filter.2 ⟨hd, closer_iff.2 hde⟩)
        rw [mem_filter, closer_iff] at h1
        exact lt_irrefl _ h1.2
    intro d hd e he hde
    have hd' := (mem_filter.1 hd).1
    have he' := (mem_filter.1 he).1
    rcases lt_trichotomy (closerKey u d) (closerKey u e) with h1 | h1 | h1
    · exact absurd hde (key d hd' e h1).ne
    · exact closerKey_injective u h1
    · exact absurd hde (key e he' d h1).ne'
  have h2 := card_le_card_of_injOn (t := range m) _ (fun d hd ↦ ?_) h
  · rwa [card_range] at h2
  · exact mem_range.2 (mem_filter.1 hd).2

/-- A vertex `u` of `Π_N` belongs to its cluster, and the designated vertex in `V(u)` that is closest to `u`
belongs to `𝒟^(u)`. -/
theorem self_mem_clusterOf {m : ℕ} (hm : 1 ≤ m) {D : Finset (Profile N)} {u : Profile N}
    (h : u ∈ nearSet m D) : u ∈ clusterOf m D u := by
  obtain ⟨d₀, hd₀, hud₀⟩ := exists_designated_of_mem_comp (self_mem_comp h)
  obtain ⟨d, hd, hmin⟩ := exists_min_image (D ∩ comp m D u) (closerKey u) ⟨d₀, hd₀⟩
  refine mem_clusterOf.2 ⟨d, mem_filter.2 ⟨hd, ?_⟩, ?_⟩
  · rw [card_eq_zero.2]
    · omega
    · rw [filter_eq_empty_iff]
      intro d' hd' hc
      exact absurd (closer_iff.1 hc) (not_lt.2 (hmin d' hd'))
  · by_cases hc : d = d₀
    · rwa [hc]
    · have h1 : Closer u d d₀ :=
        closer_iff.2 (lt_of_le_of_ne (hmin d₀ hd₀) fun e ↦ hc (closerKey_injective u e))
      have h2 := h1.dist_le
      rw [hammingDist_comm d, hammingDist_comm d₀] at h2
      omega

theorem designatedOf_nonempty {m : ℕ} (hm : 1 ≤ m) {D : Finset (Profile N)} {u : Profile N}
    (h : u ∈ nearSet m D) : (designatedOf m D u).Nonempty := by
  obtain ⟨d, hd, -⟩ := mem_clusterOf.1 (self_mem_clusterOf hm h)
  exact ⟨d, hd⟩

theorem clusterOf_subset_comp (m : ℕ) (D : Finset (Profile N)) (u : Profile N) :
    clusterOf m D u ⊆ comp m D u := fun v hv ↦ by
  obtain ⟨d, hd, hvd⟩ := mem_clusterOf.1 hv
  have h := mem_inter.1 (designatedOf_subset m D u hd)
  exact mem_comp_of_dist_le h.1 h.2 hvd

/-- A good cluster contains all designated vertices of the component `V(u)`. -/
theorem IsGood.inter_comp {m : ℕ} (hm : 1 ≤ m) {D : Finset (Profile N)} {u : Profile N}
    (hu : u ∈ nearSet m D) (h : IsGood m D u) : D ∩ comp m D u = designatedOf m D u := by
  refine (designatedOf_subset m D u).antisymm' fun d' hd' ↦ ?_
  by_contra hcon
  obtain ⟨d₀, hd₀⟩ := designatedOf_nonempty hm hu
  have h1 := mem_inter.1 hd'
  have h2 := mem_inter.1 (designatedOf_subset m D u hd₀)
  have hfar : ∀ d ∈ designatedOf m D u, 2 * m ≤ hammingDist d d' := fun d hd ↦
    h d hd d' (Finset.mem_sdiff.2 ⟨h1.1, hcon⟩)
  have hconn : NearConn m D d₀ d' := (mem_comp.1 h2.2).2.symm.trans (mem_comp.1 h1.2).2
  obtain ⟨x, y, -, hxy, ⟨d, hd, hxd⟩, hy⟩ := exists_step_of_mem_of_notMem hconn
    (S := fun v ↦ ∃ d ∈ designatedOf m D u, hammingDist v d ≤ m - 1) ⟨d₀, hd₀, by simp⟩ fun ⟨d, hd, hdd⟩ ↦ by
      have := hfar d hd
      rw [hammingDist_comm] at hdd
      omega
  obtain ⟨e, he, hye⟩ := mem_nearSet.1 hxy.2.2
  have he' : e ∉ designatedOf m D u := fun he' ↦ hy ⟨e, he', hye⟩
  have h3 := h d hd e (Finset.mem_sdiff.2 ⟨he, he'⟩)
  have h4 := hammingDist_triangle d x e
  have h5 := hammingDist_triangle x y e
  have h6 := adj_iff_hammingDist.1 hxy.1
  rw [hammingDist_comm] at hxd
  omega

/-- A good cluster is a connected component of `Π_N`. -/
theorem IsGood.clusterOf_eq {m : ℕ} (hm : 1 ≤ m) {D : Finset (Profile N)} {u : Profile N}
    (hu : u ∈ nearSet m D) (h : IsGood m D u) : clusterOf m D u = comp m D u := by
  refine (clusterOf_subset_comp m D u).antisymm fun v hv ↦ ?_
  obtain ⟨d, hd, hvd⟩ := exists_designated_of_mem_comp hv
  rw [h.inter_comp hm hu] at hd
  exact mem_clusterOf.2 ⟨d, hd, hvd⟩

theorem IsGood.inter_clusterOf {m : ℕ} (hm : 1 ≤ m) {D : Finset (Profile N)} {u : Profile N}
    (hu : u ∈ nearSet m D) (h : IsGood m D u) : D ∩ clusterOf m D u = designatedOf m D u := by
  rw [h.clusterOf_eq hm hu, h.inter_comp hm hu]

/-- If the component `V(u)` contains at most `m` designated vertices, then the cluster of `u` is good. -/
theorem isGood_of_card_le {m : ℕ} (hm : 1 ≤ m) {D : Finset (Profile N)} {u : Profile N}
    (h : #(D ∩ comp m D u) ≤ m) : IsGood m D u := by
  have h1 : designatedOf m D u = D ∩ comp m D u := by
    refine filter_eq_self.2 fun d hd ↦ lt_of_lt_of_le (card_lt_card ⟨filter_subset _ _, fun hsub ↦ ?_⟩) h
    have := hsub hd
    rw [mem_filter, closer_iff] at this
    exact lt_irrefl _ this.2
  intro d hd d' hd'
  rw [h1] at hd hd'
  by_contra hlt
  rw [mem_inter] at hd
  rw [Finset.mem_sdiff, mem_inter] at hd'
  exact hd'.2 ⟨hd'.1, mem_comp_of_lt hm hd.1 hd.2 hd'.1 (not_le.1 hlt)⟩

/-- If each ball of radius `4 m ^ 2` contains at most `m` designated vertices, then all clusters are good. -/
theorem isGood_of_sparse {m : ℕ} (hm : 1 ≤ m) {D : Finset (Profile N)}
    (h : ∀ u, #(ball (4 * m ^ 2) u ∩ D) ≤ m) {u : Profile N} (hu : u ∈ nearSet m D) : IsGood m D u := by
  apply isGood_of_card_le hm
  set S := D ∩ comp m D u with hS
  -- the designated vertices of the component up to the distance `(m - 1) + i (2 m - 1)`
  let T : ℕ → Finset (Profile N) := fun i ↦ S.filter fun d ↦ hammingDist d u ≤ (m - 1) + i * (2 * m - 1)
  have hstep : ∀ i, T i = S ∨ i + 1 ≤ #(T i) := by
    intro i
    induction i with
    | zero =>
      right
      obtain ⟨d, hd, hud⟩ := exists_designated_of_mem_comp (self_mem_comp hu)
      exact card_pos.2 ⟨d, mem_filter.2 ⟨hd, by rw [hammingDist_comm]; omega⟩⟩
    | succ i ih =>
      by_cases hT : T i = S
      · left
        refine (filter_subset _ _).antisymm fun d hd ↦ mem_filter.2 ⟨hd, ?_⟩
        rw [← hT, mem_filter] at hd
        have : i * (2 * m - 1) ≤ (i + 1) * (2 * m - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      · right
        have ih' := ih.resolve_left hT
        obtain ⟨z, hz, hzT⟩ := exists_of_ssubset ((filter_subset _ _).ssubset_of_ne hT)
        -- a designated vertex at the distance of at most `2 m - 1` from `T i`
        obtain ⟨z', hz', hz'T, hz'u⟩ : ∃ z' ∈ S, z' ∉ T i ∧
            hammingDist z' u ≤ (m - 1) + (i + 1) * (2 * m - 1) := by
          have hmul : (i + 1) * (2 * m - 1) = i * (2 * m - 1) + (2 * m - 1) := by ring
          obtain ⟨d₀, hd₀, hud₀⟩ := exists_designated_of_mem_comp (self_mem_comp hu)
          by_cases hzS : ∃ d ∈ T i, hammingDist z d ≤ m - 1
          · obtain ⟨d, hd, hzd⟩ := hzS
            refine ⟨z, hz, hzT, ?_⟩
            have h1 := hammingDist_triangle z d u
            have h2 := (mem_filter.1 hd).2
            omega
          · have hconn : NearConn m D u z := (mem_comp.1 (mem_inter.1 hz).2).2
            obtain ⟨x, y, hux, hxy, ⟨d, hd, hxd⟩, hy⟩ := exists_step_of_mem_of_notMem hconn
              (S := fun v ↦ ∃ d ∈ T i, hammingDist v d ≤ m - 1)
              ⟨d₀, mem_filter.2 ⟨hd₀, by rw [hammingDist_comm]; omega⟩, hud₀⟩ hzS
            have hyc : y ∈ comp m D u := mem_comp.2 ⟨hxy.2.2, .tail hux hxy⟩
            obtain ⟨e, he, hye⟩ := exists_designated_of_mem_comp hyc
            refine ⟨e, he, fun heT ↦ hy ⟨e, heT, hye⟩, ?_⟩
            have h1 := hammingDist_triangle e y u
            have h2 := hammingDist_triangle y x u
            have h3 := hammingDist_triangle x d u
            have h4 := adj_iff_hammingDist.1 hxy.1
            have h5 := (mem_filter.1 hd).2
            rw [hammingDist_comm] at hye h4
            omega
        have hsub : insert z' (T i) ⊆ T (i + 1) := by
          intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · exact mem_filter.2 ⟨hz', hz'u⟩
          · rw [mem_filter] at hx ⊢
            have : i * (2 * m - 1) ≤ (i + 1) * (2 * m - 1) := Nat.mul_le_mul_right _ (by omega)
            exact ⟨hx.1, by omega⟩
        have := card_le_card hsub
        rw [card_insert_of_notMem hz'T] at this
        omega
  have hball : #(T m) ≤ m := by
    refine le_trans (card_le_card fun d hd ↦ ?_) (h u)
    rw [mem_filter] at hd
    refine mem_inter.2 ⟨mem_ball.2 (hd.2.trans ?_), (mem_inter.1 hd.1).1⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [this, Nat.add_sub_cancel]
    nlinarith
  rcases hstep m with h1 | h1
  · rwa [h1] at hball
  · omega

end RandomGames
