module

public import RandomGames.Cube.LowDegree

/-! # Partially oriented hypercubes, equilibria and traps

* `Orientation N`: an outcome `H` of the randomly oriented hypercube.
* `Out o u i`: the edge between `u` and `u^(i)` is oriented from `u` to `u^(i)`; `Arc o u v`: `(u, v) ∈ H`.
* `IsPNE o v`: no edge is oriented away from `v`; `IsTrap o T`: `T` is the vertex set of a trap.
* `IsAbs o U`: `U` is an absorbing set, that is, `U = {v}` for a PNE `v` or `U` is the vertex set of a trap.
* `isAbs_iff`: the absorbing sets are the sets `U ≠ ∅` such that the vertices that are accessible from any
  vertex of `U` are the vertices of `U`.
* `IsTrap.hammingDist_add_two_le`: two vertices of a trap with `r` vertices have a distance of at most `r - 2`.
* `signLaw β`: the law of the orientation of an edge in a random game.
-/

@[expose] public section

open Finset
open scoped Classical

namespace RandomGames

variable {N : ℕ}

/-- An outcome of the partially oriented hypercube. The edge `e` between `u` and `u^(i)`, where `u i = 0`,
is oriented from `u` to `u^(i)` if `o e = 1`, it is oriented from `u^(i)` to `u` if `o e = -1`, and it is not
oriented if `o e = 0`. -/
abbrev Orientation (N : ℕ) : Type := Edge N → SignType

/-- The sign of an edge that is oriented away from an endpoint with the coordinate `b`. -/
def sgn (b : Bool) : SignType := if b then -1 else 1

@[simp] theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sgn_ne_neg (b : Bool) : sgn b ≠ -sgn b := by cases b <;> simp [sgn]

theorem sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> simp [sgn]

/-- The edge between `u` and `u^(i)` is oriented from `u` to `u^(i)`. -/
def Out (o : Orientation N) (u : Profile N) (i : Fin N) : Prop := o (edge u i) = sgn (u i)

/-- `(u, v)` is an oriented edge. -/
def Arc (o : Orientation N) (u v : Profile N) : Prop := ∃ i, v = u.flip i ∧ Out o u i

theorem out_flip_iff {o : Orientation N} {u : Profile N} {i : Fin N} :
    Out o (u.flip i) i ↔ o (edge u i) = -sgn (u i) := by simp [Out]

theorem Out.not_flip {o : Orientation N} {u : Profile N} {i : Fin N} (h : Out o u i) :
    ¬Out o (u.flip i) i := fun h' ↦ by
  rw [out_flip_iff] at h'
  rw [Out, h'] at h
  exact sgn_ne_neg _ h.symm

theorem arc_flip_iff {o : Orientation N} {u : Profile N} {i : Fin N} : Arc o u (u.flip i) ↔ Out o u i := by
  constructor
  · rintro ⟨j, h, hj⟩
    rwa [u.flip_injective h]
  · exact fun h ↦ ⟨i, rfl, h⟩

theorem Arc.adj {o : Orientation N} {u v : Profile N} (h : Arc o u v) : Adj u v := by
  obtain ⟨i, rfl, _⟩ := h
  exact adj_flip u i

theorem Arc.ne {o : Orientation N} {u v : Profile N} (h : Arc o u v) : u ≠ v := h.adj.ne

/-- An edge has at most one orientation. -/
theorem Arc.asymm {o : Orientation N} {u v : Profile N} (h : Arc o u v) : ¬Arc o v u := by
  obtain ⟨i, rfl, hi⟩ := h
  intro h'
  have h2 : Arc o (u.flip i) ((u.flip i).flip i) := by rwa [Profile.flip_flip]
  exact hi.not_flip (arc_flip_iff.1 h2)

/-- `v` is accessible from `u`: there is an oriented path from `u` to `v`, or `u = v`. -/
def Acc (o : Orientation N) (u v : Profile N) : Prop := Relation.ReflTransGen (Arc o) u v

theorem Acc.refl (o : Orientation N) (u : Profile N) : Acc o u u := Relation.ReflTransGen.refl

theorem Acc.trans {o : Orientation N} {u v w : Profile N} (h : Acc o u v) (h' : Acc o v w) : Acc o u w :=
  Relation.ReflTransGen.trans h h'

theorem Arc.acc {o : Orientation N} {u v : Profile N} (h : Arc o u v) : Acc o u v := .single h

/-- `v` is a pure Nash equilibrium: no edge at `v` is oriented away from `v`. -/
def IsPNE (o : Orientation N) (v : Profile N) : Prop := ∀ i, ¬Out o v i

theorem IsPNE.eq_of_acc {o : Orientation N} {u v : Profile N} (h : IsPNE o u) (h' : Acc o u v) : v = u := by
  rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨w, ⟨i, _, hi⟩, _⟩
  · rfl
  · exact absurd hi (h i)

/-- `T` is the vertex set of a trap: it has at least four elements, the induced oriented subgraph is
strongly connected, and no vertex outside of `T` is accessible from a vertex of `T`. -/
structure IsTrap (o : Orientation N) (T : Finset (Profile N)) : Prop where
  four_le_card : 4 ≤ #T
  strongly_connected : ∀ u ∈ T, ∀ v ∈ T, Relation.ReflTransGen (fun a b ↦ Arc o a b ∧ a ∈ T ∧ b ∈ T) u v
  closed : ∀ u ∈ T, ∀ v ∉ T, ¬Acc o u v

/-- `U` is an absorbing set, that is, an element of `Abso_N`. -/
def IsAbs (o : Orientation N) (U : Finset (Profile N)) : Prop :=
  (∃ v, IsPNE o v ∧ U = {v}) ∨ IsTrap o U

theorem IsPNE.isAbs {o : Orientation N} {v : Profile N} (h : IsPNE o v) : IsAbs o {v} := .inl ⟨v, h, rfl⟩

/-- The absorbing sets are the nonempty sets `U` that consist, for each `x ∈ U`, of the vertices that are
accessible from `x`. -/
theorem isAbs_iff {o : Orientation N} {U : Finset (Profile N)} :
    IsAbs o U ↔ U.Nonempty ∧ ∀ x ∈ U, ∀ y, y ∈ U ↔ Acc o x y := by
  constructor
  · rintro (⟨v, hv, rfl⟩ | h)
    · refine ⟨singleton_nonempty v, fun x hx y ↦ ?_⟩
      rw [mem_singleton] at hx ⊢
      subst hx
      exact ⟨fun h ↦ h ▸ .refl o _, hv.eq_of_acc⟩
    · refine ⟨card_pos.1 (by have := h.four_le_card; omega), fun x hx y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
      · exact Relation.ReflTransGen.mono (fun _ _ h ↦ h.1) _ _ (h.strongly_connected x hx y hy)
      · by_contra hn
        exact h.closed x hx y hn hy
  · rintro ⟨⟨x, hx⟩, h⟩
    by_cases hp : ∃ v ∈ U, IsPNE o v
    · obtain ⟨v, hv, hp⟩ := hp
      refine .inl ⟨v, hp, ?_⟩
      ext y
      rw [h v hv y, mem_singleton]
      exact ⟨hp.eq_of_acc, fun h ↦ h ▸ .refl o _⟩
    · -- each vertex of `U` has a successor in `U`
      have hs : ∀ v ∈ U, ∃ w ∈ U, Arc o v w := by
        intro v hv
        push Not at hp
        obtain ⟨i, hi⟩ := not_forall_not.1 (hp v hv)
        exact ⟨v.flip i, (h v hv _).2 (arc_flip_iff.2 hi).acc, arc_flip_iff.2 hi⟩
      refine .inr ⟨?_, fun u hu v hv ↦ ?_, fun u hu v hv hc ↦ hv ((h u hu v).2 hc)⟩
      · obtain ⟨y, hy, hxy⟩ := hs x hx
        obtain ⟨z, hz, hyz⟩ := hs y hy
        obtain ⟨w, hw, hzw⟩ := hs z hz
        have hxz : x ≠ z := fun e ↦ hxy.asymm (e ▸ hyz)
        have hyw : y ≠ w := fun e ↦ hyz.asymm (e ▸ hzw)
        have hxw : x ≠ w := by
          rintro rfl
          have e1 := adj_iff_hammingDist.1 hxy.adj.symm
          have e2 := adj_iff_hammingDist.1 hzw.adj
          exact hyz.adj.hammingDist_ne x (e1.trans e2.symm)
        have hsub : ({x, y, z, w} : Finset (Profile N)) ⊆ U := by
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> assumption
        refine le_trans (le_of_eq ?_) (card_le_card hsub)
        rw [card_insert_of_notMem (by simp [hxy.ne, hxz, hxw]), card_insert_of_notMem (by simp [hyz.ne, hyw]),
          card_pair hzw.ne]
      · have hacc := (h u hu v).1 hv
        clear hv
        induction hacc with
        | refl => exact .refl
        | @tail b c hb hbc ih =>
          exact ih.tail ⟨hbc, (h u hu b).2 hb, (h u hu c).2 (hb.tail hbc)⟩

theorem IsAbs.nonempty {o : Orientation N} {U : Finset (Profile N)} (h : IsAbs o U) : U.Nonempty :=
  (isAbs_iff.1 h).1

theorem IsAbs.mem_iff {o : Orientation N} {U : Finset (Profile N)} (h : IsAbs o U) {x : Profile N}
    (hx : x ∈ U) {y : Profile N} : y ∈ U ↔ Acc o x y := (isAbs_iff.1 h).2 x hx y

theorem IsAbs.mem_of_arc {o : Orientation N} {U : Finset (Profile N)} (h : IsAbs o U) {x y : Profile N}
    (hx : x ∈ U) (hxy : Arc o x y) : y ∈ U := (h.mem_iff hx).2 hxy.acc

/-- Two absorbing sets are equal or disjoint. -/
theorem IsAbs.eq_of_mem {o : Orientation N} {U U' : Finset (Profile N)} (h : IsAbs o U) (h' : IsAbs o U')
    {x : Profile N} (hx : x ∈ U) (hx' : x ∈ U') : U = U' := by
  ext y
  rw [h.mem_iff hx, h'.mem_iff hx']

theorem IsAbs.isTrap {o : Orientation N} {U : Finset (Profile N)} (h : IsAbs o U) (h2 : 2 ≤ #U) :
    IsTrap o U := by
  rcases h with ⟨v, _, rfl⟩ | h
  · simp at h2
  · exact h

theorem IsTrap.isAbs {o : Orientation N} {U : Finset (Profile N)} (h : IsTrap o U) : IsAbs o U := .inr h

theorem IsTrap.nonempty {o : Orientation N} {U : Finset (Profile N)} (h : IsTrap o U) : U.Nonempty :=
  h.isAbs.nonempty

/-- A trap contains no PNE. -/
theorem IsTrap.not_isPNE {o : Orientation N} {T : Finset (Profile N)} (h : IsTrap o T) {v : Profile N}
    (hv : v ∈ T) : ¬IsPNE o v := fun hp ↦ by
  have h1 := h.isAbs.eq_of_mem hp.isAbs hv (mem_singleton_self v)
  have h2 := h.four_le_card
  rw [h1, card_singleton] at h2
  omega

/-- An absorbing set that contains a PNE `v` is equal to `{v}`. -/
theorem IsAbs.eq_singleton {o : Orientation N} {U : Finset (Profile N)} (h : IsAbs o U) {v : Profile N}
    (hv : v ∈ U) (hp : IsPNE o v) : U = {v} := h.eq_of_mem hp.isAbs hv (mem_singleton_self v)

/-- Whether `U` is an absorbing set is determined by the edges that are oriented away from the vertices
of `U`. -/
theorem IsAbs.congr {o o' : Orientation N} {U : Finset (Profile N)}
    (h : ∀ x ∈ U, ∀ i, Out o x i ↔ Out o' x i) (hU : IsAbs o U) : IsAbs o' U := by
  refine isAbs_iff.2 ⟨hU.nonempty, fun x hx y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · have hacc := (hU.mem_iff hx).1 hy
    clear hy
    induction hacc with
    | refl => exact .refl _ _
    | @tail b c hb hbc ih =>
      obtain ⟨i, rfl, hi⟩ := hbc
      exact ih.trans (arc_flip_iff.2 ((h b ((hU.mem_iff hx).2 hb) i).1 hi)).acc
  · induction hy with
    | refl => exact hx
    | @tail b c _ hbc ih =>
      obtain ⟨i, rfl, hi⟩ := hbc
      exact hU.mem_of_arc ih (arc_flip_iff.2 ((h b ih i).2 hi))

/-- From each vertex an absorbing set is accessible. -/
theorem exists_isAbs (o : Orientation N) (x : Profile N) : ∃ U, IsAbs o U ∧ ∀ y ∈ U, Acc o x y := by
  obtain ⟨y, hy, hmin⟩ := exists_min_image (univ.filter (Acc o x)) (fun y ↦ #(univ.filter (Acc o y)))
    ⟨x, by simp [Acc.refl]⟩
  rw [mem_filter] at hy
  refine ⟨univ.filter (Acc o y), isAbs_iff.2 ⟨⟨y, by simp [Acc.refl]⟩, fun z hz w ↦ ?_⟩, fun z hz ↦ ?_⟩
  · rw [mem_filter] at hz
    have h1 : univ.filter (Acc o z) ⊆ univ.filter (Acc o y) := fun w hw ↦ by
      rw [mem_filter] at hw ⊢
      exact ⟨mem_univ w, hz.2.trans hw.2⟩
    have h2 := eq_of_subset_of_card_le h1 (hmin z (by simpa using hy.2.trans hz.2))
    rw [← h2]
    simp
  · exact hy.2.trans (mem_filter.1 hz).2

/-- Two vertices of a trap with `r` vertices have a distance of at most `r - 2`. -/
theorem IsTrap.hammingDist_add_two_le {o : Orientation N} {T : Finset (Profile N)} (h : IsTrap o T)
    {x d : Profile N} (hx : x ∈ T) (hd : d ∈ T) : hammingDist x d + 2 ≤ #T := by
  -- each distance up to the distance of `x` is attained in `T`
  have h1 : ∀ w, Relation.ReflTransGen (fun a b ↦ Arc o a b ∧ a ∈ T ∧ b ∈ T) w d → w ∈ T →
      ∀ j ≤ hammingDist w d, ∃ y ∈ T, hammingDist y d = j := by
    intro w hw
    induction hw using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ j hj ↦ ⟨d, hd, by simp at hj ⊢; exact hj.symm⟩
    | @head a b hab _ ih =>
      intro ha j hj
      by_cases hjb : j ≤ hammingDist b d
      · exact ih hab.2.2 j hjb
      · have := hab.1.adj.le_hammingDist d
        exact ⟨a, ha, by omega⟩
  by_cases h0 : hammingDist x d = 0
  · have := h.four_le_card
    omega
  -- there are two vertices with distance one
  obtain ⟨y, hy, hdy⟩ : ∃ y ∈ T, Arc o d y := by
    obtain ⟨i, hi⟩ := not_forall_not.1 (h.not_isPNE hd)
    exact ⟨_, h.isAbs.mem_of_arc hd (arc_flip_iff.2 hi), arc_flip_iff.2 hi⟩
  obtain ⟨z, hz, hzd⟩ : ∃ z ∈ T, Arc o z d := by
    rcases Relation.ReflTransGen.cases_tail (h.strongly_connected x hx d hd) with h2 | ⟨z, _, h2⟩
    · exact absurd (by rw [h2]; simp) h0
    · exact ⟨z, h2.2.1, h2.1⟩
  have hyz : y ≠ z := fun e ↦ hdy.asymm (e ▸ hzd)
  have hy1 : hammingDist y d = 1 := adj_iff_hammingDist.1 hdy.adj.symm
  have hz1 : hammingDist z d = 1 := adj_iff_hammingDist.1 hzd.adj
  choose! g hg1 hg2 using h1 x (h.strongly_connected x hx d hd) hx
  let f : ℕ → Profile N := fun j ↦ if j = 1 then y else g j
  have hf1 : ∀ j ≤ hammingDist x d, f j ∈ T := fun j hj ↦ by
    by_cases h1 : j = 1
    · simp [f, h1, hy]
    · simp [f, h1, hg1 j hj]
  have hf2 : ∀ j ≤ hammingDist x d, hammingDist (f j) d = j := fun j hj ↦ by
    by_cases h1 : j = 1
    · simp [f, h1, hy1]
    · simp [f, h1, hg2 j hj]
  have hzf : z ∉ (range (hammingDist x d + 1)).image f := by
    intro hz'
    obtain ⟨j, hj, hjz⟩ := mem_image.1 hz'
    have h3 := hf2 j (by simpa [Nat.lt_succ_iff] using hj)
    rw [hjz, hz1] at h3
    subst h3
    exact hyz (by simpa [f] using hjz)
  have hsub : insert z ((range (hammingDist x d + 1)).image f) ⊆ T := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact hz
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
      exact hf1 j (by simpa [Nat.lt_succ_iff] using hj)
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hzf, card_image_of_injOn, card_range] at hcard
  · omega
  · intro j hj k hk hjk
    simp only [coe_range, Set.mem_Iio, Nat.lt_succ_iff] at hj hk
    rw [← hf2 j hj, ← hf2 k hk, hjk]

/-! ### The number of the edges that are oriented away from a vertex -/

/-- The number of the edges that are oriented away from `v`. -/
noncomputable def outDeg (o : Orientation N) (v : Profile N) : ℕ :=
  deg (fun u i s ↦ s = sgn (u i)) o v

theorem outDeg_eq (o : Orientation N) (v : Profile N) : outDeg o v = #(univ.filter fun i ↦ Out o v i) :=
  rfl

/-- All edges that are oriented away from a vertex of an absorbing set `U` lead to other vertices of `U`. -/
theorem IsAbs.outDeg_lt {o : Orientation N} {U : Finset (Profile N)} (h : IsAbs o U) {v : Profile N}
    (hv : v ∈ U) : outDeg o v < #U := by
  rw [outDeg_eq]
  have h1 : #(univ.filter fun i ↦ Out o v i) ≤ #(U.erase v) := by
    refine card_le_card_of_injOn (fun i ↦ v.flip i) (fun i hi ↦ ?_) fun i _ j _ h ↦ v.flip_injective h
    have hi' : Out o v i := by simpa using hi
    exact mem_erase.2 ⟨v.flip_ne i, h.mem_of_arc hv (arc_flip_iff.2 hi')⟩
  rw [card_erase_of_mem hv] at h1
  have := card_pos.2 ⟨v, hv⟩
  omega

theorem isPNE_iff_outDeg {o : Orientation N} {v : Profile N} : IsPNE o v ↔ outDeg o v = 0 := by
  rw [outDeg_eq, card_eq_zero, filter_eq_empty_iff]
  simp [IsPNE]

/-! ### The law of the orientation of an edge -/

/-- The law of the orientation of an edge: each of the two orientations has probability `β`, and the edge is
not oriented with probability `α = 1 - 2 β`. -/
def signLaw (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) : ProbVec SignType where
  w s := if s = 0 then 1 - 2 * β else β
  nonneg s := by split_ifs <;> linarith
  sum_eq_one := by
    rw [show (univ : Finset SignType) = {0, -1, 1} from rfl]
    simp
    ring

theorem signLaw_zero {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) : (signLaw β h0 h1).w 0 = 1 - 2 * β := by
  simp [signLaw]

theorem signLaw_of_ne {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) {s : SignType} (hs : s ≠ 0) :
    (signLaw β h0 h1).w s = β := by simp [signLaw, hs]

theorem mass_out {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (b : Bool) :
    (signLaw β h0 h1).mass (fun s ↦ s = sgn b) = β := by
  rw [ProbVec.mass_eq]
  simp [signLaw, sgn_ne_zero]

theorem mass_in {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (b : Bool) :
    (signLaw β h0 h1).mass (fun s ↦ s = -sgn b) = β := by
  rw [← sgn_not]
  exact mass_out h0 h1 _

theorem mass_not_out {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (b : Bool) :
    (signLaw β h0 h1).mass (fun s ↦ ¬s = sgn b) = 1 - β := by
  rw [ProbVec.mass_not, mass_out]

theorem signLaw_neg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (s : SignType) :
    (signLaw β h0 h1).w (-s) = (signLaw β h0 h1).w s := by
  cases s <;> simp [signLaw]

/-! ### Reversing all orientations -/

theorem out_neg_iff {o : Orientation N} {u : Profile N} {i : Fin N} :
    Out (fun e ↦ -o e) u i ↔ Out o (u.flip i) i := by
  rw [out_flip_iff, Out, neg_eq_iff_eq_neg]

theorem arc_neg_iff {o : Orientation N} {u v : Profile N} : Arc (fun e ↦ -o e) u v ↔ Arc o v u := by
  constructor
  · rintro ⟨i, rfl, hi⟩
    exact ⟨i, by simp, out_neg_iff.1 hi⟩
  · rintro ⟨i, rfl, hi⟩
    exact ⟨i, by simp, out_neg_iff.2 (by simpa using hi)⟩

theorem acc_neg_iff {o : Orientation N} {u v : Profile N} : Acc (fun e ↦ -o e) u v ↔ Acc o v u := by
  have h : Arc (fun e ↦ -o e) = Function.swap (Arc o) := by
    ext u v
    exact arc_neg_iff
  rw [Acc, h, Relation.reflTransGen_swap]
  rfl

/-- The vertices from which `0` is accessible. -/
noncomputable def toZero (o : Orientation N) : Finset (Profile N) := univ.filter fun v ↦ Acc o v Profile.zero

/-- The vertices that are accessible from `0`. -/
noncomputable def fromZero (o : Orientation N) : Finset (Profile N) := univ.filter fun v ↦ Acc o Profile.zero v

@[simp] theorem mem_toZero {o : Orientation N} {v : Profile N} : v ∈ toZero o ↔ Acc o v Profile.zero := by
  simp [toZero]

@[simp] theorem mem_fromZero {o : Orientation N} {v : Profile N} : v ∈ fromZero o ↔ Acc o Profile.zero v := by
  simp [fromZero]

theorem toZero_neg (o : Orientation N) : toZero (fun e ↦ -o e) = fromZero o := by
  ext v
  rw [mem_toZero, mem_fromZero, acc_neg_iff]

/-- Reversing all orientations does not change the law of the oriented hypercube. -/
theorem pr_neg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (p : Orientation N → Prop) :
    (signLaw β h0 h1).pr (fun o : Orientation N ↦ p fun e ↦ -o e) = (signLaw β h0 h1).pr p := by
  refine ProbVec.pr_map _ (signLaw β h0 h1) (fun (o : Orientation N) e ↦ -o e) (fun y ↦ ?_) p
  refine ProbVec.pr_comp_eq _ _ (fun _ s ↦ -s) (fun _ s' ↦ ?_) y
  simp only [neg_eq_iff_eq_neg]
  rw [ProbVec.mass_eq, signLaw_neg]

end RandomGames
