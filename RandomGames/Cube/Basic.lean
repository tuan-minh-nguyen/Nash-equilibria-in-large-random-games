module

public import Mathlib

/-! # The hypercube

* `Profile N`: the strategy profiles `𝒱_N = {0, 1}^N`, the vertices of the hypercube `ℋ_N`.
* `Profile.flip u i`: the strategy profile `u^(i)` that differs from `u` in the action of player `i`.
* `Adj`: `u ∼ v`, the vertices `u` and `v` are neighbours.
* `Edge N`: the edges of the hypercube, and `edge u i`: the edge between `u` and `u^(i)`.
* `ball r v`: the ball of radius `r` around `v` for the Hamming distance.
-/

@[expose] public section

open Finset

namespace RandomGames

/-- The strategy profiles `𝒱_N = {0, 1}^N`. The value `false` is the strategy `0` and `true` is the
strategy `1`. -/
abbrev Profile (N : ℕ) : Type := Fin N → Bool

variable {N : ℕ}

namespace Profile

/-- The strategy profile `u^(i)`, which differs from `u` exactly in the action of player `i`. -/
def flip (u : Profile N) (i : Fin N) : Profile N := Function.update u i (!u i)

/-- The strategy profile `(0, …, 0)`. -/
def zero : Profile N := fun _ ↦ false

@[simp] theorem flip_same (u : Profile N) (i : Fin N) : u.flip i i = !u i := by simp [flip]

theorem flip_of_ne (u : Profile N) {i j : Fin N} (h : j ≠ i) : u.flip i j = u j := by simp [flip, h]

theorem flip_apply (u : Profile N) (i j : Fin N) : u.flip i j = if j = i then !u i else u j := by
  by_cases h : j = i
  · subst h; simp
  · simp [h, flip_of_ne u h]

@[simp] theorem flip_flip (u : Profile N) (i : Fin N) : (u.flip i).flip i = u := by
  ext j
  by_cases h : j = i <;> simp [flip_apply, h]

theorem flip_comm (u : Profile N) (i j : Fin N) : (u.flip i).flip j = (u.flip j).flip i := by
  ext k
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> by_cases h3 : i = j <;>
    simp_all [flip_apply, eq_comm]

theorem flip_ne (u : Profile N) (i : Fin N) : u.flip i ≠ u := fun h ↦ by
  have := congrFun h i
  simp at this

theorem flip_inj (u : Profile N) {i j : Fin N} : u.flip i = u.flip j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hij
  have := congrFun h i
  rw [flip_same, flip_of_ne u hij] at this
  simp at this

theorem flip_injective (u : Profile N) : Function.Injective u.flip := fun _ _ ↦ u.flip_inj.1

theorem flip_eq_iff (u v : Profile N) (i : Fin N) : u.flip i = v ↔ u = v.flip i :=
  ⟨fun h ↦ by rw [← h, flip_flip], fun h ↦ by rw [h, flip_flip]⟩

theorem flip_left_injective (i : Fin N) : Function.Injective fun u : Profile N ↦ u.flip i := fun u v h ↦ by
  simpa using congrArg (fun w ↦ flip w i) h

end Profile

/-- `u ∼ v`: the vertices `u` and `v` are neighbours in the hypercube. -/
def Adj (u v : Profile N) : Prop := ∃ i, v = u.flip i

theorem adj_flip (u : Profile N) (i : Fin N) : Adj u (u.flip i) := ⟨i, rfl⟩

theorem Adj.symm {u v : Profile N} (h : Adj u v) : Adj v u := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, by simp⟩

theorem adj_comm {u v : Profile N} : Adj u v ↔ Adj v u := ⟨Adj.symm, Adj.symm⟩

theorem Adj.ne {u v : Profile N} (h : Adj u v) : u ≠ v := by
  obtain ⟨i, rfl⟩ := h
  exact (Profile.flip_ne u i).symm

/-! ### The Hamming distance -/

theorem hammingDist_flip_self (u : Profile N) (i : Fin N) : hammingDist u (u.flip i) = 1 := by
  rw [hammingDist, card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases h : j = i <;> simp [Profile.flip_apply, h]

theorem hammingDist_flip_le (u v : Profile N) (i : Fin N) :
    hammingDist (u.flip i) v ≤ hammingDist u v + 1 := by
  have := hammingDist_triangle (u.flip i) u v
  rw [hammingDist_comm (u.flip i) u, hammingDist_flip_self] at this
  omega

theorem hammingDist_le_flip (u v : Profile N) (i : Fin N) :
    hammingDist u v ≤ hammingDist (u.flip i) v + 1 := by
  simpa using hammingDist_flip_le (u.flip i) v i

theorem Adj.hammingDist_le {u v : Profile N} (h : Adj u v) (w : Profile N) :
    hammingDist v w ≤ hammingDist u w + 1 := by
  obtain ⟨i, rfl⟩ := h
  exact hammingDist_flip_le u w i

theorem Adj.le_hammingDist {u v : Profile N} (h : Adj u v) (w : Profile N) :
    hammingDist u w ≤ hammingDist v w + 1 := h.symm.hammingDist_le w

/-- The distance decreases if a coordinate is changed in which the two vertices differ. -/
theorem hammingDist_flip_of_ne {u v : Profile N} {i : Fin N} (h : u i ≠ v i) :
    hammingDist (u.flip i) v + 1 = hammingDist u v := by
  have h1 : univ.filter (fun j ↦ u j ≠ v j) = insert i (univ.filter fun j ↦ u.flip i j ≠ v j) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [Profile.flip_of_ne u hj, hj]
  have h2 : i ∉ univ.filter fun j ↦ u.flip i j ≠ v j := by
    simp only [mem_filter, mem_univ, true_and, Profile.flip_same, not_not]
    revert h
    cases u i <;> cases v i <;> simp
  rw [hammingDist, hammingDist, h1, card_insert_of_notMem h2]

/-- The distance increases if a coordinate is changed in which the two vertices agree. -/
theorem hammingDist_flip_of_eq {u v : Profile N} {i : Fin N} (h : u i = v i) :
    hammingDist (u.flip i) v = hammingDist u v + 1 := by
  have := hammingDist_flip_of_ne (u := u.flip i) (v := v) (i := i) (by simp [h])
  rw [Profile.flip_flip] at this
  exact this.symm

/-- The hypercube is bipartite: the distances of two neighbours to a vertex differ. -/
theorem Adj.hammingDist_ne {u v : Profile N} (h : Adj u v) (w : Profile N) :
    hammingDist u w ≠ hammingDist v w := by
  obtain ⟨i, rfl⟩ := h
  by_cases hi : u i = w i
  · rw [hammingDist_flip_of_eq hi]; omega
  · have := hammingDist_flip_of_ne hi; omega

theorem adj_iff_hammingDist {u v : Profile N} : Adj u v ↔ hammingDist u v = 1 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact hammingDist_flip_self u i
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hammingDist_ne_zero.1 (by omega : hammingDist u v ≠ 0))
    have := hammingDist_flip_of_ne hi
    exact ⟨i, (hammingDist_eq_zero.1 (by omega : hammingDist (u.flip i) v = 0)).symm⟩

/-- From `u ≠ v` there is a step towards `v`. -/
theorem exists_flip_closer {u v : Profile N} (h : u ≠ v) :
    ∃ i, hammingDist (u.flip i) v + 1 = hammingDist u v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨i, hammingDist_flip_of_ne hi⟩

theorem hammingDist_le (u v : Profile N) : hammingDist u v ≤ N := by
  simpa using hammingDist_le_card_fintype (x := u) (y := v)

/-! ### Edges -/

/-- The edges of the hypercube. The edge in the direction `i` between `u` and `u^(i)` is represented by
its endpoint whose `i`-th coordinate is `0`, together with `i`. -/
abbrev Edge (N : ℕ) : Type := {e : Profile N × Fin N // e.1 e.2 = false}

/-- The edge between `u` and `u^(i)`. -/
def edge (u : Profile N) (i : Fin N) : Edge N := ⟨(Function.update u i false, i), by simp⟩

@[simp] theorem edge_flip (u : Profile N) (i : Fin N) : edge (u.flip i) i = edge u i := by
  simp [edge, Profile.flip]

theorem edge_dir {u v : Profile N} {i j : Fin N} (h : edge u i = edge v j) : i = j :=
  congrArg (fun e : Edge N ↦ e.1.2) h

theorem edge_eq_iff {u v : Profile N} {i j : Fin N} :
    edge u i = edge v j ↔ i = j ∧ (v = u ∨ v = u.flip i) := by
  constructor
  · intro h
    have hij := edge_dir h
    subst hij
    refine ⟨rfl, ?_⟩
    have h1 : Function.update u i false = Function.update v i false :=
      congrArg (fun e : Edge N ↦ e.1.1) h
    have h2 : ∀ k, k ≠ i → v k = u k := fun k hk ↦ by
      have := congrFun h1 k
      simpa [hk] using this.symm
    by_cases h3 : v i = u i
    · left
      ext k
      by_cases hk : k = i
      · rw [hk, h3]
      · rw [h2 k hk]
    · right
      ext k
      by_cases hk : k = i
      · subst hk
        rw [Profile.flip_same]
        revert h3
        cases v k <;> cases u k <;> simp
      · rw [h2 k hk, Profile.flip_of_ne u hk]
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · simp

theorem edge_injective (u : Profile N) : Function.Injective (edge u) := fun _ _ h ↦ edge_dir h

theorem edge_self (e : Edge N) : edge e.1.1 e.1.2 = e := by
  obtain ⟨⟨u, i⟩, h⟩ := e
  simp only [edge, Subtype.mk.injEq, Prod.mk.injEq, and_true]
  exact Function.update_eq_self_iff.2 h.symm

/-- The edges that are incident to a vertex of `T`. -/
def edgesAt (T : Finset (Profile N)) : Finset (Edge N) :=
  univ.filter fun e ↦ e.1.1 ∈ T ∨ e.1.1.flip e.1.2 ∈ T

theorem edge_mem_edgesAt {T : Finset (Profile N)} {u : Profile N} {i : Fin N} :
    edge u i ∈ edgesAt T ↔ u ∈ T ∨ u.flip i ∈ T := by
  simp only [edgesAt, mem_filter, mem_univ, true_and]
  have hi : (edge u i).1.2 = i := rfl
  rcases (edge_eq_iff.1 (edge_self (edge u i))).2 with h | h
  · rw [hi, ← h]
  · rw [hi] at h ⊢
    have h' : (edge u i).1.1 = u.flip i := (Profile.flip_eq_iff _ _ _).1 h.symm
    rw [← h, h', or_comm]

/-! ### Balls -/

/-- The ball of radius `r` around `v`. -/
def ball (r : ℕ) (v : Profile N) : Finset (Profile N) := univ.filter fun u ↦ hammingDist u v ≤ r

@[simp] theorem mem_ball {r : ℕ} {u v : Profile N} : u ∈ ball r v ↔ hammingDist u v ≤ r := by simp [ball]

theorem self_mem_ball (r : ℕ) (v : Profile N) : v ∈ ball r v := by simp

theorem ball_mono {r s : ℕ} (h : r ≤ s) (v : Profile N) : ball r v ⊆ ball s v := fun u hu ↦ by
  rw [mem_ball] at hu ⊢
  omega

/-- The number of subsets of `{1, …, N}` with at most `r` elements. -/
def smallSets (N r : ℕ) : Finset (Finset (Fin N)) := univ.filter fun F ↦ #F ≤ r

@[simp] theorem mem_smallSets {r : ℕ} {F : Finset (Fin N)} : F ∈ smallSets N r ↔ #F ≤ r := by
  simp [smallSets]

theorem smallSets_mono {r s : ℕ} (h : r ≤ s) : smallSets N r ⊆ smallSets N s := fun F hF ↦ by
  rw [mem_smallSets] at hF ⊢
  omega

theorem card_ball (r : ℕ) (v : Profile N) : #(ball r v) = #(smallSets N r) := by
  refine Finset.card_bij (fun u _ ↦ ({i | u i ≠ v i} : Finset (Fin N))) (fun u hu ↦ ?_)
    (fun u₁ _ u₂ _ h ↦ ?_) fun F hF ↦ ?_
  · rw [mem_ball] at hu
    rwa [mem_smallSets]
  · ext i
    have : i ∈ ({i | u₁ i ≠ v i} : Finset (Fin N)) ↔ i ∈ ({i | u₂ i ≠ v i} : Finset (Fin N)) := by rw [h]
    simp only [mem_filter, mem_univ, true_and] at this
    revert this
    cases u₁ i <;> cases u₂ i <;> cases v i <;> simp
  · refine ⟨fun i ↦ if i ∈ F then !v i else v i, ?_, ?_⟩
    · rw [mem_ball]
      rw [mem_smallSets] at hF
      refine le_trans (card_le_card fun i hi ↦ ?_) hF
      by_contra h
      simp [h] at hi
    · ext i
      by_cases h : i ∈ F <;> simp [h]

theorem one_le_card_smallSets (N r : ℕ) : 1 ≤ #(smallSets N r) :=
  Finset.card_pos.2 ⟨∅, by simp⟩

/-- There are at most `(N + 1)^r` sets with at most `r` elements. -/
theorem card_smallSets_le (N r : ℕ) : #(smallSets N r) ≤ (N + 1) ^ r := by
  have h1 : smallSets N r = (range (r + 1)).biUnion fun k ↦ powersetCard k univ := by
    ext F
    simp
  calc #(smallSets N r) ≤ ∑ k ∈ range (r + 1), #(powersetCard k (univ : Finset (Fin N))) := by
        rw [h1]; exact card_biUnion_le
    _ = ∑ k ∈ range (r + 1), N.choose k := by simp
    _ ≤ ∑ k ∈ range (r + 1), N ^ k * 1 ^ (r - k) * r.choose k := by
        refine sum_le_sum fun k hk ↦ ?_
        rw [one_pow, mul_one]
        calc N.choose k ≤ N ^ k := Nat.choose_le_pow N k
          _ ≤ N ^ k * r.choose k := Nat.le_mul_of_pos_right _
              (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk)))
    _ = (N + 1) ^ r := (add_pow N 1 r).symm

/-- An exponential bound for the number of small sets. -/
theorem card_smallSets_le_rpow (N r : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (#(smallSets N r) : ℝ) * x ^ r ≤ (1 + x) ^ N := by
  have h : ∑ F ∈ (univ : Finset (Fin N)).powerset, x ^ #F * 1 ^ (#(univ : Finset (Fin N)) - #F) =
      (x + 1) ^ #(univ : Finset (Fin N)) := Finset.sum_pow_mul_eq_add_pow x 1 univ
  simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at h
  rw [add_comm, ← h, ← nsmul_eq_mul, ← sum_const]
  calc ∑ _F ∈ smallSets N r, x ^ r ≤ ∑ F ∈ smallSets N r, x ^ #F :=
        sum_le_sum fun F hF ↦ pow_le_pow_of_le_one hx0.le hx1 (mem_smallSets.1 hF)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun F _ _ ↦ by positivity

theorem card_profile (N : ℕ) : Fintype.card (Profile N) = 2 ^ N := by simp [Profile]

end RandomGames
