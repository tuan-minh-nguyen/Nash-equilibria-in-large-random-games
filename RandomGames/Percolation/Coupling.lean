module

public import RandomGames.Orientation.Basic
public import RandomGames.Percolation.Giant

/-! # The coupling of the oriented hypercube with a percolation

This is the coupling of Section 2. The sets `𝒬_1 = {0}`, `𝒬_2`, … are explored step by step: in each step
the vertices are added from which an oriented edge leads into the current set. The state of the edges
between the current set and its complement is updated: an edge becomes open if it is oriented towards the
current set, and closed otherwise.

* `explore R k`: the set after `k` steps, for the relation `R`; the set `𝒬_{k+1}` of the paper is
  `explore (Arc o) k`.
* `coupled o b k`: the percolation `ℬ_{k+1}` of the paper, for the initial percolation `ℬ_1 = b`.
* `coupledPercolation o b`: the percolation `ℬ_N^β = ℬ_{2^N}`.
* `pr_coupled_eq`: each `ℬ_k` is a bond percolation with parameter `β`.
* `cluster_coupledPercolation`: equation (2.1), the component of `0` in `ℬ_N^β` is the set of the vertices
  from which `0` is accessible in the oriented hypercube.
* `pr_toZero`, `pr_fromZero`: the laws of these sets.
-/

@[expose] public section

open Finset
open scoped Classical

namespace RandomGames

variable {N : ℕ}

/-! ### Exploration -/

/-- The exploration of the vertices from which `0` can be reached. -/
noncomputable def explore (R : Profile N → Profile N → Prop) : ℕ → Finset (Profile N)
  | 0 => {Profile.zero}
  | k + 1 => explore R k ∪ univ.filter fun v ↦ v ∉ explore R k ∧ ∃ u ∈ explore R k, R v u

section Explore

variable {R R' : Profile N → Profile N → Prop}

theorem mem_explore_succ {k : ℕ} {v : Profile N} :
    v ∈ explore R (k + 1) ↔ v ∈ explore R k ∨ ∃ u ∈ explore R k, R v u := by
  simp only [explore, mem_union, mem_filter, mem_univ, true_and]
  tauto

theorem explore_subset_succ (k : ℕ) : explore R k ⊆ explore R (k + 1) := fun _ h ↦
  mem_explore_succ.2 (.inl h)

theorem explore_mono {j k : ℕ} (h : j ≤ k) : explore R j ⊆ explore R k := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (explore_subset_succ _)

theorem reach_of_mem_explore {k : ℕ} {v : Profile N} (h : v ∈ explore R k) :
    Relation.ReflTransGen R v Profile.zero := by
  induction k generalizing v with
  | zero =>
    rw [explore, mem_singleton] at h
    rw [h]
  | succ k ih =>
    rcases mem_explore_succ.1 h with h | ⟨u, hu, hvu⟩
    · exact ih h
    · exact .head hvu (ih hu)

/-- If the exploration stops, then all vertices have been found. -/
theorem mem_explore_iff_of_stable {k : ℕ} (h : explore R (k + 1) = explore R k) {v : Profile N} :
    v ∈ explore R k ↔ Relation.ReflTransGen R v Profile.zero := by
  refine ⟨reach_of_mem_explore, fun hv ↦ ?_⟩
  induction hv using Relation.ReflTransGen.head_induction_on with
  | refl => exact explore_mono (Nat.zero_le k) (by simp [explore])
  | head hab _ ih => exact h ▸ mem_explore_succ.2 (.inr ⟨_, ih, hab⟩)

theorem explore_succ_eq_of_le {j k : ℕ} (hjk : j ≤ k) (h : explore R (j + 1) = explore R j) :
    explore R (k + 1) = explore R k := by
  induction hjk with
  | refl => exact h
  | @step k _ ih =>
    ext v
    rw [mem_explore_succ, ih, ← mem_explore_succ, ih]

/-- The exploration stops, or it finds at least one new vertex in each step. -/
theorem explore_stable_or_card (k : ℕ) :
    (∃ j < k, explore R (j + 1) = explore R j) ∨ k + 1 ≤ #(explore R k) := by
  induction k with
  | zero => exact .inr (by simp [explore])
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · exact .inl ⟨j, by omega, h⟩
    · by_cases hs : explore R (k + 1) = explore R k
      · exact .inl ⟨k, by omega, hs⟩
      · have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨explore_subset_succ k, Ne.symm hs⟩)
        exact .inr (by omega)

/-- After `2 ^ N - 1` steps all vertices from which `0` can be reached have been found. -/
theorem mem_explore_last {v : Profile N} :
    v ∈ explore R (2 ^ N - 1) ↔ Relation.ReflTransGen R v Profile.zero := by
  rcases explore_stable_or_card (R := R) (2 ^ N - 1) with ⟨j, hj, h⟩ | h
  · exact mem_explore_iff_of_stable (explore_succ_eq_of_le hj.le h)
  · have h0 : 0 < 2 ^ N := by positivity
    have huniv : explore R (2 ^ N - 1) = univ := by
      rw [← card_eq_iff_eq_univ, card_profile]
      have := card_le_univ (explore R (2 ^ N - 1))
      rw [card_profile] at this
      omega
    exact ⟨reach_of_mem_explore, fun _ ↦ huniv ▸ mem_univ v⟩

/-- The exploration depends only on the relation between the explored set and its complement. -/
theorem explore_congr {k : ℕ}
    (h : ∀ j < k, ∀ u ∈ explore R j, ∀ v ∉ explore R j, (R v u ↔ R' v u)) :
    ∀ j ≤ k, explore R' j = explore R j := by
  intro j
  induction j with
  | zero => exact fun _ ↦ rfl
  | succ j ih =>
    intro hj
    ext v
    rw [mem_explore_succ, mem_explore_succ, ih (by omega)]
    by_cases hv : v ∈ explore R j
    · simp [hv]
    · refine or_congr_right (exists_congr fun u ↦ and_congr_right fun hu ↦ ?_)
      exact (h j (by omega) u hu v hv).symm

end Explore

/-! ### The coupled percolation -/

/-- The endpoint of the edge whose coordinate in the direction of the edge is `0`. -/
def Edge.fst (e : Edge N) : Profile N := e.1.1

/-- The endpoint of the edge whose coordinate in the direction of the edge is `1`. -/
def Edge.snd (e : Edge N) : Profile N := e.1.1.flip e.1.2

theorem edge_fst (e : Edge N) : edge e.fst e.1.2 = e := edge_self e

theorem fst_snd_edge (u : Profile N) (i : Fin N) :
    ((edge u i).fst = u ∧ (edge u i).snd = u.flip i) ∨ ((edge u i).fst = u.flip i ∧ (edge u i).snd = u) := by
  have h := edge_eq_iff.1 (edge_self (edge u i))
  have hi : (edge u i).1.2 = i := rfl
  rcases h.2 with h | h
  · left
    simp only [Edge.fst, Edge.snd, hi]
    exact ⟨h.symm, by rw [← h]⟩
  · right
    simp only [Edge.fst, Edge.snd, hi] at h ⊢
    exact ⟨(Profile.flip_eq_iff _ _ _).1 h.symm, h.symm⟩

theorem arc_fst_snd {o : Orientation N} {e : Edge N} : Arc o e.fst e.snd ↔ o e = 1 := by
  rw [Edge.snd, Edge.fst, arc_flip_iff, Out, edge_self]
  have := e.2
  simp [sgn, this]

theorem arc_snd_fst {o : Orientation N} {e : Edge N} : Arc o e.snd e.fst ↔ o e = -1 := by
  have h : Arc o e.snd e.fst ↔ Arc o (e.1.1.flip e.1.2) ((e.1.1.flip e.1.2).flip e.1.2) := by
    rw [Profile.flip_flip]
    rfl
  rw [h, arc_flip_iff, out_flip_iff, edge_self]
  have := e.2
  simp [sgn, this]

theorem openAdj_snd_fst {c : Edge N → Bool} {e : Edge N} : OpenAdj c e.snd e.fst ↔ c e = true := by
  constructor
  · rintro ⟨i, hi, h⟩
    have h1 : i = e.1.2 := by
      have : e.snd.flip i = e.snd.flip e.1.2 := by rw [← hi, Edge.snd, Profile.flip_flip]; rfl
      exact e.snd.flip_injective this
    subst h1
    rwa [Edge.snd, edge_flip, edge_self] at h
  · intro h
    exact ⟨e.1.2, by simp [Edge.snd, Edge.fst], by rwa [Edge.snd, edge_flip, edge_self]⟩

theorem openAdj_fst_snd {c : Edge N → Bool} {e : Edge N} : OpenAdj c e.fst e.snd ↔ c e = true := by
  rw [← openAdj_snd_fst]
  exact ⟨OpenAdj.symm, OpenAdj.symm⟩

/-- The percolation `ℬ_{k+1}` of the paper. In each step the edges between the explored set and its
complement are updated: such an edge becomes open if and only if it is oriented towards the explored set. -/
noncomputable def coupled (o : Orientation N) (b : Edge N → Bool) : ℕ → Edge N → Bool
  | 0 => b
  | k + 1 => fun e ↦
    if e.fst ∈ explore (Arc o) k ∧ e.snd ∉ explore (Arc o) k then decide (Arc o e.snd e.fst)
    else if e.snd ∈ explore (Arc o) k ∧ e.fst ∉ explore (Arc o) k then decide (Arc o e.fst e.snd)
    else coupled o b k e

/-- The percolation `ℬ_N^β = ℬ_{2^N}`. -/
noncomputable def coupledPercolation (o : Orientation N) (b : Edge N → Bool) : Edge N → Bool :=
  coupled o b (2 ^ N - 1)

/-- The state of an edge that has been updated is not changed later. -/
theorem coupled_of_fst {o : Orientation N} {b : Edge N → Bool} {e : Edge N} {j k : ℕ} (hjk : j < k)
    (h1 : e.fst ∈ explore (Arc o) j) (h2 : e.snd ∉ explore (Arc o) j) :
    coupled o b k e = decide (Arc o e.snd e.fst) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h1' : e.fst ∈ explore (Arc o) k := explore_mono (by omega) h1
    by_cases h3 : e.snd ∈ explore (Arc o) k
    · have hj : j < k := by
        by_contra hc
        exact h2 ((show j = k by omega) ▸ h3)
      simp only [coupled, h1', h3, not_true, and_false, if_false]
      exact ih hj
    · simp only [coupled, h1', h3, not_false_iff, and_true, if_true]

theorem coupled_of_snd {o : Orientation N} {b : Edge N → Bool} {e : Edge N} {j k : ℕ} (hjk : j < k)
    (h1 : e.snd ∈ explore (Arc o) j) (h2 : e.fst ∉ explore (Arc o) j) :
    coupled o b k e = decide (Arc o e.fst e.snd) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h1' : e.snd ∈ explore (Arc o) k := explore_mono (by omega) h1
    by_cases h3 : e.fst ∈ explore (Arc o) k
    · have hj : j < k := by
        by_contra hc
        exact h2 ((show j = k by omega) ▸ h3)
      simp only [coupled, h1', h3, not_true, and_false, if_false]
      exact ih hj
    · simp only [coupled, h1', h3, not_false_iff, and_true, if_true, false_and, if_false]

/-- The state of an edge that is never updated is its initial state. -/
theorem coupled_of_not {o : Orientation N} {b : Edge N → Bool} {e : Edge N} {k : ℕ}
    (h : ∀ j < k, (e.fst ∈ explore (Arc o) j ↔ e.snd ∈ explore (Arc o) j)) : coupled o b k e = b e := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := h k (by omega)
    simp only [coupled, h1, and_not_self_iff, if_false]
    exact ih fun j hj ↦ h j (by omega)

theorem coupled_iff_arc {o : Orientation N} {b : Edge N → Bool} {j k : ℕ} (hjk : j < k) {u v : Profile N}
    (hu : u ∈ explore (Arc o) j) (hv : v ∉ explore (Arc o) j) :
    Arc o v u ↔ OpenAdj (coupled o b k) v u := by
  by_cases hadj : Adj v u
  · obtain ⟨i, rfl⟩ := hadj
    rcases fst_snd_edge v i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h : Arc o (edge v i).fst (edge v i).snd ↔
          OpenAdj (coupled o b k) (edge v i).fst (edge v i).snd := by
        rw [openAdj_fst_snd, coupled_of_snd hjk (by rwa [h2]) (by rwa [h1]), decide_eq_true_iff]
      rwa [h1, h2] at h
    · have h : Arc o (edge v i).snd (edge v i).fst ↔
          OpenAdj (coupled o b k) (edge v i).snd (edge v i).fst := by
        rw [openAdj_snd_fst, coupled_of_fst hjk (by rwa [h1]) (by rwa [h2]), decide_eq_true_iff]
      rwa [h1, h2] at h
  · exact ⟨fun h ↦ absurd h.adj hadj, fun h ↦ absurd h.adj hadj⟩

/-- The exploration of the oriented hypercube is the exploration of the coupled percolation. -/
theorem explore_coupled (o : Orientation N) (b : Edge N → Bool) (k : ℕ) :
    ∀ j ≤ k, explore (OpenAdj (coupled o b k)) j = explore (Arc o) j :=
  explore_congr fun _ hj _ hu _ hv ↦ coupled_iff_arc hj hu hv

/-- Equation (2.1): the component of `0` in the percolation `ℬ_N^β` is the set of the vertices from which
`0` is accessible in the oriented hypercube. -/
theorem cluster_coupledPercolation (o : Orientation N) (b : Edge N → Bool) :
    cluster (coupledPercolation o b) Profile.zero = toZero o := by
  ext v
  rw [mem_cluster, mem_toZero, Acc, ← mem_explore_last, ← explore_coupled o b _ _ le_rfl, mem_explore_last]
  exact ⟨Connected.symm, Connected.symm⟩

/-! ### The law of the coupled percolation -/

/-- The product of two probability vectors. -/
def ProbVec.prod {S S' : Type*} [Fintype S] [Fintype S'] (ρ : ProbVec S) (ρ' : ProbVec S') :
    ProbVec (S × S') where
  w z := ρ.w z.1 * ρ'.w z.2
  nonneg z := mul_nonneg (ρ.nonneg _) (ρ'.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ρ'.sum_eq_one, mul_one, ρ.sum_eq_one]

theorem ProbVec.mass_prod_fst {S S' : Type*} [Fintype S] [Fintype S'] (ρ : ProbVec S) (ρ' : ProbVec S')
    (c : S → Prop) : (ρ.prod ρ').mass (fun z ↦ c z.1) = ρ.mass c := by
  simp only [mass, prod, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sum_mul, ← mul_sum, ρ'.sum_eq_one, mul_one]

theorem ProbVec.mass_prod_snd {S S' : Type*} [Fintype S] [Fintype S'] (ρ : ProbVec S) (ρ' : ProbVec S')
    (c : S' → Prop) : (ρ.prod ρ').mass (fun z ↦ c z.2) = ρ'.mass c := by
  simp only [mass, prod, Fintype.sum_prod_type, mul_assoc, ← mul_sum]
  rw [← sum_mul, ρ.sum_eq_one, one_mul]

/-- The first components of the configurations have the law of the first factor. -/
theorem ProbVec.pr_prod_fst {E S S' : Type*} [Fintype E] [Fintype S] [Fintype S'] (ρ : ProbVec S)
    (ρ' : ProbVec S') (p : (E → S) → Prop) :
    (ρ.prod ρ').pr (fun z : E → S × S' ↦ p fun e ↦ (z e).1) = ρ.pr p :=
  ProbVec.pr_map _ ρ (fun (z : E → S × S') e ↦ (z e).1)
    (ProbVec.pr_comp_eq _ ρ (fun (_ : E) (z : S × S') ↦ z.1) fun _ s ↦ by
    rw [ProbVec.mass_prod_fst ρ ρ' fun t ↦ t = s, ρ.mass_eq]) p

variable {β : ℝ}

/-- For a given percolation `c`, the event `coupled o b k = c` is an intersection of independent events,
one for each edge. -/
def coupledCond (c : Edge N → Bool) (k : ℕ) (e : Edge N) (z : SignType × Bool) : Prop :=
  if ∃ j < k, e.fst ∈ explore (OpenAdj c) j ∧ e.snd ∉ explore (OpenAdj c) j then (z.1 = -1 ↔ c e = true)
  else if ∃ j < k, e.snd ∈ explore (OpenAdj c) j ∧ e.fst ∉ explore (OpenAdj c) j then (z.1 = 1 ↔ c e = true)
  else z.2 = c e

theorem coupled_eq_iff {o : Orientation N} {b c : Edge N → Bool} {k : ℕ} :
    coupled o b k = c ↔ ∀ e, coupledCond c k e (o e, b e) := by
  constructor
  · rintro rfl e
    have hQ := explore_coupled o b k
    rw [coupledCond]
    split_ifs with h1 h2
    · obtain ⟨j, hj, h3, h4⟩ := h1
      rw [hQ j hj.le] at h3 h4
      rw [coupled_of_fst hj h3 h4, decide_eq_true_iff, arc_snd_fst]
    · obtain ⟨j, hj, h3, h4⟩ := h2
      rw [hQ j hj.le] at h3 h4
      rw [coupled_of_snd hj h3 h4, decide_eq_true_iff, arc_fst_snd]
    · refine (coupled_of_not fun j hj ↦ ?_).symm
      push Not at h1 h2
      have h3 := h1 j hj
      have h4 := h2 j hj
      rw [hQ j hj.le] at h3 h4
      exact ⟨h3, h4⟩
  · intro h
    have key : ∀ j < k, ∀ u ∈ explore (OpenAdj c) j, ∀ v ∉ explore (OpenAdj c) j,
        (OpenAdj c v u ↔ Arc o v u) := by
      intro j hj u hu v hv
      by_cases hadj : Adj v u
      · obtain ⟨i, rfl⟩ := hadj
        have h1 := h (edge v i)
        rcases fst_snd_edge v i with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · -- `v` is the first endpoint
          rw [coupledCond, if_neg, if_pos] at h1
          · rw [← openAdj_fst_snd, ← arc_fst_snd, e1, e2] at h1
            exact h1.symm
          · exact ⟨j, hj, by rwa [e2], by rwa [e1]⟩
          · rintro ⟨j', hj', h3, h4⟩
            rw [e1] at h3
            rw [e2] at h4
            rcases le_total j j' with hle | hle
            · exact h4 (explore_mono hle hu)
            · exact hv (explore_mono hle h3)
        · rw [coupledCond, if_pos] at h1
          · rw [← openAdj_snd_fst, ← arc_snd_fst, e1, e2] at h1
            exact h1.symm
          · exact ⟨j, hj, by rwa [e1], by rwa [e2]⟩
      · exact ⟨fun h ↦ absurd h.adj hadj, fun h ↦ absurd h.adj hadj⟩
    have hQ : ∀ j ≤ k, explore (Arc o) j = explore (OpenAdj c) j := explore_congr key
    ext1 e
    have h1 := h e
    rw [coupledCond] at h1
    split_ifs at h1 with h2 h3
    · obtain ⟨j, hj, h4, h5⟩ := h2
      rw [← hQ j hj.le] at h4 h5
      rw [coupled_of_fst hj h4 h5, Bool.eq_iff_iff, decide_eq_true_iff, arc_snd_fst]
      exact h1
    · obtain ⟨j, hj, h4, h5⟩ := h3
      rw [← hQ j hj.le] at h4 h5
      rw [coupled_of_snd hj h4 h5, Bool.eq_iff_iff, decide_eq_true_iff, arc_fst_snd]
      exact h1
    · rw [← h1]
      refine coupled_of_not fun j hj ↦ ?_
      push Not at h2 h3
      rw [hQ j hj.le]
      exact ⟨h2 j hj, h3 j hj⟩

/-- Each `ℬ_k` is a bond percolation with parameter `β`. -/
theorem pr_coupled_eq (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (k : ℕ) (c : Edge N → Bool) :
    ((signLaw β h0 h1).prod (bernoulli β h0 (by linarith))).pr
      (fun z : Edge N → SignType × Bool ↦ coupled (fun e ↦ (z e).1) (fun e ↦ (z e).2) k = c) =
      (bernoulli β h0 (by linarith)).wt c := by
  have h := ProbVec.pr_forall_mem ((signLaw β h0 h1).prod (bernoulli β h0 (by linarith)))
    (univ : Finset (Edge N)) (coupledCond c k)
  simp only [mem_univ, true_imp_iff] at h
  rw [ProbVec.pr_congr _ (q := fun z ↦ ∀ e, coupledCond c k e (z e)) fun z ↦ coupled_eq_iff, h]
  refine prod_congr rfl fun e _ ↦ ?_
  have hneg : (signLaw β h0 h1).mass (fun s ↦ s = -1) = β := by
    simpa [sgn] using mass_out h0 h1 true
  have hpos : (signLaw β h0 h1).mass (fun s ↦ s = 1) = β := by
    simpa [sgn] using mass_out h0 h1 false
  have hiff : ∀ a : SignType, (signLaw β h0 h1).mass (fun s ↦ s = a) = β →
      (signLaw β h0 h1).mass (fun s ↦ s = a ↔ c e = true) = (bernoulli β h0 (by linarith)).w (c e) := by
    intro a ha
    cases c e
    · simp only [Bool.false_eq_true, iff_false, bernoulli, if_false]
      rw [ProbVec.mass_not, ha]
    · simp only [iff_true, bernoulli, if_true]
      exact ha
  by_cases h2 : ∃ j < k, e.fst ∈ explore (OpenAdj c) j ∧ e.snd ∉ explore (OpenAdj c) j
  · have h4 : coupledCond c k e = fun z ↦ (z.1 = -1 ↔ c e = true) := by
      ext z
      rw [coupledCond, if_pos h2]
    rw [h4, ProbVec.mass_prod_fst _ _ fun s ↦ (s = -1 ↔ c e = true), hiff _ hneg]
  · by_cases h3 : ∃ j < k, e.snd ∈ explore (OpenAdj c) j ∧ e.fst ∉ explore (OpenAdj c) j
    · have h4 : coupledCond c k e = fun z ↦ (z.1 = 1 ↔ c e = true) := by
        ext z
        rw [coupledCond, if_neg h2, if_pos h3]
      rw [h4, ProbVec.mass_prod_fst _ _ fun s ↦ (s = 1 ↔ c e = true), hiff _ hpos]
    · have h4 : coupledCond c k e = fun z ↦ z.2 = c e := by
        ext z
        rw [coupledCond, if_neg h2, if_neg h3]
      rw [h4, ProbVec.mass_prod_snd _ _ fun s ↦ s = c e, ProbVec.mass_eq]

/-- The percolation `ℬ_N^β` is a bond percolation with parameter `β`. -/
theorem pr_coupledPercolation (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (p : (Edge N → Bool) → Prop) :
    ((signLaw β h0 h1).prod (bernoulli β h0 (by linarith))).pr
      (fun z : Edge N → SignType × Bool ↦ p (coupledPercolation (fun e ↦ (z e).1) fun e ↦ (z e).2)) =
      (bernoulli β h0 (by linarith)).pr p :=
  ProbVec.pr_map _ _ (fun (z : Edge N → SignType × Bool) ↦
    coupledPercolation (fun e ↦ (z e).1) fun e ↦ (z e).2) (pr_coupled_eq h0 h1 _) p

/-- The set of the vertices from which `0` is accessible has the law of the component of `0` in the
percolation. -/
theorem pr_toZero (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (p : Finset (Profile N) → Prop) :
    (signLaw β h0 h1).pr (fun o : Orientation N ↦ p (toZero o)) =
      (bernoulli β h0 (by linarith)).pr fun b : Edge N → Bool ↦ p (cluster b Profile.zero) := by
  rw [← pr_coupledPercolation h0 h1, ← ProbVec.pr_prod_fst (signLaw β h0 h1) (bernoulli β h0 (by linarith))]
  exact ProbVec.pr_congr _ fun z ↦ by rw [cluster_coupledPercolation]

/-- The sets of the vertices from which `0` is accessible, and that are accessible from `0`, have the same
law. -/
theorem pr_fromZero (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (p : Finset (Profile N) → Prop) :
    (signLaw β h0 h1).pr (fun o : Orientation N ↦ p (fromZero o)) =
      (signLaw β h0 h1).pr fun o : Orientation N ↦ p (toZero o) := by
  rw [← pr_neg h0 h1 fun o ↦ p (toZero o)]
  exact ProbVec.pr_congr _ fun o ↦ by rw [toZero_neg]

end RandomGames
