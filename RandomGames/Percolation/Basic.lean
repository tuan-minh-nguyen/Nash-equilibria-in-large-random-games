module

public import RandomGames.Cube.LowDegree

/-! # Bond percolation on the hypercube

* `bernoulli β`: the law of the state of an edge, which is open with probability `β` (Definition 2.1).
* `OpenAdj b`, `cluster b u`: the open edges and the connected component of `u`.
* `pr_not_connected_le`: with high probability, two neighbours of high degree are connected. Between the
  open edges at the two vertices there are many disjoint paths with three edges.
* `connected_of_high`: if this holds and if each ball of radius three contains few vertices of low degree,
  then all vertices of high degree lie in the same component.
-/

@[expose] public section

open Finset Filter
open scoped Classical

namespace RandomGames

variable {N : ℕ}

/-- The law of the state of an edge: `true` (open) with probability `β`, `false` (closed) otherwise. -/
def bernoulli (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : ProbVec Bool where
  w b := if b then β else 1 - β
  nonneg b := by cases b <;> simp [h0, h1]
  sum_eq_one := by simp

/-- Two vertices are joined by an open edge. -/
def OpenAdj (b : Edge N → Bool) (u v : Profile N) : Prop := ∃ i, v = u.flip i ∧ b (edge u i) = true

theorem OpenAdj.symm {b : Edge N → Bool} {u v : Profile N} (h : OpenAdj b u v) : OpenAdj b v u := by
  obtain ⟨i, rfl, hi⟩ := h
  exact ⟨i, by simp, by simpa using hi⟩

theorem OpenAdj.adj {b : Edge N → Bool} {u v : Profile N} (h : OpenAdj b u v) : Adj u v := by
  obtain ⟨i, rfl, _⟩ := h
  exact adj_flip u i

/-- `u` and `v` lie in the same connected component. -/
def Connected (b : Edge N → Bool) (u v : Profile N) : Prop := Relation.ReflTransGen (OpenAdj b) u v

theorem Connected.refl (b : Edge N → Bool) (u : Profile N) : Connected b u u :=
  Relation.ReflTransGen.refl

theorem Connected.trans {b : Edge N → Bool} {u v w : Profile N} (h : Connected b u v)
    (h' : Connected b v w) : Connected b u w := Relation.ReflTransGen.trans h h'

theorem Connected.symm {b : Edge N → Bool} {u v : Profile N} (h : Connected b u v) :
    Connected b v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.head h.symm ih

theorem connected_flip {b : Edge N → Bool} {u : Profile N} {i : Fin N} (h : b (edge u i) = true) :
    Connected b u (u.flip i) := .single ⟨i, rfl, h⟩

/-- The connected component of `u`. -/
noncomputable def cluster (b : Edge N → Bool) (u : Profile N) : Finset (Profile N) :=
  univ.filter (Connected b u)

@[simp] theorem mem_cluster {b : Edge N → Bool} {u v : Profile N} : v ∈ cluster b u ↔ Connected b u v := by
  simp [cluster]

/-- The number of open edges at `v`. -/
noncomputable def openDeg (b : Edge N → Bool) (v : Profile N) : ℕ :=
  deg (fun _ _ s ↦ s = true) b v

theorem mass_closed {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    (bernoulli β h0 h1).mass (fun s ↦ ¬s = true) = 1 - β := by
  simp [ProbVec.mass, bernoulli, ind]

theorem mass_open {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    (bernoulli β h0 h1).mass (fun s ↦ s = true) = β := by
  simp [ProbVec.mass, bernoulli, ind]

/-! ### Two neighbours of high degree -/

/-- The three edges of the path from `x^(i)` to `x^(a)(j)` through `x^(i)(j)` and `x^(i)(j)(a)`. -/
def pathEdges (x : Profile N) (a : Fin N) (z : Fin N × Fin N) : Finset (Edge N) :=
  {edge (x.flip z.1) z.2, edge ((x.flip z.1).flip z.2) a, edge ((x.flip a).flip z.2) z.1}

theorem card_pathEdges {x : Profile N} {a : Fin N} {z : Fin N × Fin N} (h1 : z.1 ≠ z.2) (h2 : z.1 ≠ a)
    (h3 : z.2 ≠ a) : #(pathEdges x a z) = 3 := by
  rw [pathEdges, card_eq_three]
  exact ⟨_, _, _, fun h ↦ h3 (edge_dir h), fun h ↦ h1 (edge_dir h).symm, fun h ↦ h2 (edge_dir h).symm, rfl⟩

theorem disjoint_pathEdges {x : Profile N} {a : Fin N} {A B : Finset (Fin N)} (hA : a ∉ A) (hB : a ∉ B)
    (hAB : Disjoint A B) : ((A ×ˢ B : Finset (Fin N × Fin N)) : Set (Fin N × Fin N)).PairwiseDisjoint
      (pathEdges x a) := by
  rintro ⟨i, j⟩ hz ⟨i', j'⟩ hw hne
  simp only [coe_product, Set.mem_prod, mem_coe] at hz hw
  obtain ⟨hi, hj⟩ := hz
  obtain ⟨hi', hj'⟩ := hw
  have ne : ∀ {k l}, k ∈ A → l ∈ B → k ≠ l := fun hk hl h ↦ disjoint_left.1 hAB hk (h ▸ hl)
  have neA : ∀ {k}, k ∈ A → k ≠ a := fun hk h ↦ hA (h ▸ hk)
  have neB : ∀ {k}, k ∈ B → k ≠ a := fun hk h ↦ hB (h ▸ hk)
  rw [Function.onFun, disjoint_left]
  intro e he he'
  simp only [pathEdges, mem_insert, mem_singleton] at he he'
  apply hne
  rcases he with rfl | rfl | rfl <;> rcases he' with h | h | h
  · obtain ⟨rfl, h | h⟩ := edge_eq_iff.1 h
    · rw [Profile.flip_inj] at h
      rw [h]
    · have := congrFun h j
      simp [Profile.flip_of_ne _ (ne hi' hj).symm, Profile.flip_of_ne _ (ne hi hj).symm] at this
  · exact absurd (edge_dir h) (neB hj)
  · exact absurd (edge_dir h).symm (ne hi' hj)
  · exact absurd (edge_dir h).symm (neB hj')
  · obtain ⟨-, h | h⟩ := edge_eq_iff.1 h
    · have h1 : i' = i := by
        by_contra hii
        have := congrFun h i
        simp [Profile.flip_of_ne _ (ne hi hj), Profile.flip_of_ne _ (ne hi hj'),
          Profile.flip_of_ne _ (Ne.symm hii)] at this
      subst h1
      rw [Profile.flip_inj] at h
      rw [h]
    · have := congrFun h a
      simp [Profile.flip_of_ne _ (neA hi).symm, Profile.flip_of_ne _ (neA hi').symm,
        Profile.flip_of_ne _ (neB hj).symm, Profile.flip_of_ne _ (neB hj').symm] at this
  · exact absurd (edge_dir h).symm (neA hi')
  · exact absurd (edge_dir h) (ne hi hj')
  · exact absurd (edge_dir h) (neA hi)
  · obtain ⟨rfl, h | h⟩ := edge_eq_iff.1 h
    · rw [Profile.flip_inj] at h
      rw [h]
    · have := congrFun h i
      simp [Profile.flip_of_ne _ (ne hi hj), Profile.flip_of_ne _ (ne hi hj'),
        Profile.flip_of_ne _ (neA hi)] at this

/-- The probability that none of the paths with three edges between `A` and `B` is open. -/
theorem pr_forall_not_open {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (x : Profile N) {a : Fin N}
    {A B : Finset (Fin N)} (hA : a ∉ A) (hB : a ∉ B) (hAB : Disjoint A B) :
    (bernoulli β h0 h1).pr (fun b ↦ ∀ z ∈ A ×ˢ B, ¬∀ e ∈ pathEdges x a z, b e = true) =
      (1 - β ^ 3) ^ (#A * #B) := by
  rw [ProbVec.pr_forall_disjoint _ _ (pathEdges x a) (disjoint_pathEdges hA hB hAB)]
  · rw [← card_product, ← prod_const]
    refine prod_congr rfl fun z hz ↦ ?_
    rw [mem_product] at hz
    rw [ProbVec.pr_not, ProbVec.pr_forall_mem _ _ fun _ s ↦ s = true, prod_const, mass_open,
      card_pathEdges (fun h ↦ disjoint_left.1 hAB hz.1 (h ▸ hz.2)) (fun h ↦ hA (by rw [← h]; exact hz.1))
        fun h ↦ hB (by rw [← h]; exact hz.2)]
  · intro z _ b b' h
    refine propext (not_congr (forall₂_congr fun e he ↦ ?_))
    rw [h e he]

/-- The probability that there are two neighbours that have more than `2 k` open edges and are not
connected. -/
theorem pr_not_connected_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {K k : ℕ} (hk : 2 * k ≤ K) :
    (bernoulli β h0 h1).pr (fun b : Edge N → Bool ↦ ∃ x a, K < openDeg b x ∧
      K < openDeg b (x.flip a) ∧ ¬Connected b x (x.flip a)) ≤
      2 ^ N * (N * (2 ^ N * (2 ^ N * (1 - β ^ 3) ^ (k * k)))) := by
  have hβ : 0 ≤ 1 - β ^ 3 := by linarith [pow_le_one₀ (n := 3) h0 h1]
  let P : Finset (Fin N) → Finset (Fin N) → Fin N → Prop := fun A B a ↦
    #A = k ∧ #B = k ∧ a ∉ A ∧ a ∉ B ∧ Disjoint A B
  have h : ∀ b : Edge N → Bool, (∃ x a, K < openDeg b x ∧ K < openDeg b (x.flip a) ∧
      ¬Connected b x (x.flip a)) → ∃ x ∈ (univ : Finset (Profile N)), ∃ a ∈ (univ : Finset (Fin N)),
      ∃ A ∈ (univ : Finset (Finset (Fin N))), ∃ B ∈ (univ : Finset (Finset (Fin N))),
        P A B a ∧ ∀ z ∈ A ×ˢ B, ¬∀ e ∈ pathEdges x a z, b e = true := by
    rintro b ⟨x, a, hx, hy, hc⟩
    refine ⟨x, mem_univ x, a, mem_univ a, ?_⟩
    let D : Profile N → Finset (Fin N) := fun v ↦ univ.filter fun i ↦ b (edge v i) = true
    have hD : ∀ v, openDeg b v = #(D v) := fun v ↦ by simp only [openDeg, deg, D]
    have hx' : K < #(D x) := hD x ▸ hx
    have hy' : K < #(D (x.flip a)) := hD (x.flip a) ▸ hy
    obtain ⟨A, hA, hAk⟩ : ∃ A ⊆ (D x).erase a, #A = k :=
      exists_subset_card_eq (by have := pred_card_le_card_erase (s := D x) (a := a); omega)
    obtain ⟨B, hB, hBk⟩ : ∃ B ⊆ (D (x.flip a)).erase a \ A, #B = k := by
      refine exists_subset_card_eq ?_
      have h2 := pred_card_le_card_erase (s := D (x.flip a)) (a := a)
      have h3 := le_card_sdiff A ((D (x.flip a)).erase a)
      omega
    refine ⟨A, mem_univ A, B, mem_univ B, ⟨hAk, hBk, fun h ↦ by simpa using hA h, fun h ↦ by simpa using hB h,
      disjoint_left.2 fun i hi hi' ↦ (Finset.mem_sdiff.1 (hB hi')).2 hi⟩, ?_⟩
    rintro ⟨i, j⟩ hz ho
    rw [mem_product] at hz
    simp only [pathEdges, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at ho
    apply hc
    have hi : b (edge x i) = true := (mem_filter.1 (mem_of_mem_erase (hA hz.1))).2
    have hj : b (edge (x.flip a) j) = true :=
      (mem_filter.1 (mem_of_mem_erase (Finset.mem_sdiff.1 (hB hz.2)).1)).2
    have h4 : ((x.flip i).flip j).flip a = ((x.flip a).flip j).flip i := by
      rw [Profile.flip_comm (x.flip i), Profile.flip_comm x i a, Profile.flip_comm (x.flip a) i j]
    refine (connected_flip hi).trans ((connected_flip ho.1).trans ((connected_flip ho.2.1).trans ?_))
    rw [h4]
    exact (connected_flip ho.2.2).symm.trans (connected_flip hj).symm
  refine (ProbVec.pr_mono _ h).trans ?_
  refine (ProbVec.pr_exists_le_card_mul (c := N * (2 ^ N * (2 ^ N * (1 - β ^ 3) ^ (k * k)))) _ _ _
    fun x _ ↦ ?_).trans_eq (by rw [card_univ, card_profile]; push_cast; ring)
  refine (ProbVec.pr_exists_le_card_mul (c := 2 ^ N * (2 ^ N * (1 - β ^ 3) ^ (k * k))) _ _ _
    fun a _ ↦ ?_).trans_eq (by rw [card_univ, Fintype.card_fin])
  refine (ProbVec.pr_exists_le_card_mul (c := 2 ^ N * (1 - β ^ 3) ^ (k * k)) _ _ _
    fun A _ ↦ ?_).trans_eq (by rw [card_univ, Fintype.card_finset, Fintype.card_fin]; push_cast; ring)
  refine (ProbVec.pr_exists_le_card_mul (c := (1 - β ^ 3) ^ (k * k)) _ _ _
    fun B _ ↦ ?_).trans_eq (by rw [card_univ, Fintype.card_finset, Fintype.card_fin]; push_cast; ring)
  by_cases hP : P A B a
  · obtain ⟨hAk, hBk, hA, hB, hAB⟩ := id hP
    refine (ProbVec.pr_mono _ fun b hb ↦ hb.2).trans_eq ?_
    rw [pr_forall_not_open h0 h1 x hA hB hAB, hAk, hBk]
  · refine (ProbVec.pr_mono _ fun b hb ↦ hP hb.1).trans ?_
    rw [ProbVec.pr_false]
    positivity

/-! ### All vertices of high degree are connected -/

theorem flip_induction {P : Profile N → Prop} {x : Profile N} (hx : P x)
    (h : ∀ w a, P w → P (w.flip a)) (w : Profile N) : P w := by
  induction hd : hammingDist w x using Nat.strong_induction_on generalizing w with
  | _ d ih =>
    by_cases hw : w = x
    · rwa [hw]
    · obtain ⟨i, hi⟩ := exists_flip_closer hw
      have := h _ i (ih _ (by omega) (w.flip i) rfl)
      rwa [Profile.flip_flip] at this

/-- If each ball of radius three contains at most `m` vertices outside of `H`, if two neighbours in `H`
are always connected and if `m + 2 < N`, then all vertices of `H` are connected. -/
theorem connected_of_high {b : Edge N → Bool} {H : Profile N → Prop} [DecidablePred H] {m : ℕ}
    (hN : m + 2 < N)
    (h1 : ∀ v, #((ball 3 v).filter fun u ↦ ¬H u) ≤ m)
    (h2 : ∀ x a, H x → H (x.flip a) → Connected b x (x.flip a)) {x y : Profile N} (hx : H x) (hy : H y) :
    Connected b x y := by
  -- each vertex of `H` in the ball of radius one around `w` is connected to `x`
  have key : ∀ w, ∀ h, H h → hammingDist h w ≤ 1 → Connected b x h := by
    refine flip_induction (x := x) (fun h hh hd ↦ ?_) fun w a ih h hh hd ↦ ?_
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with h0 | h0
      · rw [hammingDist_eq_zero.1 h0]
        exact .refl b x
      · obtain ⟨i, rfl⟩ := adj_iff_hammingDist.2 (hammingDist_comm h x ▸ h0)
        exact h2 x i hx hh
    · -- `h = w^(a)` or `h = w^(a)(c)`
      obtain ⟨c, hc⟩ : ∃ c, h = w.flip a ∨ h = (w.flip a).flip c := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with h0 | h0
        · exact ⟨a, .inl (hammingDist_eq_zero.1 h0)⟩
        · obtain ⟨i, hi⟩ := adj_iff_hammingDist.2 (hammingDist_comm h _ ▸ h0)
          exact ⟨i, .inr hi⟩
      -- a direction `i` such that the three shifted vertices belong to `H`
      obtain ⟨i, hi1, hi2, hi3⟩ : ∃ i, H (w.flip i) ∧ H ((w.flip i).flip a) ∧ H (h.flip i) := by
        by_contra hcon
        push Not at hcon
        have hbad : ∀ i ∈ (univ : Finset (Fin N)) \ {a, c}, ∃ u ∈ (ball 3 w).filter fun u ↦ ¬H u,
            u i ≠ w i ∧ ∀ j ∉ ({a, c, i} : Finset (Fin N)), u j = w j := by
          intro i hi
          simp only [Finset.mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hi
          have d1 : hammingDist (w.flip i) w ≤ 1 := by rw [hammingDist_comm, hammingDist_flip_self]
          have d2 : hammingDist ((w.flip i).flip a) w ≤ 2 := by
            have := hammingDist_flip_le (w.flip i) w a; omega
          by_cases c1 : H (w.flip i)
          · by_cases c2 : H ((w.flip i).flip a)
            · refine ⟨h.flip i, mem_filter.2 ⟨mem_ball.2 ?_, hcon i c1 c2⟩, ?_, ?_⟩
              · have e1 := hammingDist_flip_le h w i
                have e2 := hammingDist_triangle h (w.flip a) w
                rw [hammingDist_comm (w.flip a) w, hammingDist_flip_self] at e2
                omega
              · rcases hc with rfl | rfl <;> simp [Profile.flip_of_ne _ hi.1, Profile.flip_of_ne _ hi.2]
              · intro j hj
                simp only [mem_insert, mem_singleton, not_or] at hj
                rcases hc with rfl | rfl <;>
                  simp [Profile.flip_of_ne _ hj.1, Profile.flip_of_ne _ hj.2.1, Profile.flip_of_ne _ hj.2.2]
            · refine ⟨(w.flip i).flip a, mem_filter.2 ⟨mem_ball.2 (by omega), c2⟩, ?_, ?_⟩
              · simp [Profile.flip_of_ne _ hi.1]
              · intro j hj
                simp only [mem_insert, mem_singleton, not_or] at hj
                simp [Profile.flip_of_ne _ hj.1, Profile.flip_of_ne _ hj.2.2]
          · refine ⟨w.flip i, mem_filter.2 ⟨mem_ball.2 (by omega), c1⟩, by simp, ?_⟩
            intro j hj
            simp only [mem_insert, mem_singleton, not_or] at hj
            simp [Profile.flip_of_ne _ hj.2.2]
        choose! f hf1 hf2 hf3 using hbad
        have hinj : Set.InjOn f ((univ : Finset (Fin N)) \ {a, c} : Finset (Fin N)) := by
          intro i hi j hj hij
          by_contra hne
          refine hf2 i hi ?_
          rw [hij]
          refine hf3 j hj i ?_
          rw [mem_coe, Finset.mem_sdiff] at hi
          simp only [mem_insert, mem_singleton, not_or] at hi ⊢
          exact ⟨hi.2.1, hi.2.2, hne⟩
        have h3 := card_le_card_of_injOn f hf1 hinj
        have h4 := le_card_sdiff {a, c} (univ : Finset (Fin N))
        have h5 : #({a, c} : Finset (Fin N)) ≤ 2 := card_le_two
        have h6 := h1 w
        rw [card_univ, Fintype.card_fin] at h4
        omega
      have s1 : Connected b x (w.flip i) :=
        ih _ hi1 (by rw [hammingDist_comm, hammingDist_flip_self])
      have s2 : Connected b x ((w.flip i).flip a) := s1.trans (h2 _ a hi1 hi2)
      have s3 : Connected b x (h.flip i) := by
        rcases hc with rfl | rfl
        · rwa [Profile.flip_comm]
        · have e : ((w.flip a).flip c).flip i = ((w.flip i).flip a).flip c := by
            rw [Profile.flip_comm (w.flip a) c i, Profile.flip_comm w a i]
          rw [e] at hi3 ⊢
          exact s2.trans (h2 _ c hi2 hi3)
      exact s3.trans (h2 h i hh hi3).symm
  exact key y y hy (by simp)

end RandomGames
