module

public import Mathlib

/-! # Product probabilities on finite configuration spaces

The orientations of the edges of the hypercube, and the states of the edges of a bond percolation, are
independent and take finitely many values. For fixed `N` all their events are therefore subsets of a
finite set `E → S`, with the product weight `∏ e, ρ (x e)`.

* `ProbVec S`: a probability vector `ρ` on the finite set `S`.
* `ProbVec.wt`, `ProbVec.ex`, `ProbVec.pr`: the weight of a configuration, expectations and
  probabilities for the product of the vectors `ρ`.
* `ProbVec.pr_forall`: the probability that finitely many edges satisfy one condition each.
* `ProbVec.ex_resample`: resampling the coordinates in a set `F` does not change an expectation.
* `ProbVec.ex_mul`, `ProbVec.pr_and`, `ProbVec.pr_forall_disjoint`: independence of functions and events
  that depend on disjoint sets of coordinates.
* `ProbVec.ex_comp`: the law of the image of a configuration.
-/

@[expose] public section

open Finset
open scoped Classical

namespace RandomGames

/-- The indicator of a proposition. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := if_pos h

theorem ind_neg {p : Prop} (h : ¬p) : ind p = 0 := if_neg h

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases h : p <;> simp [ind, h]

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases h : p <;> simp [ind, h]

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]
    exact ind_nonneg q

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

theorem ind_forall_mem {ι : Type*} (J : Finset ι) (p : ι → Prop) :
    ind (∀ j ∈ J, p j) = ∏ j ∈ J, ind (p j) := by
  by_cases h : ∀ j ∈ J, p j
  · rw [ind_pos h, prod_eq_one fun j hj ↦ ind_pos (h j hj)]
  · rw [ind_neg h]
    push Not at h
    obtain ⟨j, hj, hc⟩ := h
    exact (prod_eq_zero hj (ind_neg hc)).symm

/-- A probability vector on a finite set. -/
structure ProbVec (S : Type*) [Fintype S] where
  /-- The weights. -/
  w : S → ℝ
  nonneg : ∀ s, 0 ≤ w s
  sum_eq_one : ∑ s, w s = 1

namespace ProbVec

variable {E S S' : Type*} [Fintype E] [Fintype S] [Fintype S'] (ρ : ProbVec S)

/-- The probability that a single coordinate satisfies `c`. -/
noncomputable def mass (c : S → Prop) : ℝ := ∑ s, ρ.w s * ind (c s)

/-- The weight of a configuration. -/
noncomputable def wt (x : E → S) : ℝ := ∏ e, ρ.w (x e)

/-- The expectation of a function of the configuration. -/
noncomputable def ex (f : (E → S) → ℝ) : ℝ := ∑ x, ρ.wt x * f x

/-- The probability of an event. -/
noncomputable def pr (p : (E → S) → Prop) : ℝ := ρ.ex fun x ↦ ind (p x)

theorem mass_nonneg (c : S → Prop) : 0 ≤ ρ.mass c :=
  sum_nonneg fun s _ ↦ mul_nonneg (ρ.nonneg s) (ind_nonneg _)

theorem mass_mono {c d : S → Prop} (h : ∀ s, c s → d s) : ρ.mass c ≤ ρ.mass d :=
  sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (ind_mono (h s)) (ρ.nonneg s)

theorem mass_true : ρ.mass (fun _ ↦ True) = 1 := by simp [mass, ind, ρ.sum_eq_one]

theorem mass_le_one (c : S → Prop) : ρ.mass c ≤ 1 :=
  (ρ.mass_mono fun _ _ ↦ trivial).trans_eq ρ.mass_true

theorem mass_not (c : S → Prop) : ρ.mass (fun s ↦ ¬c s) = 1 - ρ.mass c := by
  rw [eq_sub_iff_add_eq, ← ρ.sum_eq_one, mass, mass, ← sum_add_distrib]
  exact sum_congr rfl fun s _ ↦ by by_cases h : c s <;> simp [ind, h]

theorem mass_eq (s : S) : ρ.mass (fun t ↦ t = s) = ρ.w s := by simp [mass, ind]

theorem wt_nonneg (x : E → S) : 0 ≤ ρ.wt x := prod_nonneg fun _ _ ↦ ρ.nonneg _

theorem sum_wt : ∑ x : E → S, ρ.wt x = 1 := by
  have h := Finset.prod_univ_sum (fun _ : E ↦ (Finset.univ : Finset S)) fun _ s ↦ ρ.w s
  rw [Fintype.piFinset_univ] at h
  simp only [wt, ← h, ρ.sum_eq_one, prod_const_one]

theorem ex_const (c : ℝ) : ρ.ex (fun _ : E → S ↦ c) = c := by
  rw [ex, ← sum_mul, sum_wt, one_mul]

theorem ex_mono {f g : (E → S) → ℝ} (h : ∀ x, f x ≤ g x) : ρ.ex f ≤ ρ.ex g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (ρ.wt_nonneg x)

theorem ex_nonneg {f : (E → S) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ ρ.ex f :=
  sum_nonneg fun x _ ↦ mul_nonneg (ρ.wt_nonneg x) (h x)

theorem ex_add (f g : (E → S) → ℝ) : ρ.ex (fun x ↦ f x + g x) = ρ.ex f + ρ.ex g := by
  simp only [ex, mul_add, sum_add_distrib]

theorem ex_sub (f g : (E → S) → ℝ) : ρ.ex (fun x ↦ f x - g x) = ρ.ex f - ρ.ex g := by
  simp only [ex, mul_sub, sum_sub_distrib]

theorem ex_const_mul (c : ℝ) (f : (E → S) → ℝ) : ρ.ex (fun x ↦ c * f x) = c * ρ.ex f := by
  simp only [ex, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

theorem ex_mul_const (c : ℝ) (f : (E → S) → ℝ) : ρ.ex (fun x ↦ f x * c) = ρ.ex f * c := by
  simp only [mul_comm _ c, ex_const_mul]

theorem ex_sum {ι : Type*} (s : Finset ι) (f : ι → (E → S) → ℝ) :
    ρ.ex (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, ρ.ex (f i) := by
  simp only [ex, mul_sum]
  exact sum_comm

theorem ex_congr {f g : (E → S) → ℝ} (h : ∀ x, f x = g x) : ρ.ex f = ρ.ex g := by
  rw [funext h]

theorem pr_nonneg (p : (E → S) → Prop) : 0 ≤ ρ.pr p := ρ.ex_nonneg fun _ ↦ ind_nonneg _

theorem pr_mono {p q : (E → S) → Prop} (h : ∀ x, p x → q x) : ρ.pr p ≤ ρ.pr q :=
  ρ.ex_mono fun x ↦ ind_mono (h x)

theorem pr_congr {p q : (E → S) → Prop} (h : ∀ x, p x ↔ q x) : ρ.pr p = ρ.pr q := by
  rw [show p = q from funext fun x ↦ propext (h x)]

theorem pr_true : ρ.pr (fun _ : E → S ↦ True) = 1 := by simp [pr, ind, ex_const]

theorem pr_false : ρ.pr (fun _ : E → S ↦ False) = 0 := by simp [pr, ind, ex_const]

theorem pr_le_one (p : (E → S) → Prop) : ρ.pr p ≤ 1 :=
  (ρ.pr_mono fun _ _ ↦ trivial).trans_eq ρ.pr_true

theorem pr_not (p : (E → S) → Prop) : ρ.pr (fun x ↦ ¬p x) = 1 - ρ.pr p := by
  rw [eq_sub_iff_add_eq, pr, pr, ← ex_add]
  refine (ρ.ex_congr fun x ↦ ?_).trans (ρ.ex_const 1)
  by_cases h : p x <;> simp [ind, h]

theorem pr_or_le (p q : (E → S) → Prop) : ρ.pr (fun x ↦ p x ∨ q x) ≤ ρ.pr p + ρ.pr q := by
  rw [pr, pr, pr, ← ex_add]
  refine ρ.ex_mono fun x ↦ ?_
  by_cases hp : p x <;> by_cases hq : q x <;> simp [ind, hp, hq]

/-- The union bound. -/
theorem pr_exists_le {ι : Type*} (s : Finset ι) (p : ι → (E → S) → Prop) :
    ρ.pr (fun x ↦ ∃ i ∈ s, p i x) ≤ ∑ i ∈ s, ρ.pr (p i) := by
  simp only [pr]
  rw [← ex_sum]
  refine ρ.ex_mono fun x ↦ ?_
  by_cases h : ∃ i ∈ s, p i x
  · obtain ⟨i, hi, hp⟩ := h
    rw [ind_pos ⟨i, hi, hp⟩, ← ind_pos hp]
    exact single_le_sum (f := fun i ↦ ind (p i x)) (fun j _ ↦ ind_nonneg _) hi
  · rw [ind_neg h]
    exact sum_nonneg fun j _ ↦ ind_nonneg _

/-- The union bound with the same estimate for all events. -/
theorem pr_exists_le_card_mul {ι : Type*} (s : Finset ι) (p : ι → (E → S) → Prop) {c : ℝ}
    (h : ∀ i ∈ s, ρ.pr (p i) ≤ c) : ρ.pr (fun x ↦ ∃ i ∈ s, p i x) ≤ #s * c := by
  refine (ρ.pr_exists_le s p).trans ((sum_le_sum h).trans ?_)
  rw [sum_const, nsmul_eq_mul]

/-- Markov's inequality. -/
theorem pr_le_ex {p : (E → S) → Prop} {f : (E → S) → ℝ} (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, p x → 1 ≤ f x) :
    ρ.pr p ≤ ρ.ex f := by
  refine ρ.ex_mono fun x ↦ ?_
  by_cases hp : p x
  · rw [ind_pos hp]
    exact h x hp
  · rw [ind_neg hp]
    exact h0 x

/-- The expectation of a product of functions of single coordinates. -/
theorem ex_prod (f : E → S → ℝ) : ρ.ex (fun x ↦ ∏ e, f e (x e)) = ∏ e, ∑ s, ρ.w s * f e s := by
  have h := Finset.prod_univ_sum (fun _ : E ↦ (Finset.univ : Finset S)) fun e s ↦ ρ.w s * f e s
  rw [Fintype.piFinset_univ] at h
  simp only [ex, wt, ← prod_mul_distrib, h]

/-- The probability that each edge in `F` satisfies its own condition. -/
theorem pr_forall_mem (F : Finset E) (c : E → S → Prop) :
    ρ.pr (fun x ↦ ∀ e ∈ F, c e (x e)) = ∏ e ∈ F, ρ.mass (c e) := by
  have h : ∀ x : E → S, ind (∀ e ∈ F, c e (x e)) = ∏ e, ind (e ∈ F → c e (x e)) := fun x ↦ by
    simpa using ind_forall_mem univ fun e ↦ e ∈ F → c e (x e)
  rw [pr, ρ.ex_congr h, ρ.ex_prod fun e s ↦ ind (e ∈ F → c e s), ← prod_subset (subset_univ F)]
  · refine prod_congr rfl fun e he ↦ ?_
    simp only [he, true_imp_iff, mass]
  · intro e _ he
    simp [he, ind, ρ.sum_eq_one]

/-- The probability that distinct edges `φ j`, `j ∈ J`, satisfy one condition each. -/
theorem pr_forall {ι : Type*} (J : Finset ι) (φ : ι → E) (hφ : Set.InjOn φ J) (c : ι → S → Prop) :
    ρ.pr (fun x ↦ ∀ j ∈ J, c j (x (φ j))) = ∏ j ∈ J, ρ.mass (c j) := by
  have h := ρ.pr_forall_mem (J.image φ) fun e s ↦ ∀ j ∈ J, φ j = e → c j s
  rw [prod_image hφ] at h
  rw [ρ.pr_congr (q := fun x ↦ ∀ e ∈ J.image φ, ∀ j ∈ J, φ j = e → c j (x e)), h]
  · refine prod_congr rfl fun j hj ↦ ?_
    congr 1
    funext s
    refine propext ⟨fun h ↦ h j hj rfl, fun h i hi hij ↦ ?_⟩
    rwa [hφ hi hj hij]
  · intro x
    constructor
    · rintro h e he j hj rfl
      exact h j hj
    · intro h j hj
      exact h (φ j) (mem_image_of_mem φ hj) j hj rfl

theorem pr_forall_le {ι : Type*} (J : Finset ι) (φ : ι → E) (hφ : Set.InjOn φ J) (c : ι → S → Prop)
    {q : ℝ} (hc : ∀ j ∈ J, ρ.mass (c j) ≤ q) :
    ρ.pr (fun x ↦ ∀ j ∈ J, c j (x (φ j))) ≤ q ^ #J := by
  rw [ρ.pr_forall J φ hφ c, ← prod_const]
  exact prod_le_prod (fun _ _ ↦ ρ.mass_nonneg _) hc

/-! ### Resampling and independence -/

/-- `f` depends only on the coordinates in `F`. -/
def OnlyOn {α : Type*} (F : Finset E) (f : (E → S) → α) : Prop :=
  ∀ x y, (∀ e ∈ F, x e = y e) → f x = f y

omit [Fintype E] [Fintype S] in
theorem OnlyOn.mono {α : Type*} {F G : Finset E} (h : F ⊆ G) {f : (E → S) → α} (hf : OnlyOn F f) :
    OnlyOn G f := fun x y hxy ↦ hf x y fun e he ↦ hxy e (h he)

/-- Exchanging the coordinates in `F` between two configurations. -/
def exchange (F : Finset E) [∀ e, Decidable (e ∈ F)] :
    (E → S) × (E → S) ≃ (E → S) × (E → S) where
  toFun z := (F.piecewise z.2 z.1, F.piecewise z.1 z.2)
  invFun z := (F.piecewise z.2 z.1, F.piecewise z.1 z.2)
  left_inv z := by
    ext e <;> by_cases h : e ∈ F <;> simp [Finset.piecewise, h]
  right_inv z := by
    ext e <;> by_cases h : e ∈ F <;> simp [Finset.piecewise, h]

theorem wt_exchange (F : Finset E) [∀ e, Decidable (e ∈ F)] (x y : E → S) :
    ρ.wt (F.piecewise y x) * ρ.wt (F.piecewise x y) = ρ.wt x * ρ.wt y := by
  simp only [wt, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  by_cases h : e ∈ F <;> simp [Finset.piecewise, h, mul_comm]

/-- Resampling the coordinates in `F` does not change the expectation. -/
theorem ex_resample (F : Finset E) [∀ e, Decidable (e ∈ F)] (f : (E → S) → ℝ) :
    ρ.ex (fun x ↦ ρ.ex fun y ↦ f (F.piecewise y x)) = ρ.ex f := by
  have h1 : ρ.ex (fun x ↦ ρ.ex fun y ↦ f (F.piecewise y x)) =
      ∑ z : (E → S) × (E → S), ρ.wt z.1 * ρ.wt z.2 * f (F.piecewise z.2 z.1) := by
    simp only [ex, mul_sum, Fintype.sum_prod_type, mul_assoc]
  have h2 : ρ.ex f = ∑ z : (E → S) × (E → S), ρ.wt z.1 * ρ.wt z.2 * f z.1 := by
    rw [Fintype.sum_prod_type]
    simp only [ex]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_mul, ← mul_sum, ρ.sum_wt, mul_one]
  rw [h1, h2]
  refine Fintype.sum_equiv (exchange F) _ _ fun z ↦ ?_
  simp only [exchange, Equiv.coe_fn_mk]
  rw [ρ.wt_exchange F z.1 z.2]

/-- Comparison of two events by resampling the coordinates in `F`: it suffices to compare the conditional
probabilities given the other coordinates, for all configurations in the first event. -/
theorem pr_le_of_fiber (F : Finset E) [∀ e, Decidable (e ∈ F)] {p q : (E → S) → Prop} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ x, p x → ρ.pr (fun y ↦ p (F.piecewise y x)) ≤ κ * ρ.pr fun y ↦ q (F.piecewise y x)) :
    ρ.pr p ≤ κ * ρ.pr q := by
  rw [pr, pr, ← ρ.ex_resample F, ← ρ.ex_resample F fun x ↦ ind (q x), ← ex_const_mul]
  refine ρ.ex_mono fun x ↦ ?_
  by_cases hx : ∃ y₀, p (F.piecewise y₀ x)
  · obtain ⟨y₀, hy₀⟩ := hx
    have h1 : ∀ y, F.piecewise y (F.piecewise y₀ x) = F.piecewise y x := fun y ↦ by
      ext e
      by_cases he : e ∈ F <;> simp [Finset.piecewise, he]
    have h2 := h _ hy₀
    simp only [h1] at h2
    exact h2
  · push Not at hx
    have h1 : ρ.ex (fun y ↦ ind (p (F.piecewise y x))) = 0 := by
      simp only [ind_neg (hx _), ex_const]
    rw [h1]
    exact mul_nonneg hκ (ρ.ex_nonneg fun _ ↦ ind_nonneg _)

/-- Functions of disjoint sets of coordinates are independent. -/
theorem ex_mul (F : Finset E) {f g : (E → S) → ℝ} (hf : OnlyOn F f) (hg : OnlyOn Fᶜ g) :
    ρ.ex (fun x ↦ f x * g x) = ρ.ex f * ρ.ex g := by
  rw [← ρ.ex_resample F]
  have h : ∀ x y : E → S, f (F.piecewise y x) * g (F.piecewise y x) = f y * g x := by
    intro x y
    rw [hf (F.piecewise y x) y fun e he ↦ by simp [Finset.piecewise, he],
      hg (F.piecewise y x) x fun e he ↦ by simp [Finset.piecewise, Finset.mem_compl.1 he]]
  simp only [h, ex_mul_const, ex_const_mul]

theorem pr_and (F : Finset E) {p q : (E → S) → Prop} (hp : OnlyOn F p) (hq : OnlyOn Fᶜ q) :
    ρ.pr (fun x ↦ p x ∧ q x) = ρ.pr p * ρ.pr q := by
  simp only [pr, ind_and]
  exact ρ.ex_mul F (fun x y h ↦ by rw [hp x y h]) fun x y h ↦ by rw [hq x y h]

/-- The expectation of a product of functions of pairwise disjoint sets of coordinates. -/
theorem ex_prod_disjoint {ι : Type*} (J : Finset ι) (F : ι → Finset E)
    (hF : (J : Set ι).PairwiseDisjoint F) (f : ι → (E → S) → ℝ) (hf : ∀ j ∈ J, OnlyOn (F j) (f j)) :
    ρ.ex (fun x ↦ ∏ j ∈ J, f j x) = ∏ j ∈ J, ρ.ex (f j) := by
  induction J using Finset.induction_on with
  | empty => simp [ex_const]
  | insert a J ha ih =>
    have hF' : (J : Set ι).PairwiseDisjoint F :=
      hF.subset (Finset.coe_subset.2 (Finset.subset_insert a J))
    rw [prod_insert ha, ← ih hF' fun j hj ↦ hf j (mem_insert_of_mem hj),
      ← ρ.ex_mul (F a) (hf a (mem_insert_self a J))]
    · exact ρ.ex_congr fun x ↦ prod_insert ha
    · intro x y hxy
      refine prod_congr rfl fun j hj ↦ hf j (mem_insert_of_mem hj) x y fun e he ↦ hxy e ?_
      have hne : a ≠ j := fun h ↦ ha (h ▸ hj)
      exact Finset.mem_compl.2 fun hea ↦ Finset.disjoint_left.1
        (hF (Finset.mem_coe.2 (mem_insert_self a J)) (Finset.mem_coe.2 (mem_insert_of_mem hj)) hne) hea he

/-- Events that depend on pairwise disjoint sets of coordinates are independent. -/
theorem pr_forall_disjoint {ι : Type*} (J : Finset ι) (F : ι → Finset E)
    (hF : (J : Set ι).PairwiseDisjoint F) (p : ι → (E → S) → Prop) (hp : ∀ j ∈ J, OnlyOn (F j) (p j)) :
    ρ.pr (fun x ↦ ∀ j ∈ J, p j x) = ∏ j ∈ J, ρ.pr (p j) := by
  simp only [pr, ind_forall_mem]
  exact ρ.ex_prod_disjoint J F hF _ fun j hj x y h ↦ by rw [hp j hj x y h]

/-- If the image of the configuration under `Φ` has the product law of `ρ'`, then expectations can be
computed with `ρ'`. -/
theorem ex_map {E' : Type*} [Fintype E'] (ρ' : ProbVec S') (Φ : (E → S) → E' → S')
    (h : ∀ y, ρ.pr (fun x ↦ Φ x = y) = ρ'.wt y) (f : (E' → S') → ℝ) :
    ρ.ex (fun x ↦ f (Φ x)) = ρ'.ex f := by
  have : ∀ x, f (Φ x) = ∑ y, f y * ind (Φ x = y) := fun x ↦ by simp [ind]
  rw [ρ.ex_congr this, ρ.ex_sum]
  simp only [ex_const_mul]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [mul_comm]
  exact congrArg (· * f y) (h y)

theorem pr_map {E' : Type*} [Fintype E'] (ρ' : ProbVec S') (Φ : (E → S) → E' → S')
    (h : ∀ y, ρ.pr (fun x ↦ Φ x = y) = ρ'.wt y) (p : (E' → S') → Prop) :
    ρ.pr (fun x ↦ p (Φ x)) = ρ'.pr p := ρ.ex_map ρ' Φ h fun y ↦ ind (p y)

/-- The law of the configuration that is obtained by applying `φ e` to each coordinate. -/
theorem pr_comp_eq (ρ' : ProbVec S') (φ : E → S → S') (h : ∀ e s', ρ.mass (fun s ↦ φ e s = s') = ρ'.w s')
    (y : E → S') : ρ.pr (fun x ↦ (fun e ↦ φ e (x e)) = y) = ρ'.wt y := by
  have h1 := ρ.pr_forall_mem Finset.univ fun e s ↦ φ e s = y e
  simp only [mem_univ, true_imp_iff, h] at h1
  rw [wt, ← h1]
  exact ρ.pr_congr fun x ↦ funext_iff

end ProbVec

end RandomGames
