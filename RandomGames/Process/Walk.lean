module

public import RandomGames.Cluster.Switching
public import RandomGames.Process.Chain

/-! # The process and its extension

* `IsTransition p c`: Assumption 1.2 for the transition probabilities `p o x y`, where `c` is the lower bound
  `κ₁ N ^ (-κ₂)`.
* `walk p o D χ`: the extension `X̃` of Definition 3.1 in the outcome `o`. It moves with the transition probabilities
  `p o` until the first visit of a vertex of `D`, and like a simple random walk on the hypercube afterwards.
* `origWalk p o χ`: the process `X`.
* `walk_adj`: the process `X̃` moves to a neighbour in each step.
* `chain_congr_env`: the path up to time `t` depends only on the orientations of the edges at the vertices that are
  visited before `t`.
* `origWalk_eq_walk`: the two processes agree until the first visit of `D`.
* `ae_walk_visits`: if all absorbing sets have at most `m` elements, then `X̃` visits each vertex infinitely often.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace RandomGames

variable {N : ℕ}

/-- Assumption 1.2 for the transition probabilities `p o x y` in the outcome `o`, with the lower bound `c`. -/
structure IsTransition (p : Orientation N → Profile N → Profile N → ℝ) (c : ℝ) : Prop where
  nonneg : ∀ o x y, 0 ≤ p o x y
  sum_eq_one : ∀ o x, ∑ y, p o x y = 1
  of_isPNE : ∀ o x, IsPNE o x → p o x x = 1
  adj : ∀ o x y, ¬IsPNE o x → p o x y ≠ 0 → Adj x y
  le : ∀ o x y, Arc o x y → c ≤ p o x y
  congr : ∀ o o' x, (∀ i, o (edge x i) = o' (edge x i)) → p o x = p o' x

/-- The transition probabilities of the simple random walk on the hypercube. -/
noncomputable def srw (x y : Profile N) : ℝ := if Adj x y then (N : ℝ)⁻¹ else 0

theorem srw_nonneg (x y : Profile N) : 0 ≤ srw x y := by
  rw [srw]
  split_ifs <;> positivity

theorem sum_srw (hN : 1 ≤ N) (x : Profile N) : ∑ y, srw x y = 1 := by
  have h1 : univ.filter (fun y ↦ Adj x y) = univ.image fun i ↦ x.flip i := by
    ext y
    rw [mem_filter, mem_image]
    exact ⟨fun ⟨_, i, hi⟩ ↦ ⟨i, mem_univ i, hi.symm⟩, fun ⟨i, _, hi⟩ ↦ ⟨mem_univ y, i, hi.symm⟩⟩
  simp only [srw]
  rw [← sum_filter, h1, sum_const, card_image_of_injective _ x.flip_injective, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

variable {p : Orientation N → Profile N → Profile N → ℝ} {c : ℝ}

/-- The transition probabilities of the extended process: `p o` until `D` has been visited, and those of the simple
random walk afterwards. -/
noncomputable def row (p : Orientation N → Profile N → Profile N → ℝ) (o : Orientation N) (x : Profile N)
    (h : Bool) : Profile N → ℝ := if h then srw x else p o x

theorem isStochastic_row (hN : 1 ≤ N) (hp : IsTransition p c) (o : Orientation N) :
    IsStochastic (row p o) where
  nonneg x h y := by
    cases h
    · exact hp.nonneg o x y
    · exact srw_nonneg x y
  sum_eq_one x h := by
    cases h
    · exact hp.sum_eq_one o x
    · exact sum_srw hN x

/-- The extension `X̃` of the process `X`. -/
noncomputable def walk (p : Orientation N → Profile N → Profile N → ℝ) (o : Orientation N) (D : Finset (Profile N))
    (χ : Clocks N) (t : ℕ) : Profile N := (chain (row p o) D χ t).1

/-- The process `X`. -/
noncomputable def origWalk (p : Orientation N → Profile N → Profile N → ℝ) (o : Orientation N)
    (χ : Clocks N) (t : ℕ) : Profile N := (chain (row p o) ∅ χ t).1

theorem walk_zero (o : Orientation N) (D : Finset (Profile N)) (χ : Clocks N) :
    walk p o D χ 0 = Profile.zero := rfl

theorem chain_succ_fst (o : Orientation N) (D : Finset (Profile N)) (χ : Clocks N) (t : ℕ) :
    walk p o D χ (t + 1) = clockChoice (row p o (walk p o D χ t) (chain (row p o) D χ t).2)
      (χ t (walk p o D χ t)) := rfl

theorem chain_snd_iff (o : Orientation N) (D : Finset (Profile N)) (χ : Clocks N) (t : ℕ) :
    (chain (row p o) D χ t).2 = true ↔ ∃ r ≤ t, walk p o D χ r ∈ D := by
  induction t with
  | zero => simp [chain, walk]
  | succ t ih =>
    have h1 : (chain (row p o) D χ (t + 1)).2 =
        ((chain (row p o) D χ t).2 || decide (walk p o D χ (t + 1) ∈ D)) := rfl
    rw [h1, Bool.or_eq_true, ih, decide_eq_true_iff]
    constructor
    · rintro (⟨r, hr, h⟩ | h)
      · exact ⟨r, by omega, h⟩
      · exact ⟨t + 1, le_rfl, h⟩
    · rintro ⟨r, hr, h⟩
      rcases Nat.le_succ_iff.1 hr with hr | rfl
      · exact .inl ⟨r, hr, h⟩
      · exact .inr h

/-- The extended process moves to a neighbour in each step, if `D` contains all PNEs. -/
theorem walk_adj (hN : 1 ≤ N) (hp : IsTransition p c) {o : Orientation N} {D : Finset (Profile N)}
    (hD : ∀ v, IsPNE o v → v ∈ D) (χ : Clocks N) (t : ℕ) :
    Adj (walk p o D χ t) (walk p o D χ (t + 1)) := by
  have h1 := clockChoice_pos ((isStochastic_row hN hp o).sum_eq_one (walk p o D χ t)
    (chain (row p o) D χ t).2) (χ t (walk p o D χ t))
  rw [← chain_succ_fst] at h1
  by_cases hb : (chain (row p o) D χ t).2 = true
  · rw [row, if_pos hb, srw] at h1
    by_contra hadj
    rw [if_neg hadj] at h1
    exact lt_irrefl _ h1
  · rw [row, if_neg hb] at h1
    refine hp.adj o _ _ (fun hpne ↦ hb ?_) h1.ne'
    exact (chain_snd_iff o D χ t).2 ⟨t, le_rfl, hD _ hpne⟩

theorem walk_dist_le (hN : 1 ≤ N) (hp : IsTransition p c) {o : Orientation N} {D : Finset (Profile N)}
    (hD : ∀ v, IsPNE o v → v ∈ D) (χ : Clocks N) (t j : ℕ) :
    hammingDist (walk p o D χ t) (walk p o D χ (t + j)) ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := (walk_adj hN hp hD χ (t + j)).hammingDist_le (walk p o D χ t)
    rw [hammingDist_comm _ (walk p o D χ t), hammingDist_comm _ (walk p o D χ t)] at h1
    rw [← add_assoc]
    omega

/-- The path up to time `t` depends only on the set `D` and on the orientations of the edges at the vertices that are
visited before time `t`. -/
theorem chain_congr_env (hp : IsTransition p c) {o o' : Orientation N} (D : Finset (Profile N)) (χ : Clocks N)
    {t : ℕ} (h : ∀ r < t, ∀ i, o (edge (walk p o D χ r) i) = o' (edge (walk p o D χ r) i)) :
    ∀ r ≤ t, chain (row p o) D χ r = chain (row p o') D χ r := by
  intro r
  induction r with
  | zero => exact fun _ ↦ rfl
  | succ r ih =>
    intro hr
    have h1 := ih (by omega)
    have h2 : row p o (chain (row p o) D χ r).1 = row p o' (chain (row p o) D χ r).1 := by
      ext b y
      cases b
      · exact congrFun (hp.congr o o' _ (h r (by omega))) y
      · rfl
    rw [chain, chain, ← h1, h2]

theorem walk_congr_env (hp : IsTransition p c) {o o' : Orientation N} (D : Finset (Profile N)) (χ : Clocks N)
    {t : ℕ} (h : ∀ r < t, ∀ i, o (edge (walk p o D χ r) i) = o' (edge (walk p o D χ r) i)) :
    ∀ r ≤ t, walk p o D χ r = walk p o' D χ r := fun r hr ↦ by
  rw [walk, walk, chain_congr_env hp D χ h r hr]

/-- The process `X` and its extension agree until the first visit of `D`. -/
theorem origWalk_eq_walk (o : Orientation N) (D : Finset (Profile N)) (χ : Clocks N) {t : ℕ}
    (h : ∀ r < t, walk p o D χ r ∉ D) : ∀ r ≤ t, origWalk p o χ r = walk p o D χ r := by
  intro r
  induction r with
  | zero => exact fun _ ↦ rfl
  | succ r ih =>
    intro hr
    have h1 := ih (by omega)
    have h2 : (chain (row p o) D χ r).2 = false := by
      rw [← Bool.not_eq_true, chain_snd_iff]
      rintro ⟨s, hs, hsD⟩
      exact h s (by omega) hsD
    have h3 : (chain (row p o) ∅ χ r).2 = false := by
      rw [← Bool.not_eq_true, chain_snd_iff]
      rintro ⟨s, _, hsD⟩
      simp at hsD
    have h4 : origWalk p o χ (r + 1) = clockChoice (row p o (origWalk p o χ r) (chain (row p o) ∅ χ r).2)
        (χ r (origWalk p o χ r)) := rfl
    rw [h4, chain_succ_fst, h1, h2, h3]

/-! ### Recurrence of the extended process -/

theorem row_pos_of_arc (hN : 1 ≤ N) (hp : IsTransition p c) (hc : 0 < c) {o : Orientation N} {x y : Profile N}
    (h : Arc o x y) (b : Bool) : 0 < row p o x b y := by
  cases b
  · exact hc.trans_le (hp.le o x y h)
  · simp only [row, if_true, srw, h.adj]
    positivity

theorem transGen_posStep_of_arc (hN : 1 ≤ N) (hp : IsTransition p c) (hc : 0 < c) {o : Orientation N}
    {D : Finset (Profile N)} {d : Profile N} (hd : d ∈ D) {x : Profile N} (h : Relation.TransGen (Arc o) x d)
    (b : Bool) : Relation.TransGen (PosStep (row p o) D) (x, b) (d, true) := by
  induction h using Relation.TransGen.head_induction_on generalizing b with
  | single h =>
    exact .single ⟨row_pos_of_arc hN hp hc h b, by simp [nextState, hd]⟩
  | @head x y h _ ih =>
    exact .head (b := nextState D (x, b) y) ⟨row_pos_of_arc hN hp hc h b, rfl⟩ (ih _)

theorem reflTransGen_posStep_srw (hN : 1 ≤ N) (o : Orientation N) (D : Finset (Profile N)) (x z : Profile N) :
    Relation.ReflTransGen (PosStep (row p o) D) (x, true) (z, true) := by
  induction hd : hammingDist x z generalizing x with
  | zero => rw [hammingDist_eq_zero.1 hd]
  | succ k ih =>
    obtain ⟨i, hi⟩ := exists_flip_closer (u := x) (v := z) (by rintro rfl; simp at hd)
    refine .head ⟨?_, by simp [nextState]⟩ (ih (x.flip i) (by omega))
    simp only [row, if_true, srw, adj_flip]
    positivity

/-- If all absorbing sets have at most `m` elements, then a state in which `D` has been visited can be reached from
each state, and from there each vertex can be reached. -/
theorem exists_transGen_posStep (hN : 1 ≤ N) (hp : IsTransition p c) (hc : 0 < c) {o : Orientation N} {m : ℕ}
    {des : Finset (Profile N) → Profile N} (hdes : ∀ U, U.Nonempty → des U ∈ U) (hm : ∀ U, IsAbs o U → #U ≤ m)
    (z : Profile N) (s : State N) :
    ∃ s', Relation.TransGen (PosStep (row p o) (designated m des o)) s s' ∧ s'.1 = z := by
  obtain ⟨x, b⟩ := s
  cases b
  · -- the first visit of a designated vertex
    obtain ⟨d, h1⟩ : ∃ d, Relation.TransGen (PosStep (row p o) (designated m des o)) (x, false) (d, true) := by
      obtain ⟨U, hU, hxU⟩ := exists_isAbs o x
      have hdU := hdes U hU.nonempty
      have hd : des U ∈ designated m des o := mem_designated.2 ⟨U, hU, hm U hU, rfl⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 (hxU _ hdU) with h | h
      · by_cases hpne : IsPNE o x
        · refine ⟨x, .single ⟨?_, ?_⟩⟩
          · simp [row, hp.of_isPNE o x hpne]
          · simp [nextState, ← h, hd]
        · obtain ⟨i, hi⟩ := not_forall_not.1 hpne
          have harc : Arc o x (x.flip i) := arc_flip_iff.2 hi
          rw [h] at hdU hd
          have h2 : Acc o (x.flip i) x := (hU.mem_iff (hU.mem_of_arc hdU harc)).1 hdU
          exact ⟨x, transGen_posStep_of_arc hN hp hc hd (.head' harc h2) false⟩
      · exact ⟨_, transGen_posStep_of_arc hN hp hc hd h false⟩
    exact ⟨(z, true), h1.trans_left (reflTransGen_posStep_srw hN o _ d z), rfl⟩
  · -- the simple random walk
    refine ⟨(z, true), .head' (b := (x.flip ⟨0, hN⟩, true)) ⟨?_, by simp [nextState]⟩
      (reflTransGen_posStep_srw hN o _ _ z), rfl⟩
    simp only [row, if_true, srw, adj_flip]
    positivity

/-- If all absorbing sets have at most `m` elements, then the extended process visits each vertex infinitely
often. -/
theorem ae_walk_visits (hN : 1 ≤ N) (hp : IsTransition p c) (hc : 0 < c) {o : Orientation N} {m : ℕ}
    {des : Finset (Profile N) → Profile N} (hdes : ∀ U, U.Nonempty → des U ∈ U) (hm : ∀ U, IsAbs o U → #U ≤ m) :
    ∀ᵐ χ ∂clocksLaw N, ∀ z t, ∃ r > t, walk p o (designated m des o) χ r = z := by
  rw [ae_all_iff]
  exact fun z ↦ ae_frequently_visits (isStochastic_row hN hp o) fun s ↦
    exists_transGen_posStep hN hp hc hdes hm z s

end RandomGames
