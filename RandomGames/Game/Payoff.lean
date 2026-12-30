module

public import Mathlib.Probability.Independence.Basic
public import RandomGames.Orientation.Basic

/-! # The oriented hypercube of a random game

In a game with `N` players and two strategies for each player, the payoff of the player `i` for the strategy profile
`u` is `g i u`. The edge between `u` and `u^(i)` is oriented from `u` to `u^(i)` if `g i u < g i u^(i)`, and it is
unoriented if the two payoffs are equal.

* `ofPayoff g`: the partially oriented hypercube.
* `isPNE_ofPayoff_iff`: the PNEs are the profiles for which no player can increase the payoff, Definition 1.1.
* `measureReal_ofPayoff`: if the payoffs are independent with the law `ν`, then the orientations of the edges are
  independent, and each of the two orientations has probability `β = (1 - α) / 2`, where `α = P(Z₁ = Z₂)`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace RandomGames

variable {N : ℕ}

/-- The partially oriented hypercube of the game with the payoff functions `g i`. -/
noncomputable def ofPayoff (g : Fin N → Profile N → ℝ) : Orientation N := fun e ↦
  SignType.sign (g e.1.2 (Profile.flip e.1.1 e.1.2) - g e.1.2 e.1.1)

/-- There is an oriented edge from `u` to `u^(i)` if and only if `g i u < g i u^(i)`. -/
theorem out_ofPayoff_iff {g : Fin N → Profile N → ℝ} {u : Profile N} {i : Fin N} :
    Out (ofPayoff g) u i ↔ g i u < g i (u.flip i) := by
  have key : ∀ v : Profile N, v i = false →
      (ofPayoff g (edge v i) = 1 ↔ g i v < g i (v.flip i)) ∧
      (ofPayoff g (edge v i) = -1 ↔ g i (v.flip i) < g i v) := fun v hv ↦ by
    have h1 : (edge v i).1.1 = v := Function.update_eq_self_iff.2 hv.symm
    have h2 : (edge v i).1.2 = i := rfl
    have h3 : ofPayoff g (edge v i) = SignType.sign (g i (v.flip i) - g i v) := by
      rw [ofPayoff, h1, h2]
    rw [h3, sign_eq_one_iff, sign_eq_neg_one_iff]
    exact ⟨sub_pos, sub_neg⟩
  rw [Out]
  cases hu : u i
  · exact (key u hu).1
  · have h1 := (key (u.flip i) (by simp [hu])).2
    rw [edge_flip, Profile.flip_flip] at h1
    exact h1

/-- The PNEs of the oriented hypercube are the pure Nash equilibria of the game, Definition 1.1. -/
theorem isPNE_ofPayoff_iff {g : Fin N → Profile N → ℝ} {u : Profile N} :
    IsPNE (ofPayoff g) u ↔ ∀ i, g i (u.flip i) ≤ g i u := by
  simp only [IsPNE, out_ofPayoff_iff, not_lt]

theorem measurableSet_sign_eq (s : SignType) : MeasurableSet {x : ℝ | SignType.sign x = s} := by
  cases s
  · have h : {x : ℝ | SignType.sign x = SignType.zero} = {0} := Set.ext fun _ ↦ sign_eq_zero_iff
    exact h ▸ measurableSet_singleton 0
  · have h : {x : ℝ | SignType.sign x = SignType.neg} = Set.Iio 0 := Set.ext fun _ ↦ sign_eq_neg_one_iff
    exact h ▸ measurableSet_Iio
  · have h : {x : ℝ | SignType.sign x = SignType.pos} = Set.Ioi 0 := Set.ext fun _ ↦ sign_eq_one_iff
    exact h ▸ measurableSet_Ioi

theorem measurableSet_sign_sub_eq {ι : Type*} (a b : ι) (s : SignType) :
    MeasurableSet {v : ι → ℝ | SignType.sign (v a - v b) = s} :=
  (show Measurable fun v : ι → ℝ ↦ v a - v b from (measurable_pi_apply a).sub (measurable_pi_apply b))
    (measurableSet_sign_eq s)

section Law

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The probability `α` that two independent random variables with the law `ν` are equal. -/
noncomputable def tieProb (ν : Measure ℝ) : ℝ := (ν.prod ν).real {z | z.1 = z.2}

theorem measurableSet_lt_prod : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} := measurableSet_lt measurable_fst measurable_snd

/-- For two independent random variables with the law `ν` we have `P(Z₁ < Z₂) = (1 - α) / 2`. -/
theorem measureReal_lt (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (ν.prod ν).real {z | z.1 < z.2} = (1 - tieProb ν) / 2 ∧
    (ν.prod ν).real {z | z.2 < z.1} = (1 - tieProb ν) / 2 := by
  have h1 : (ν.prod ν).real {z | z.1 < z.2} = (ν.prod ν).real {z | z.2 < z.1} := by
    have := Measure.measurePreserving_swap (μ := ν) (ν := ν)
    rw [measureReal_def, measureReal_def, ← this.measure_preimage measurableSet_lt_prod.nullMeasurableSet]
    rfl
  have h2 : (ν.prod ν).real {z | z.1 = z.2} + ((ν.prod ν).real {z | z.1 < z.2} +
      (ν.prod ν).real {z | z.2 < z.1}) = 1 := by
    have hd1 : Disjoint {z : ℝ × ℝ | z.1 < z.2} {z | z.2 < z.1} :=
      Set.disjoint_left.2 fun z h h' ↦ lt_asymm (show z.1 < z.2 from h) h'
    have hd2 : Disjoint {z : ℝ × ℝ | z.1 = z.2} ({z | z.1 < z.2} ∪ {z | z.2 < z.1}) :=
      Set.disjoint_left.2 fun z h h' ↦ h'.elim (fun h' ↦ (show z.1 < z.2 from h').ne h)
        fun h' ↦ (show z.2 < z.1 from h').ne' h
    have hm := measurableSet_lt (α := ℝ) (δ := ℝ × ℝ) measurable_snd measurable_fst
    have h3 : ({z : ℝ × ℝ | z.1 = z.2} ∪ ({z | z.1 < z.2} ∪ {z | z.2 < z.1})) = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases lt_trichotomy z.1 z.2 with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    rw [← measureReal_union hd1 hm, ← measureReal_union hd2 (measurableSet_lt_prod.union hm), h3, probReal_univ]
  rw [tieProb]
  constructor <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : Fin N → Profile N → Ω → ℝ}

/-- The two indices of the payoffs that determine the orientation of the edge `e`. -/
def payoffPair (e : Edge N) : Finset (Fin N × Profile N) := {(e.1.2, e.1.1), (e.1.2, Profile.flip e.1.1 e.1.2)}

/-- The orientations of different edges are determined by different payoffs. -/
theorem disjoint_payoffPair {e e' : Edge N} (h : e ≠ e') : Disjoint (payoffPair e) (payoffPair e') := by
  rw [disjoint_left]
  rintro ⟨i, u⟩ h1 h2
  have key : ∀ e : Edge N, (i, u) ∈ payoffPair e → e = edge u i := fun e he ↦ by
    rw [payoffPair, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (edge_self e).symm
    · rw [edge_flip, edge_self]
  exact h ((key e h1).trans (key e' h2).symm)

/-- The law of the orientation of an edge. -/
theorem measureReal_sign_eq (hmeas : ∀ i u, Measurable (g i u))
    (hind : iIndepFun (fun a : Fin N × Profile N ↦ g a.1 a.2) P) (hlaw : ∀ i u, P.map (g i u) = ν)
    (h0 : 0 ≤ (1 - tieProb ν) / 2) (h1 : (1 - tieProb ν) / 2 ≤ 1 / 2) (i : Fin N) {u v : Profile N} (huv : u ≠ v)
    (s : SignType) :
    P.real {ω | SignType.sign (g i v ω - g i u ω) = s} = (signLaw ((1 - tieProb ν) / 2) h0 h1).w s := by
  have h2 : P.map (fun ω ↦ (g i u ω, g i v ω)) = ν.prod ν := by
    have h3 := hind.indepFun (i := (i, u)) (j := (i, v)) fun h ↦ huv (Prod.mk.inj h).2
    rw [IndepFun.map_prod_eq_prod_map_map (hmeas i u).aemeasurable (hmeas i v).aemeasurable h3]
    simp only [hlaw]
  have h3 : ∀ s, MeasurableSet {z : ℝ × ℝ | SignType.sign (z.2 - z.1) = s} := fun s ↦
    (measurable_snd.sub measurable_fst) (measurableSet_sign_eq s)
  have h4 : P.real {ω | SignType.sign (g i v ω - g i u ω) = s} =
      (ν.prod ν).real {z : ℝ × ℝ | SignType.sign (z.2 - z.1) = s} := by
    rw [← h2, map_measureReal_apply ((hmeas i u).prodMk (hmeas i v)) (h3 s)]
    rfl
  rw [h4]
  have h5 := measureReal_lt ν
  cases s
  · have : {z : ℝ × ℝ | SignType.sign (z.2 - z.1) = SignType.zero} = {z | z.1 = z.2} := by
      ext z
      exact sign_eq_zero_iff.trans (sub_eq_zero.trans eq_comm)
    rw [this]
    have h6 : (signLaw ((1 - tieProb ν) / 2) h0 h1).w SignType.zero = 1 - 2 * ((1 - tieProb ν) / 2) :=
      signLaw_zero h0 h1
    rw [h6, tieProb]
    ring
  · have : {z : ℝ × ℝ | SignType.sign (z.2 - z.1) = SignType.neg} = {z | z.2 < z.1} := by
      ext z
      exact sign_eq_neg_one_iff.trans sub_neg
    rw [this, h5.2, signLaw_of_ne h0 h1 (by decide)]
  · have : {z : ℝ × ℝ | SignType.sign (z.2 - z.1) = SignType.pos} = {z | z.1 < z.2} := by
      ext z
      exact sign_eq_one_iff.trans sub_pos
    rw [this, h5.1, signLaw_of_ne h0 h1 (by decide)]

/-- If the payoffs are independent with the law `ν`, then the orientations of the edges are independent, and each of the
two orientations of an edge has probability `(1 - α) / 2`. -/
theorem measureReal_ofPayoff (hmeas : ∀ i u, Measurable (g i u))
    (hind : iIndepFun (fun a : Fin N × Profile N ↦ g a.1 a.2) P) (hlaw : ∀ i u, P.map (g i u) = ν)
    (h0 : 0 ≤ (1 - tieProb ν) / 2) (h1 : (1 - tieProb ν) / 2 ≤ 1 / 2) (o : Orientation N) :
    P.real {ω | ofPayoff (fun i u ↦ g i u ω) = o} = (signLaw ((1 - tieProb ν) / 2) h0 h1).wt o := by
  have key : ∀ F : Finset (Edge N), P.real {ω | ∀ e ∈ F, ofPayoff (fun i u ↦ g i u ω) e = o e} =
      ∏ e ∈ F, (signLaw ((1 - tieProb ν) / 2) h0 h1).w (o e) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | insert e₀ F he₀ ih =>
      rw [prod_insert he₀, ← ih, ← measureReal_sign_eq hmeas hind hlaw h0 h1 e₀.1.2
        (Profile.flip_ne e₀.1.1 e₀.1.2).symm (o e₀)]
      -- the orientation of `e₀` is independent of the orientations of the other edges
      let S := payoffPair e₀
      let T := F.biUnion payoffPair
      have hST : Disjoint S T := (disjoint_biUnion_right _ _ _).2 fun e he ↦
        disjoint_payoffPair fun h ↦ he₀ (h ▸ he)
      have h2 := hind.indepFun_finset S T hST fun a ↦ hmeas a.1 a.2
      have ha : ∀ e : Edge N, (e.1.2, e.1.1) ∈ payoffPair e := fun e ↦ mem_insert_self _ _
      have hb : ∀ e : Edge N, (e.1.2, Profile.flip e.1.1 e.1.2) ∈ payoffPair e := fun e ↦
        mem_insert_of_mem (mem_singleton_self _)
      let A : Set (S → ℝ) := {v | SignType.sign (v ⟨_, hb e₀⟩ - v ⟨_, ha e₀⟩) = o e₀}
      let B : Set (T → ℝ) := ⋂ e : F, {v | SignType.sign
        (v ⟨_, mem_biUnion.2 ⟨e.1, e.2, hb e.1⟩⟩ - v ⟨_, mem_biUnion.2 ⟨e.1, e.2, ha e.1⟩⟩) = o e.1}
      have hA : MeasurableSet A := measurableSet_sign_sub_eq _ _ _
      have hB : MeasurableSet B := MeasurableSet.iInter fun e ↦ measurableSet_sign_sub_eq _ _ _
      have h3 := h2.measure_inter_preimage_eq_mul A B hA hB
      have h4 : {ω | ∀ e ∈ insert e₀ F, ofPayoff (fun i u ↦ g i u ω) e = o e} =
          ((fun ω (a : S) ↦ g a.1.1 a.1.2 ω) ⁻¹' A) ∩ ((fun ω (a : T) ↦ g a.1.1 a.1.2 ω) ⁻¹' B) := by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_insert, forall_eq_or_imp, Set.mem_inter_iff, Set.mem_preimage, A, B,
          Set.mem_iInter, Subtype.forall]
        rfl
      have h5 : {ω | ∀ e ∈ F, ofPayoff (fun i u ↦ g i u ω) e = o e} =
          (fun ω (a : T) ↦ g a.1.1 a.1.2 ω) ⁻¹' B := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, Set.mem_iInter, Subtype.forall]
        rfl
      rw [h4, h5, measureReal_def, h3, ENNReal.toReal_mul]
      rfl
  have h2 : {ω | ofPayoff (fun i u ↦ g i u ω) = o} = {ω | ∀ e ∈ univ, ofPayoff (fun i u ↦ g i u ω) e = o e} := by
    ext ω
    simp [funext_iff]
  rw [h2, key univ]
  rfl

theorem measurableSet_ofPayoff_eq (hmeas : ∀ i u, Measurable (g i u)) (o : Orientation N) :
    MeasurableSet {ω | ofPayoff (fun i u ↦ g i u ω) = o} := by
  have h2 : {ω | ofPayoff (fun i u ↦ g i u ω) = o} = ⋂ e, {ω | SignType.sign
      (g e.1.2 (Profile.flip e.1.1 e.1.2) ω - g e.1.2 e.1.1 ω) = o e} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
    rfl
  rw [h2]
  exact MeasurableSet.iInter fun e ↦ ((hmeas _ _).sub (hmeas _ _)) (measurableSet_sign_eq _)

end Law

end RandomGames
