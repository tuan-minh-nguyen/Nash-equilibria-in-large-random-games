module

public import RandomGames.Main.Theorem
public import StatementCheck.Definitions

/-! # The definitions agree with those of the library

* `edgeSet o`: the set of the oriented edges of the partially oriented hypercube `o` of the library.
* `orientedEdges_eq`: the oriented hypercube of a game is the one of the library.
* `isPNE_iff`: Definition 1.1 agrees with the description of the PNEs in the oriented hypercube.
* `isTrap_edgeSet`, `hittingTime_lt_iff`: the traps and the event `{τ < ξ}`.
* `SatisfiesAssumption.exists_chain`: Assumption 1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StatementCheck

variable {N : ℕ}

/-! ### The oriented hypercube -/

theorem adj_iff {u v : Vertex N} : Adj u v ↔ RandomGames.Adj u v := RandomGames.adj_iff_hammingDist.symm

/-- The set of the oriented edges of a partially oriented hypercube of the library. -/
def edgeSet (o : RandomGames.Orientation N) : Set (Vertex N × Vertex N) := {e | RandomGames.Arc o e.1 e.2}

theorem mem_edgeSet {o : RandomGames.Orientation N} {u v : Vertex N} :
    (u, v) ∈ edgeSet o ↔ RandomGames.Arc o u v := Iff.rfl

theorem orientedEdges_eq (g : Fin N → Vertex N → ℝ) : orientedEdges g = edgeSet (RandomGames.ofPayoff g) := by
  ext ⟨u, v⟩
  refine exists_congr fun i ↦ and_congr_right fun h1 ↦ ?_
  rw [RandomGames.out_ofPayoff_iff, h1]
  rfl

theorem edgeSet_injective : Function.Injective (edgeSet (N := N)) := by
  intro o o' h
  funext e
  have h1 : o e = 1 ↔ o' e = 1 := by
    rw [← RandomGames.arc_fst_snd, ← RandomGames.arc_fst_snd, ← mem_edgeSet, ← mem_edgeSet, h]
  have h2 : o e = -1 ↔ o' e = -1 := by
    rw [← RandomGames.arc_snd_fst, ← RandomGames.arc_snd_fst, ← mem_edgeSet, ← mem_edgeSet, h]
  revert h1 h2
  generalize o e = s
  generalize o' e = s'
  revert s s'
  decide

open scoped Classical in
/-- Each partially oriented hypercube of the library is the one of a game. -/
theorem exists_ofPayoff_eq (o : RandomGames.Orientation N) :
    ∃ g : Fin N → Vertex N → ℝ, RandomGames.ofPayoff g = o := by
  refine ⟨fun i u ↦ if RandomGames.Out o (RandomGames.Profile.flip u i) i then 1 else 0, ?_⟩
  refine edgeSet_injective (Set.ext ?_)
  rintro ⟨u, v⟩
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [RandomGames.out_ofPayoff_iff, RandomGames.Profile.flip_flip]
  by_cases h : RandomGames.Out o u i
  · simp [h, h.not_flip]
  · by_cases h' : RandomGames.Out o (RandomGames.Profile.flip u i) i <;> simp [h, h']

theorem accessible_iff {H : Set (Vertex N × Vertex N)} {u v : Vertex N} :
    Accessible H u v ↔ Relation.ReflTransGen (fun a b ↦ (a, b) ∈ H) u v := by
  constructor
  · rintro ⟨k, x, rfl, rfl, h⟩
    have key : ∀ j ≤ k, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ H) (x 0) (x j) := fun j ↦ by
      induction j with
      | zero => exact fun _ ↦ .refl
      | succ j ih => exact fun hj ↦ (ih (by omega)).tail (h j (by omega))
    exact key k le_rfl
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, fun _ ↦ v, rfl, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    | @head a b hab _ ih =>
      obtain ⟨k, x, h0, hk, h⟩ := ih
      refine ⟨k + 1, fun i ↦ if i = 0 then a else x (i - 1), rfl, by simpa using hk, fun i hi ↦ ?_⟩
      rcases i with _ | i
      · simpa [h0] using hab
      · simpa using h i (by omega)

theorem accessible_edgeSet {o : RandomGames.Orientation N} {u v : Vertex N} :
    Accessible (edgeSet o) u v ↔ RandomGames.Acc o u v := accessible_iff

theorem mem_pneSet_edgeSet {o : RandomGames.Orientation N} {u : Vertex N} :
    u ∈ pneSet (edgeSet o) ↔ RandomGames.IsPNE o u := by
  constructor
  · exact fun h i hi ↦ h _ (RandomGames.arc_flip_iff.2 hi)
  · rintro h v ⟨i, -, hi⟩
    exact h i hi

/-- Definition 1.1 agrees with the description of the PNEs in the partially oriented hypercube. -/
theorem isPNE_iff {g : Fin N → Vertex N → ℝ} {u : Vertex N} : IsPNE g u ↔ u ∈ pneSet (orientedEdges g) := by
  rw [orientedEdges_eq, mem_pneSet_edgeSet, RandomGames.isPNE_ofPayoff_iff]
  rfl

theorem isTrap_edgeSet {o : RandomGames.Orientation N} {T : Finset (Vertex N)} :
    IsTrap (edgeSet o) T ↔ RandomGames.IsTrap o T := by
  have h1 : ∀ u v, Accessible {e ∈ edgeSet o | e.1 ∈ T ∧ e.2 ∈ T} u v ↔
      Relation.ReflTransGen (fun a b ↦ RandomGames.Arc o a b ∧ a ∈ T ∧ b ∈ T) u v := fun u v ↦ accessible_iff
  constructor
  · intro h
    refine ⟨h.four_le_card, fun u hu v hv ↦ ?_, fun u hu v hv hacc ↦ ?_⟩
    · by_cases huv : u = v
      · rw [huv]
      · exact (h1 u v).1 (h.strongly_connected u hu v hv huv)
    · exact h.not_accessible u hu v hv (accessible_edgeSet.2 hacc)
  · intro h
    exact ⟨h.four_le_card, fun u hu v hv _ ↦ (h1 u v).2 (h.strongly_connected u hu v hv),
      fun u hu v hv hacc ↦ h.closed u hu v hv (accessible_edgeSet.1 hacc)⟩

/-! ### Hitting times -/

theorem hittingTime_le_iff {A : Set (Vertex N)} {x : ℕ → Vertex N} {t : ℕ} :
    hittingTime A x ≤ t ↔ ∃ s ≤ t, x s ∈ A := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 : ((t + 1 : ℕ) : ℕ∞) ≤ hittingTime A x := le_iInf₂ fun s hs ↦ by
      have : t < s := by
        by_contra hst
        exact hcon s (not_lt.1 hst) hs
      exact_mod_cast this
    have h2 := h1.trans h
    have h3 : t + 1 ≤ t := by exact_mod_cast h2
    omega
  · rintro ⟨s, hs, hsA⟩
    exact (iInf₂_le s hsA).trans (by exact_mod_cast hs)

/-- We have `inf {t : x_t ∈ A} < inf {t : x_t ∈ B}` if and only if the path visits `A`, and it does not visit `B` up to
this time. -/
theorem hittingTime_lt_iff {A B : Set (Vertex N)} {x : ℕ → Vertex N} :
    hittingTime A x < hittingTime B x ↔ ∃ s, x s ∈ A ∧ ∀ r ≤ s, x r ∉ B := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 h.ne_top
    obtain ⟨s, hs, hsA⟩ := hittingTime_le_iff.1 ht.symm.le
    refine ⟨s, hsA, fun r hr hrB ↦ h.not_ge ?_⟩
    rw [← ht]
    exact hittingTime_le_iff.2 ⟨r, hr.trans hs, hrB⟩
  · rintro ⟨s, hsA, hs⟩
    have h1 : hittingTime A x ≤ s := hittingTime_le_iff.2 ⟨s, le_rfl, hsA⟩
    refine h1.trans_lt (lt_of_not_ge fun h2 ↦ ?_)
    obtain ⟨r, hr, hrB⟩ := hittingTime_le_iff.1 h2
    exact hs r hr hrB

/-- The event `{τ < ξ}`. -/
theorem hitsPNEFirst_iff {o : RandomGames.Orientation N} {x : ℕ → Vertex N} :
    RandomGames.HitsPNEFirst o x ↔
      hittingTime (pneSet (edgeSet o)) x < hittingTime (trapVertices (edgeSet o)) x := by
  rw [hittingTime_lt_iff]
  refine exists_congr fun s ↦ and_congr mem_pneSet_edgeSet.symm (forall₂_congr fun r _ ↦ ?_)
  constructor
  · rintro h ⟨T, hT, hrT⟩
    exact h T (isTrap_edgeSet.1 hT) hrT
  · exact fun h T hT hrT ↦ h ⟨T, isTrap_edgeSet.2 hT, hrT⟩

/-! ### Random games and Assumption 1.2 -/

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ}
  [IsProbabilityMeasure ν] {g : Fin N → Vertex N → Ω → ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
theorem IsRandomGame.isIIDPayoff (h : IsRandomGame P ν g) : RandomGames.IsIIDPayoff P ν g :=
  ⟨h.measurable, h.indep, h.law⟩

theorem alpha_eq (ν : Measure ℝ) : alpha ν = RandomGames.tieProb ν := rfl

omit [MeasurableSpace Ω] in
theorem orientedCube_eq (g : Fin N → Vertex N → Ω → ℝ) (ω : Ω) :
    orientedCube g ω = edgeSet (RandomGames.ofPayoff fun i u ↦ g i u ω) := orientedEdges_eq _

omit [MeasurableSpace Ω] in
theorem setOf_orientedCube_eq (g : Fin N → Vertex N → Ω → ℝ) (o : RandomGames.Orientation N) :
    {ω | orientedCube g ω = edgeSet o} = {ω | RandomGames.ofPayoff (fun i u ↦ g i u ω) = o} := by
  ext ω
  simp only [Set.mem_ofPred_eq, orientedCube_eq]
  exact edgeSet_injective.eq_iff

/-- All partial orientations of the hypercube are possible outcomes of the oriented hypercube. -/
theorem IsRandomGame.measure_ne_zero (h : IsRandomGame P ν g) (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1)
    (o : RandomGames.Orientation N) : P {ω | RandomGames.ofPayoff (fun i u ↦ g i u ω) = o} ≠ 0 := by
  have hα' : 0 < RandomGames.tieProb ν ∧ RandomGames.tieProb ν < 1 := hα
  have h0 : 0 < (1 - RandomGames.tieProb ν) / 2 := by linarith [hα'.2]
  have h1 : (1 - RandomGames.tieProb ν) / 2 < 1 / 2 := by linarith [hα'.1]
  have h2 := RandomGames.measureReal_ofPayoff h.measurable h.indep h.law h0.le h1.le o
  have h3 : 0 < (RandomGames.signLaw ((1 - RandomGames.tieProb ν) / 2) h0.le h1.le).wt o := by
    refine Finset.prod_pos fun e _ ↦ ?_
    by_cases hs : o e = 0
    · rw [hs, RandomGames.signLaw_zero]
      linarith
    · rw [RandomGames.signLaw_of_ne h0.le h1.le hs]
      exact h0
  rw [← h2, measureReal_def] at h3
  exact fun h4 ↦ by simp [h4] at h3

theorem IsAdmissible.eq_of_mem_pneSet {κ₁ κ₂ : ℝ} {H : Set (Vertex N × Vertex N)} {p : Vertex N → Vertex N → ℝ}
    (h : IsAdmissible κ₁ κ₂ H p) {x : Vertex N} (hx : x ∈ pneSet H) (y : Vertex N) :
    p x y = if y = x then 1 else 0 := by
  by_cases hy : y = x
  · rw [if_pos hy, hy, h.of_mem_pneSet x hx]
  · rw [if_neg hy]
    have h1 := Finset.add_sum_erase Finset.univ (p x) (Finset.mem_univ x)
    rw [h.sum_eq_one, h.of_mem_pneSet x hx] at h1
    have h2 : ∑ z ∈ Finset.univ.erase x, p x z = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ h.nonneg x z).1 h2 y
      (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩)

/-- Admissible transition probabilities for all partial orientations that depend only on the edges at the present
position are transition probabilities in the sense of the library. -/
theorem isTransition_of_isAdmissible {κ₁ κ₂ : ℝ} {p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ}
    (hadm : ∀ o : RandomGames.Orientation N, IsAdmissible κ₁ κ₂ (edgeSet o) (p (edgeSet o)))
    (h2 : ∀ (o o' : RandomGames.Orientation N) (x : Vertex N),
      (∀ y, Adj x y → ((x, y) ∈ edgeSet o ↔ (x, y) ∈ edgeSet o') ∧ ((y, x) ∈ edgeSet o ↔ (y, x) ∈ edgeSet o')) →
      ∀ y, Adj x y → p (edgeSet o) x y = p (edgeSet o') x y) :
    RandomGames.IsTransition (fun o ↦ p (edgeSet o)) (κ₁ * (N : ℝ) ^ (-κ₂)) := by
  refine ⟨fun o ↦ (hadm o).nonneg, fun o ↦ (hadm o).sum_eq_one,
    fun o x hx ↦ (hadm o).of_mem_pneSet x (mem_pneSet_edgeSet.2 hx), fun o x y hx hy ↦ ?_, fun o x y hxy ↦ ?_,
    fun o o' x hoo' ↦ ?_⟩
  · exact adj_iff.1 ((hadm o).adj x (fun h ↦ hx (mem_pneSet_edgeSet.1 h)) y hy)
  · exact (hadm o).le x (fun h ↦ h y hxy) y (adj_iff.2 hxy.adj) hxy
  · -- the transition probabilities depend only on the edges that are incident to `x`
    have h3 : ∀ y, Adj x y → ((x, y) ∈ edgeSet o ↔ (x, y) ∈ edgeSet o') ∧
        ((y, x) ∈ edgeSet o ↔ (y, x) ∈ edgeSet o') := fun y hy ↦ by
      obtain ⟨i, rfl⟩ := adj_iff.1 hy
      have h4 : ∀ o : RandomGames.Orientation N, RandomGames.Arc o (RandomGames.Profile.flip x i) x ↔
          RandomGames.Out o (RandomGames.Profile.flip x i) i := fun o ↦ by
        rw [← RandomGames.arc_flip_iff, RandomGames.Profile.flip_flip]
      rw [mem_edgeSet, mem_edgeSet, mem_edgeSet, mem_edgeSet, RandomGames.arc_flip_iff, RandomGames.arc_flip_iff,
        h4, h4, RandomGames.out_flip_iff, RandomGames.out_flip_iff, RandomGames.Out, RandomGames.Out, hoo' i]
      exact ⟨Iff.rfl, Iff.rfl⟩
    have h5 : x ∈ pneSet (edgeSet o) ↔ x ∈ pneSet (edgeSet o') := by
      refine forall_congr' fun y ↦ ?_
      by_cases hy : Adj x y
      · exact not_congr (h3 y hy).1
      · exact iff_of_true (fun h ↦ hy (adj_iff.2 (RandomGames.Arc.adj h)))
          fun h ↦ hy (adj_iff.2 (RandomGames.Arc.adj h))
    funext y
    by_cases hx : x ∈ pneSet (edgeSet o)
    · rw [(hadm o).eq_of_mem_pneSet hx, (hadm o').eq_of_mem_pneSet (h5.1 hx)]
    · by_cases hy : Adj x y
      · exact h2 _ _ x h3 y hy
      · rw [not_not.1 fun h ↦ hy ((hadm o).adj x hx y h),
          not_not.1 fun h ↦ hy ((hadm o').adj x (fun h ↦ hx (h5.2 h)) y h)]

/-- The transition probabilities for the oriented hypercubes of the library. -/
theorem AreTransitionProbabilities.isTransition {κ₁ κ₂ : ℝ}
    {p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ}
    (h : AreTransitionProbabilities P κ₁ κ₂ (orientedCube g) p) (hg : IsRandomGame P ν g)
    (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) :
    RandomGames.IsTransition (fun o ↦ p (edgeSet o)) (κ₁ * (N : ℝ) ^ (-κ₂)) := by
  have hpos : ∀ o : RandomGames.Orientation N, P {ω | orientedCube g ω = edgeSet o} ≠ 0 := fun o ↦ by
    rw [setOf_orientedCube_eq]
    exact hg.measure_ne_zero hα o
  exact isTransition_of_isAdmissible (fun o ↦ h.admissible (edgeSet o) (hpos o))
    fun o o' x h3 y hy ↦ h.congr _ _ (hpos o) (hpos o') x h3 y hy

/-- Under Assumption 1.2 there are transition probabilities for the oriented hypercubes of the library. -/
theorem SatisfiesAssumption.exists_chain {κ₁ κ₂ : ℝ} {X : ℕ → Ω → Vertex N}
    (h : SatisfiesAssumption P κ₁ κ₂ (orientedCube g) X) (hg : IsRandomGame P ν g)
    (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) (hX : ∀ t, Measurable (X t)) :
    ∃ p, RandomGames.IsTransition p (κ₁ * (N : ℝ) ^ (-κ₂)) ∧
      RandomGames.IsQuenchedChain P (fun ω ↦ RandomGames.ofPayoff fun i u ↦ g i u ω) X p := by
  obtain ⟨p, h1, h2⟩ := h
  have hpos : ∀ o : RandomGames.Orientation N, P {ω | orientedCube g ω = edgeSet o} ≠ 0 := fun o ↦ by
    rw [setOf_orientedCube_eq]
    exact hg.measure_ne_zero hα o
  refine ⟨fun o ↦ p (edgeSet o), h1.isTransition hg hα, fun o _ ↦ ?_, fun o _ t x ↦ ?_⟩
  · have h3 := (h2 (edgeSet o) (hpos o)).start
    rwa [quenched, setOf_orientedCube_eq] at h3
  · have h3 := (h2 (edgeSet o) (hpos o)).step t x
    rw [quenched, setOf_orientedCube_eq] at h3
    have h4 : {ω | ∀ s ≤ t + 1, X s ω = x s} = {ω | ∀ s ≤ t, X s ω = x s} ∩ {ω | X (t + 1) ω = x (t + 1)} := by
      ext ω
      constructor
      · exact fun h ↦ ⟨fun s hs ↦ h s (by omega), h (t + 1) le_rfl⟩
      · rintro ⟨h5, h6⟩ s hs
        rcases Nat.le_succ_iff.1 hs with hs | rfl
        · exact h5 s hs
        · exact h6
    have h5 : MeasurableSet {ω | ∀ s ≤ t, X s ω = x s} := by
      have h6 : {ω | ∀ s ≤ t, X s ω = x s} = ⋂ s, ⋂ (_ : s ≤ t), X s ⁻¹' {x s} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      rw [h6]
      exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦ hX s (measurableSet_singleton _)
    by_cases h7 : ProbabilityTheory.cond P {ω | RandomGames.ofPayoff (fun i u ↦ g i u ω) = o}
        {ω | ∀ s ≤ t, X s ω = x s} = 0
    · rw [h4, measure_mono_null Set.inter_subset_left h7, h7, zero_mul]
    · rw [h4, ← cond_mul_eq_inter h5, h3 h7, mul_comm]

end Random

end StatementCheck
