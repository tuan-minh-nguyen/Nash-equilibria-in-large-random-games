module

public import StatementCheck.Extension
public import StatementCheck.Percolation
public import StatementCheck.Transition

/-! # The construction of random games and of the processes

* `Sample`, `sampleLaw`: the payoffs and the clocks for all numbers of players.
* `isRandomGame_sample`, `satisfiesAssumption_sample`: the payoffs are those of random games, and the process that is
  constructed from the clocks satisfies Assumption 1.2.
* `exists_areDiscoveryTimes`: the times `S_k` exist for each path.
* `isExtension_sample`: the process `X̃` that is constructed from the clocks satisfies the condition in Definition 3.1.
* `isBondPercolation_sample`: independent states of the edges define a bond percolation. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace StatementCheck

/-! ### The existence of the processes -/

section Existence

/-- The transition probabilities for the oriented hypercubes of the library. -/
theorem IsAdmissibleFamily.isTransition {N : ℕ} {κ₁ κ₂ : ℝ}
    {p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ} (h : IsAdmissibleFamily κ₁ κ₂ p) :
    RandomGames.IsTransition (fun o ↦ p (edgeSet o)) (κ₁ * (N : ℝ) ^ (-κ₂)) := by
  have hadm : ∀ o : RandomGames.Orientation N, IsAdmissible κ₁ κ₂ (edgeSet o) (p (edgeSet o)) := fun o ↦ by
    obtain ⟨g, rfl⟩ := exists_ofPayoff_eq o
    exact orientedEdges_eq g ▸ h.1 g
  refine isTransition_of_isAdmissible hadm fun o o' x ho ↦ ?_
  obtain ⟨g, rfl⟩ := exists_ofPayoff_eq o
  obtain ⟨g', rfl⟩ := exists_ofPayoff_eq o'
  rw [← orientedEdges_eq, ← orientedEdges_eq] at ho ⊢
  exact h.2 g g' x ho

/-- The payoffs and the clocks for all numbers of players. -/
abbrev Sample : Type :=
  ((Σ N : ℕ, Fin N × Vertex N) → ℝ) × ∀ N : ℕ, RandomGames.Clocks N

/-- The payoffs are independent with the law `ν`, and they are independent of the clocks. -/
noncomputable def sampleLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measure Sample :=
  (Measure.infinitePi fun _ ↦ ν).prod (Measure.infinitePi fun N ↦ RandomGames.clocksLaw N)

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (sampleLaw ν) := by
  rw [sampleLaw]
  infer_instance

theorem measurePreserving_payoffs (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.fst (sampleLaw ν) (Measure.infinitePi fun _ : Σ N : ℕ, Fin N × Vertex N ↦ ν) :=
  measurePreserving_fst

/-- Independent random variables stay independent if they are composed with a measure preserving map. -/
theorem iIndepFun_comp {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω → Ω'} (hf : MeasurePreserving f P P') {Y : ι → Ω' → ℝ} (hY : ∀ i, Measurable (Y i))
    (h : iIndepFun Y P') : iIndepFun (fun i ω ↦ Y i (f ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have h1 := h.measure_inter_preimage_eq_mul S hsets
  have h2 : ∀ i ∈ S, MeasurableSet (Y i ⁻¹' sets i) := fun i hi ↦ hY i (hsets i hi)
  have h3 : (⋂ i ∈ S, (fun ω ↦ Y i (f ω)) ⁻¹' sets i) = f ⁻¹' ⋂ i ∈ S, Y i ⁻¹' sets i := by
    simp only [Set.preimage_iInter]
    rfl
  rw [h3, hf.measure_preimage (Finset.measurableSet_biInter S h2).nullMeasurableSet, h1]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← hf.measure_preimage (h2 i hi).nullMeasurableSet]
  rfl

theorem isRandomGame_sample (ν : Measure ℝ) [IsProbabilityMeasure ν] (N : ℕ) :
    IsRandomGame (sampleLaw ν) ν fun i u (ω : Sample) ↦ ω.1 ⟨N, i, u⟩ := by
  refine ⟨fun i u ↦ (measurable_pi_apply _).comp measurable_fst, ?_, fun i u ↦ ?_⟩
  · have h1 : iIndepFun (fun (a : Σ N : ℕ, Fin N × Vertex N) (y : (Σ N : ℕ, Fin N × Vertex N) → ℝ) ↦ y a)
        (Measure.infinitePi fun _ : Σ N : ℕ, Fin N × Vertex N ↦ ν) :=
      iIndepFun_infinitePi (P := fun _ ↦ ν) (X := fun _ y ↦ y) fun _ ↦ measurable_id
    have h2 := iIndepFun_comp (measurePreserving_payoffs ν) (fun a ↦ measurable_pi_apply a) h1
    exact h2.precomp (g := fun a : Fin N × Vertex N ↦ (⟨N, a⟩ : Σ N : ℕ, Fin N × Vertex N))
      fun a b h ↦ by simpa using h
  · exact ((measurePreserving_eval_infinitePi (fun _ : Σ N : ℕ, Fin N × Vertex N ↦ ν) ⟨N, i, u⟩).comp
      (measurePreserving_payoffs ν)).map_eq

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {N : ℕ} {κ₁ κ₂ : ℝ}
  {p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ}

/-- The oriented hypercube of the game with `N` players. -/
noncomputable def sampleCube (N : ℕ) (ω : Sample) : RandomGames.Orientation N :=
  RandomGames.ofPayoff fun i u ↦ ω.1 ⟨N, i, u⟩

/-- The process with `N` players that is constructed from the clocks. -/
noncomputable def sampleWalk (p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ) (t : ℕ) (ω : Sample) :
    Vertex N := RandomGames.origWalk (fun o ↦ p (edgeSet o)) (sampleCube N ω) (ω.2 N) t

theorem measurableSet_sampleCube (o : RandomGames.Orientation N) :
    MeasurableSet {y : (Σ N : ℕ, Fin N × Vertex N) → ℝ | RandomGames.ofPayoff (fun i u ↦ y ⟨N, i, u⟩) = o} :=
  RandomGames.measurableSet_ofPayoff_eq (fun _ _ ↦ measurable_pi_apply _) o

theorem measurable_sampleWalk (hN : 1 ≤ N) (hp : IsAdmissibleFamily κ₁ κ₂ p) (t : ℕ) :
    Measurable (sampleWalk p t) := by
  refine measurable_to_countable' fun v ↦ ?_
  have h1 : sampleWalk p t ⁻¹' {v} = ⋃ o, ({ω : Sample | sampleCube N ω = o} ∩
      {ω : Sample | RandomGames.origWalk (fun o ↦ p (edgeSet o)) o (ω.2 N) t = v}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨o, h, h'⟩ ↦ by rw [sampleWalk, h, h']⟩
  rw [h1]
  refine MeasurableSet.iUnion fun o ↦ (measurable_fst (measurableSet_sampleCube o)).inter ?_
  exact ((measurable_pi_apply N).comp measurable_snd)
    (RandomGames.measurableSet_origWalk hN hp.isTransition o t v)

/-- The quenched probabilities of the events that depend on finitely many steps. -/
theorem quenched_sampleWalk (hN : 1 ≤ N) (hp : IsAdmissibleFamily κ₁ κ₂ p) {o : RandomGames.Orientation N}
    (ho : sampleLaw ν {ω | sampleCube N ω = o} ≠ 0) (t : ℕ) (x : ℕ → Vertex N) :
    ProbabilityTheory.cond (sampleLaw ν) {ω | sampleCube N ω = o} {ω | ∀ s ≤ t, sampleWalk p s ω = x s} =
      RandomGames.clocksLaw N {χ | ∀ s ≤ t, RandomGames.origWalk (fun o ↦ p (edgeSet o)) o χ s = x s} := by
  have hC : MeasurableSet
      {χ | ∀ s ≤ t, RandomGames.origWalk (fun o ↦ p (edgeSet o)) o χ s = x s} := by
    have h1 : {χ | ∀ s ≤ t, RandomGames.origWalk (fun o ↦ p (edgeSet o)) o χ s = x s} =
        ⋂ s, ⋂ (_ : s ≤ t), {χ | RandomGames.origWalk (fun o ↦ p (edgeSet o)) o χ s = x s} := by
      ext χ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h1]
    exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦
      RandomGames.measurableSet_origWalk hN hp.isTransition o s _
  have h2 : {ω : Sample | sampleCube N ω = o} ∩ {ω | ∀ s ≤ t, sampleWalk p s ω = x s} =
      {y | RandomGames.ofPayoff (fun i u ↦ y ⟨N, i, u⟩) = o} ×ˢ
        ((fun χ : ∀ N, RandomGames.Clocks N ↦ χ N) ⁻¹'
          {χ | ∀ s ≤ t, RandomGames.origWalk (fun o ↦ p (edgeSet o)) o χ s = x s}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage]
    refine and_congr_right fun h ↦ forall₂_congr fun s _ ↦ ?_
    have h3 : sampleCube N ω = o := h
    rw [sampleWalk, h3]
  have h3 : {ω : Sample | sampleCube N ω = o} =
      {y | RandomGames.ofPayoff (fun i u ↦ y ⟨N, i, u⟩) = o} ×ˢ Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  have h4 : sampleLaw ν {ω | sampleCube N ω = o} = Measure.infinitePi (fun _ : Σ N : ℕ, Fin N × Vertex N ↦ ν)
      {y | RandomGames.ofPayoff (fun i u ↦ y ⟨N, i, u⟩) = o} := by
    rw [h3, sampleLaw, Measure.prod_prod, measure_univ, mul_one]
  have h5 : MeasurableSet {ω : Sample | sampleCube N ω = o} := measurable_fst (measurableSet_sampleCube o)
  rw [cond_apply h5, h2, h4, sampleLaw, Measure.prod_prod,
    (measurePreserving_eval_infinitePi RandomGames.clocksLaw N).measure_preimage hC.nullMeasurableSet, ← mul_assoc]
  rw [h4] at ho
  rw [ENNReal.inv_mul_cancel ho (measure_ne_top _ _), one_mul]

theorem setOf_sampleCube (o : RandomGames.Orientation N) :
    {ω : Sample | orientedCube (fun i u (ω : Sample) ↦ ω.1 ⟨N, i, u⟩) ω = edgeSet o} =
      {ω | sampleCube N ω = o} := setOf_orientedCube_eq _ o

/-- The process satisfies Assumption 1.2. -/
theorem satisfiesAssumption_sample (hN : 1 ≤ N) (hp : IsAdmissibleFamily κ₁ κ₂ p) :
    SatisfiesAssumption (sampleLaw ν) κ₁ κ₂ (orientedCube fun i u (ω : Sample) ↦ ω.1 ⟨N, i, u⟩)
      fun t ω ↦ sampleWalk p t ω := by
  -- each possible outcome is the oriented hypercube of a game
  have hout : ∀ H, sampleLaw ν {ω | orientedCube (fun i u (ω : Sample) ↦ ω.1 ⟨N, i, u⟩) ω = H} ≠ 0 →
      ∃ g : Fin N → Vertex N → ℝ, orientedEdges g = H := fun H hH ↦ by
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hH
    exact ⟨_, hω⟩
  refine ⟨p, ⟨fun H hH ↦ ?_, fun H H' hH hH' x h ↦ ?_⟩, fun H hH ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hout H hH
    exact hp.1 g
  · obtain ⟨g, rfl⟩ := hout H hH
    obtain ⟨g', rfl⟩ := hout H' hH'
    exact hp.2 g g' x h
  · obtain ⟨g, rfl⟩ := hout H hH
    have hg := orientedEdges_eq g
    generalize RandomGames.ofPayoff g = o at hg
    rw [hg] at hH ⊢
    rw [quenched, setOf_sampleCube]
    rw [setOf_sampleCube] at hH
    have := cond_isProbabilityMeasure (μ := sampleLaw ν) hH
    have hcyl := quenched_sampleWalk (ν := ν) hN hp hH
    constructor
    · have h1 : {ω : Sample | sampleWalk p 0 ω = zero N} = Set.univ := Set.eq_univ_of_forall fun ω ↦ rfl
      rw [h1, measure_univ]
    · intro t x hx
      have h2 : {ω : Sample | ∀ s ≤ t, sampleWalk p s ω = x s} ∩ {ω | sampleWalk p (t + 1) ω = x (t + 1)} =
          {ω | ∀ s ≤ t + 1, sampleWalk p s ω = x s} := by
        ext ω
        constructor
        · rintro ⟨h3, h4⟩ s hs
          rcases Nat.le_succ_iff.1 hs with hs | rfl
          · exact h3 s hs
          · exact h4
        · exact fun h ↦ ⟨fun s hs ↦ h s (by omega), h (t + 1) le_rfl⟩
      have h3 : MeasurableSet {ω : Sample | ∀ s ≤ t, sampleWalk p s ω = x s} := by
        have h4 : {ω : Sample | ∀ s ≤ t, sampleWalk p s ω = x s} =
            ⋂ s, ⋂ (_ : s ≤ t), sampleWalk p s ⁻¹' {x s} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
        rw [h4]
        exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦
          measurable_sampleWalk hN hp s (measurableSet_singleton _)
      rw [cond_apply h3, h2, hcyl, hcyl, RandomGames.clocksLaw_cylinder_succ hN hp.isTransition, ← mul_assoc,
        ENNReal.inv_mul_cancel (hcyl t x ▸ hx) (measure_ne_top _ _), one_mul]

/-! ### The existence of the random variables in Section 3 -/

/-- The times `S_k` exist for each path. -/
theorem exists_areDiscoveryTimes (β : ℝ) (D : Set (Vertex N)) (x : ℕ → Vertex N) :
    ∃ S, AreDiscoveryTimes β D x S := by
  -- the time `S_{k+1}` for given values of `S_0, …, S_k`
  let next : (ℕ → ℕ∞) → ℕ → ℕ∞ := fun S k ↦ ⨅ (t : ℕ) (_ : S k < t ∧ x t ∈ neighbourhood β D ∧
    ∀ j, 1 ≤ j → j ≤ k → x t ∉ cluster β D (x (S j).toNat)), (t : ℕ∞)
  let F : ℕ → ℕ → ℕ∞ := fun k ↦ Nat.rec (fun _ ↦ 0) (fun k S ↦ Function.update S (k + 1) (next S k)) k
  have hF : ∀ k, F (k + 1) = Function.update (F k) (k + 1) (next (F k) k) := fun _ ↦ rfl
  have h1 : ∀ k j, j ≤ k → F k j = F j j := by
    intro k
    induction k with
    | zero => exact fun j hj ↦ by rw [Nat.le_zero.1 hj]
    | succ k ih =>
      intro j hj
      rcases Nat.le_succ_iff.1 hj with hj | rfl
      · rw [hF, Function.update_of_ne (by omega), ih j hj]
      · rfl
  refine ⟨fun k ↦ F k k, rfl, fun k ↦ ?_⟩
  have h2 : F (k + 1) (k + 1) = next (F k) k := by rw [hF, Function.update_self]
  simp only [h2, next]
  refine iInf_congr fun t ↦ iInf_congr_Prop (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_) fun _ ↦ rfl
  exact forall_congr' fun j ↦ forall₂_congr fun _ hj ↦ by rw [h1 k j hj]

omit [IsProbabilityMeasure ν] in
/-- A random game stays a random game if the payoffs are composed with a measure preserving map. -/
theorem IsRandomGame.comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {g : Fin N → Vertex N → Ω' → ℝ} (h : IsRandomGame P' ν g) {f : Ω → Ω'} (hf : MeasurePreserving f P P') :
    IsRandomGame P ν fun i u ω ↦ g i u (f ω) := by
  refine ⟨fun i u ↦ (h.measurable i u).comp hf.measurable, iIndepFun_comp hf (fun a ↦ h.measurable a.1 a.2) h.indep,
    fun i u ↦ ?_⟩
  rw [← h.law i u, ← hf.map_eq, Measure.map_map (h.measurable i u) hf.measurable]
  rfl

/-- The payoffs, the clocks of the process, and the clocks of the vertices, for all numbers of players. -/
abbrev Sample' : Type := Sample × ∀ N : ℕ, Vertex N → ℝ

/-- The law of the clocks of the vertices. -/
noncomputable def vertexClockLaw : Measure (∀ N : ℕ, Vertex N → ℝ) :=
  Measure.infinitePi fun N ↦ Measure.pi fun _ : Vertex N ↦ expMeasure 1

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure vertexClockLaw := by
  rw [vertexClockLaw]
  infer_instance

/-- The extension of the process with `N` players that is constructed from the clocks. -/
noncomputable def sampleExtension (β : ℝ) (p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ) (t : ℕ)
    (ω : Sample') : Vertex N :=
  RandomGames.walk (fun o ↦ p (edgeSet o)) (sampleCube N ω.1) (designatedFor β (ω.2 N) (sampleCube N ω.1))
    (ω.1.2 N) t

/-- The event that the oriented hypercube is `o`, that `A` is the set of the designated vertices, and that the path belongs
to a set. -/
theorem measure_sample' (β : ℝ) (o : RandomGames.Orientation N) (A : Finset (Vertex N)) {C : Set (RandomGames.Clocks N)}
    (hC : MeasurableSet C) :
    ((sampleLaw ν).prod vertexClockLaw) {ω | (sampleCube N ω.1 = o ∧ ω.1.2 N ∈ C) ∧ designatedFor β (ω.2 N) o = A} =
      sampleLaw ν {ω | sampleCube N ω = o} * RandomGames.clocksLaw N C *
        vertexClockLaw {y | designatedFor β (y N) o = A} := by
  have h1 : {ω : Sample' | (sampleCube N ω.1 = o ∧ ω.1.2 N ∈ C) ∧ designatedFor β (ω.2 N) o = A} =
      ({y | RandomGames.ofPayoff (fun i u ↦ y ⟨N, i, u⟩) = o} ×ˢ ((fun χ : ∀ N, RandomGames.Clocks N ↦ χ N) ⁻¹' C)) ×ˢ
        {y | designatedFor β (y N) o = A} := rfl
  have h2 : {ω : Sample | sampleCube N ω = o} =
      {y | RandomGames.ofPayoff (fun i u ↦ y ⟨N, i, u⟩) = o} ×ˢ Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  rw [h1, Measure.prod_prod, h2, sampleLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
    (measurePreserving_eval_infinitePi RandomGames.clocksLaw N).measure_preimage hC.nullMeasurableSet]

theorem measurableSet_sample_designatedFor (β : ℝ) (o : RandomGames.Orientation N) (A : Finset (Vertex N)) :
    MeasurableSet {ω : Sample' | designatedFor β (ω.2 N) o = A} :=
  (show Measurable fun ω : Sample' ↦ ω.2 N from (measurable_pi_apply N).comp measurable_snd)
    (measurableSet_designatedFor o A)

theorem measurable_sampleExtension (β : ℝ) (hN : 1 ≤ N) (hp : IsAdmissibleFamily κ₁ κ₂ p) (t : ℕ) :
    Measurable (sampleExtension β p t) := by
  refine measurable_to_countable' fun v ↦ ?_
  have h1 : sampleExtension β p t ⁻¹' {v} = ⋃ o, ⋃ A, (({ω : Sample' | sampleCube N ω.1 = o} ∩
      {ω : Sample' | designatedFor β (ω.2 N) o = A}) ∩
        {ω : Sample' | RandomGames.walk (fun o ↦ p (edgeSet o)) o A (ω.1.2 N) t = v}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · exact fun h ↦ ⟨_, _, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨o, A, ⟨rfl, rfl⟩, h⟩
      exact h
  rw [h1]
  refine MeasurableSet.iUnion fun o ↦ MeasurableSet.iUnion fun A ↦ MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
  · exact (measurable_fst.comp measurable_fst) (measurableSet_sampleCube o)
  · exact measurableSet_sample_designatedFor β o A
  · exact ((measurable_pi_apply N).comp (measurable_snd.comp measurable_fst))
      (RandomGames.measurable_walk hN hp.isTransition o A t (measurableSet_singleton v))

theorem designatedSet_sample (β : ℝ) (ω : Sample') :
    designatedSet β (orientedCube (fun i u (ω : Sample') ↦ ω.1.1 ⟨N, i, u⟩) ω) (ω.2 N) =
      designatedFor β (ω.2 N) (sampleCube N ω.1) := by
  rw [orientedCube_eq, designatedSet_edgeSet]
  rfl

/-- The extension satisfies the condition in Definition 3.1. -/
theorem isExtension_sample (β : ℝ) (hN : 1 ≤ N) (hp : IsAdmissibleFamily κ₁ κ₂ p) :
    IsExtension ((sampleLaw ν).prod vertexClockLaw) (orientedCube fun i u (ω : Sample') ↦ ω.1.1 ⟨N, i, u⟩)
      (fun ω ↦ designatedSet β (orientedCube (fun i u (ω : Sample') ↦ ω.1.1 ⟨N, i, u⟩) ω) (ω.2 N)) p
      (sampleExtension β p) := by
  -- the possible values of the oriented hypercube and of the set of the designated vertices
  have hval : ∀ H A, ((sampleLaw ν).prod vertexClockLaw)
      {ω | orientedCube (fun i u (ω : Sample') ↦ ω.1.1 ⟨N, i, u⟩) ω = H ∧
        designatedSet β (orientedCube (fun i u (ω : Sample') ↦ ω.1.1 ⟨N, i, u⟩) ω) (ω.2 N) = A} ≠ 0 →
      ∃ (o : RandomGames.Orientation N) (A' : Finset (Vertex N)), edgeSet o = H ∧ (A' : Set (Vertex N)) = A := by
    intro H A h
    obtain ⟨ω, h1, h2⟩ := nonempty_of_measure_ne_zero h
    exact ⟨_, _, (orientedCube_eq _ _).symm.trans h1, (designatedSet_sample β ω).symm.trans h2⟩
  have hset : ∀ (o : RandomGames.Orientation N) (A : Finset (Vertex N)),
      {ω : Sample' | orientedCube (fun i u (ω : Sample') ↦ ω.1.1 ⟨N, i, u⟩) ω = edgeSet o ∧
        designatedSet β (orientedCube (fun i u (ω : Sample') ↦ ω.1.1 ⟨N, i, u⟩) ω) (ω.2 N) = A} =
      {ω | (sampleCube N ω.1 = o ∧ ω.1.2 N ∈ (Set.univ : Set (RandomGames.Clocks N))) ∧
        designatedFor β (ω.2 N) o = A} := by
    intro o A
    ext ω
    have h1 : orientedCube (fun i u (ω : Sample') ↦ ω.1.1 ⟨N, i, u⟩) ω = edgeSet o ↔ sampleCube N ω.1 = o := by
      rw [orientedCube_eq]
      exact edgeSet_injective.eq_iff
    rw [Set.mem_ofPred_eq, designatedSet_sample, Finset.coe_inj, h1]
    simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true]
    exact and_congr_right fun h ↦ by rw [h]
  -- the conditional probabilities of the events that depend on finitely many steps
  have hcyl : ∀ (o : RandomGames.Orientation N) (A : Finset (Vertex N)), ((sampleLaw ν).prod vertexClockLaw)
      {ω : Sample' | (sampleCube N ω.1 = o ∧ ω.1.2 N ∈ (Set.univ : Set (RandomGames.Clocks N))) ∧
        designatedFor β (ω.2 N) o = A} ≠ 0 → ∀ (t : ℕ) (x : ℕ → Vertex N),
      ProbabilityTheory.cond ((sampleLaw ν).prod vertexClockLaw)
        {ω : Sample' | (sampleCube N ω.1 = o ∧ ω.1.2 N ∈ (Set.univ : Set (RandomGames.Clocks N))) ∧
          designatedFor β (ω.2 N) o = A} {ω | ∀ s ≤ t, sampleExtension β p s ω = x s} =
        RandomGames.clocksLaw N {χ | ∀ s ≤ t, RandomGames.walk (fun o ↦ p (edgeSet o)) o A χ s = x s} := by
    intro o A hoA t x
    have hE : MeasurableSet {ω : Sample' | (sampleCube N ω.1 = o ∧ ω.1.2 N ∈ (Set.univ : Set (RandomGames.Clocks N))) ∧
        designatedFor β (ω.2 N) o = A} := by
      refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
      · exact (measurable_fst.comp measurable_fst) (measurableSet_sampleCube o)
      · exact MeasurableSet.univ
      · exact measurableSet_sample_designatedFor β o A
    have hC := measurableSet_path_le (RandomGames.measurable_walk hN hp.isTransition o A) t x
    have h2 : {ω : Sample' | (sampleCube N ω.1 = o ∧ ω.1.2 N ∈ (Set.univ : Set (RandomGames.Clocks N))) ∧
        designatedFor β (ω.2 N) o = A} ∩ {ω | ∀ s ≤ t, sampleExtension β p s ω = x s} =
        {ω | (sampleCube N ω.1 = o ∧
          ω.1.2 N ∈ {χ | ∀ s ≤ t, RandomGames.walk (fun o ↦ p (edgeSet o)) o A χ s = x s}) ∧
            designatedFor β (ω.2 N) o = A} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true]
      constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        refine ⟨⟨h3, fun s hs ↦ ?_⟩, h4⟩
        have h6 := h5 s hs
        rwa [sampleExtension, h3, h4] at h6
      · rintro ⟨⟨h3, h5⟩, h4⟩
        exact ⟨⟨h3, h4⟩, fun s hs ↦ by rw [sampleExtension, h3, h4]; exact h5 s hs⟩
    rw [measure_sample' β o A MeasurableSet.univ, measure_univ, mul_one] at hoA
    rw [cond_apply hE, h2, measure_sample' β o A hC, measure_sample' β o A MeasurableSet.univ, measure_univ, mul_one,
      mul_right_comm, ← mul_assoc, ENNReal.inv_mul_cancel hoA (by finiteness), one_mul]
  constructor
  · intro H A h
    obtain ⟨o, A', rfl, rfl⟩ := hval H A h
    rw [hset] at h ⊢
    have := cond_isProbabilityMeasure (μ := (sampleLaw ν).prod vertexClockLaw) h
    have h1 : {ω : Sample' | sampleExtension β p 0 ω = zero N} = Set.univ := Set.eq_univ_of_forall fun ω ↦ rfl
    rw [h1, measure_univ]
  · intro H A h t x hx
    obtain ⟨o, A', rfl, rfl⟩ := hval H A h
    rw [hset] at h hx ⊢
    have h2 : {ω : Sample' | ∀ s ≤ t, sampleExtension β p s ω = x s} ∩
        {ω | sampleExtension β p (t + 1) ω = x (t + 1)} =
        {ω | ∀ s ≤ t + 1, sampleExtension β p s ω = x s} := by
      ext ω
      constructor
      · rintro ⟨h3, h4⟩ s hs
        rcases Nat.le_succ_iff.1 hs with hs | rfl
        · exact h3 s hs
        · exact h4
      · exact fun h ↦ ⟨fun s hs ↦ h s (by omega), h (t + 1) le_rfl⟩
    rw [cond_apply (measurableSet_path_le (measurable_sampleExtension β hN hp) t x), h2, hcyl o A' h, hcyl o A' h,
      RandomGames.clocksLaw_cylinder_walk hN hp.isTransition, ← mul_assoc,
      ENNReal.inv_mul_cancel (hcyl o A' h t x ▸ hx) (measure_ne_top _ _), one_mul]
    congr 1
    by_cases h4 : ∃ s ≤ t, x s ∈ (A' : Set (Vertex N))
    · have h5 : ∃ s ≤ t, x s ∈ A' := h4
      simp only [h4, h5, if_true, decide_true, RandomGames.row, RandomGames.srw, adj_iff]
    · have h5 : ¬∃ s ≤ t, x s ∈ A' := h4
      simp only [h4, h5, if_false, decide_false, RandomGames.row, Bool.false_eq_true]

end Existence

/-! ### The existence of the percolations -/

/-- The law of the state of an edge that is open with probability `β`. -/
noncomputable def stateLaw (β : ℝ) : Measure Bool :=
  ENNReal.ofReal β • Measure.dirac true + ENNReal.ofReal (1 - β) • Measure.dirac false

theorem isProbabilityMeasure_stateLaw {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : IsProbabilityMeasure (stateLaw β) := ⟨by
  simp only [stateLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]⟩

theorem stateLaw_true (β : ℝ) : stateLaw β {true} = ENNReal.ofReal β := by
  simp [stateLaw]

/-- The states of the edges for all numbers of players, and the percolation with `N` players. -/
def samplePercolation (N : ℕ) (y : (Σ N : ℕ, Sym2 (Vertex N)) → Bool) : Set (Sym2 (Vertex N)) :=
  {e | e ∈ cubeEdges N ∧ y ⟨N, e⟩ = true}

theorem measurable_samplePercolation (N : ℕ) : Measurable (samplePercolation N) := by
  refine measurable_set_iff.2 fun e ↦ ?_
  refine measurableSet_setOfPred.1 ?_
  have h1 : {y : (Σ N : ℕ, Sym2 (Vertex N)) → Bool | e ∈ samplePercolation N y} =
      {y | e ∈ cubeEdges N} ∩ (fun y : (Σ N : ℕ, Sym2 (Vertex N)) → Bool ↦ y ⟨N, e⟩) ⁻¹' {true} := rfl
  exact h1 ▸ (MeasurableSet.const _).inter (measurable_pi_apply _ (measurableSet_singleton true))

theorem isBondPercolation_sample {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (N : ℕ) :
    IsBondPercolation (Measure.infinitePi fun _ : Σ N : ℕ, Sym2 (Vertex N) ↦ stateLaw β) β (samplePercolation N) := by
  have := isProbabilityMeasure_stateLaw h0 h1
  have h2 : ∀ e ∈ cubeEdges N, {y : (Σ N : ℕ, Sym2 (Vertex N)) → Bool | e ∈ samplePercolation N y} =
      (fun y : (Σ N : ℕ, Sym2 (Vertex N)) → Bool ↦ y ⟨N, e⟩) ⁻¹' {true} := fun e he ↦ by
    ext y
    exact and_iff_right he
  have h3 : ∀ e ∈ cubeEdges N, MeasurableSet {y : (Σ N : ℕ, Sym2 (Vertex N)) → Bool | e ∈ samplePercolation N y} :=
    fun e he ↦ by
      rw [h2 e he]
      exact measurable_pi_apply _ (measurableSet_singleton true)
  have h4 : ∀ e ∈ cubeEdges N, (Measure.infinitePi fun _ : Σ N : ℕ, Sym2 (Vertex N) ↦ stateLaw β)
      {y | e ∈ samplePercolation N y} = ENNReal.ofReal β := fun e he ↦ by
    rw [h2 e he, (measurePreserving_eval_infinitePi (fun _ : Σ N : ℕ, Sym2 (Vertex N) ↦ stateLaw β)
      ⟨N, e⟩).measure_preimage (measurableSet_singleton true).nullMeasurableSet, stateLaw_true]
  refine ⟨fun y e he ↦ he.1, h3, h4, (iIndepSet_iff_meas_biInter fun e : cubeEdges N ↦ h3 e.1 e.2).2 fun s ↦ ?_⟩
  simp only [h4 _ (Subtype.prop _), Finset.prod_const]
  have hinj : Function.Injective fun e : cubeEdges N ↦ (⟨N, e.1⟩ : Σ N : ℕ, Sym2 (Vertex N)) := fun e e' h ↦
    Subtype.ext (by simpa using h)
  have h5 : (⋂ e ∈ s, {y : (Σ N : ℕ, Sym2 (Vertex N)) → Bool | e.1 ∈ samplePercolation N y}) =
      Set.pi (s.image fun e : cubeEdges N ↦ (⟨N, e.1⟩ : Σ N : ℕ, Sym2 (Vertex N))) fun _ ↦ {true} := by
    ext y
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Set.forall_mem_image, Finset.mem_coe,
      Set.mem_singleton_iff]
    exact forall₂_congr fun e _ ↦ and_iff_right e.2
  rw [h5, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true, Finset.prod_const, stateLaw_true,
    Finset.card_image_of_injective s hinj]

end StatementCheck
