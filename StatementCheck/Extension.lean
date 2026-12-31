module

public import RandomGames.Game.Extension
public import StatementCheck.Clusters

/-! # The setting of Section 3

* `measurable_minClock`: the designated vertices are random variables.
* `IsConstruction.isExtendedChain`: the extension `X̃` is the extended process of the library.
* `IsConstruction.measureReal_eq_integral`: the probabilities of the events that depend on the oriented hypercube, the
  designated vertices and the path are integrals of annealed probabilities for given values of the clocks `η`.
* `arrives_iff`: the events that the cluster number `j + 1` is discovered.
* `NotAllGood`, `NotAllPNE`, `ArrivesPNE`, `ArrivesHits`: the events of Lemmas 3.3, 3.5 and 3.6 for given values of the
  oriented hypercube, of the set `𝒟` and of the path.
* `measureReal_not_isPNE_le`: the estimate of the corrected version of Lemma 3.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace StatementCheck

variable {N : ℕ} {β : ℝ}

/-! ### The designated vertices are random variables -/

theorem measurableSet_isDesignated (U : Finset (Vertex N)) (v : Vertex N) :
    MeasurableSet {η : Vertex N → ℝ | IsDesignated η U v} := by
  have h : {η : Vertex N → ℝ | IsDesignated η U v} = {_η | v ∈ U} ∩ ((⋂ w ∈ U, {η | η v ≤ η w}) ∩
      ⋂ w ∈ U, ({η | η w = η v}ᶜ ∪ {_η | w ≠ v → Precedes v w})) := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    constructor
    · exact fun h ↦ ⟨h.mem, h.le, fun w hw ↦ (em (η w = η v)).elim (fun h1 ↦ .inr (h.precedes w hw h1)) .inl⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun w hw hη ↦ (h3 w hw).resolve_left fun h ↦ h hη⟩
  rw [h]
  refine (MeasurableSet.const _).inter ((Finset.measurableSet_biInter _ fun w _ ↦ ?_).inter
    (Finset.measurableSet_biInter _ fun w _ ↦ (MeasurableSet.compl ?_).union (MeasurableSet.const _)))
  · exact measurableSet_le (measurable_pi_apply v) (measurable_pi_apply w)
  · exact measurableSet_eq_fun (measurable_pi_apply w) (measurable_pi_apply v)

theorem measurable_minClock :
    Measurable fun (η : Vertex N → ℝ) (U : Finset (Vertex N)) ↦ RandomGames.minClock η U := by
  refine measurable_pi_lambda _ fun U ↦ measurable_to_countable' fun v ↦ ?_
  by_cases hU : U.Nonempty
  · have h : (fun η : Vertex N → ℝ ↦ RandomGames.minClock η U) ⁻¹' {v} = {η | IsDesignated η U v} := by
      ext η
      exact (isDesignated_iff hU).symm
    rw [h]
    exact measurableSet_isDesignated U v
  · have h : (fun η : Vertex N → ℝ ↦ RandomGames.minClock η U) = fun _ ↦ RandomGames.Profile.zero := by
      funext η
      rw [RandomGames.minClock, dif_neg hU]
    rw [h]
    exact measurable_const (measurableSet_singleton v)

/-- The set of the designated vertices for the oriented hypercube `o`, as a function of the clocks. -/
noncomputable def designatedFor (β : ℝ) (η : Vertex N → ℝ) (o : RandomGames.Orientation N) : Finset (Vertex N) :=
  RandomGames.designated (mBeta β) (RandomGames.minClock η) o

theorem measurableSet_designatedFor (o : RandomGames.Orientation N) (D : Finset (Vertex N)) :
    MeasurableSet {η : Vertex N → ℝ | designatedFor β η o = D} :=
  measurable_minClock (Set.toFinite {des | RandomGames.designated (mBeta β) des o = D}).measurableSet

/-! ### The extension of the process -/

section Construction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ}
  [IsProbabilityMeasure ν] {κ₁ κ₂ : ℝ} {g : Fin N → Vertex N → Ω → ℝ} {η : Vertex N → Ω → ℝ}
  {p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ} {D : Ω → Set (Vertex N)} {X : ℕ → Ω → Vertex N}
  {S : ℕ → Ω → ℕ∞}

/-- The oriented hypercube of the random game. -/
noncomputable def cubeOf (g : Fin N → Vertex N → Ω → ℝ) (ω : Ω) : RandomGames.Orientation N :=
  RandomGames.ofPayoff fun i u ↦ g i u ω

omit [IsProbabilityMeasure P] in
theorem IsConstruction.designated_coe (h : IsConstruction P β κ₁ κ₂ g η p D X S) (ω : Ω) :
    D ω = designatedFor β (fun v ↦ η v ω) (cubeOf g ω) := by
  rw [h.designated_eq, orientedCube_eq, designatedSet_edgeSet]
  rfl

omit [IsProbabilityMeasure P] in
theorem IsConstruction.setOf_eq (h : IsConstruction P β κ₁ κ₂ g η p D X S) (o : RandomGames.Orientation N)
    (A : Finset (Vertex N)) :
    {ω | orientedCube g ω = edgeSet o ∧ D ω = A} =
      {ω | cubeOf g ω = o ∧ designatedFor β (fun v ↦ η v ω) (cubeOf g ω) = A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, orientedCube_eq, h.designated_coe, Finset.coe_inj]
  exact and_congr_left fun _ ↦ edgeSet_injective.eq_iff

theorem measurableSet_path_le {X : ℕ → Ω → Vertex N} (hX : ∀ t, Measurable (X t)) (t : ℕ) (x : ℕ → Vertex N) :
    MeasurableSet {ω | ∀ s ≤ t, X s ω = x s} := by
  have h : {ω | ∀ s ≤ t, X s ω = x s} = ⋂ s, ⋂ (_ : s ≤ t), X s ⁻¹' {x s} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [h]
  exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦ hX s (measurableSet_singleton _)

omit [IsProbabilityMeasure P] in
/-- The extension `X̃` is the extended process of the library. -/
theorem IsConstruction.isExtendedChain (h : IsConstruction P β κ₁ κ₂ g η p D X S) :
    RandomGames.IsExtendedChain P (cubeOf g) (fun ω ↦ designatedFor β (fun v ↦ η v ω) (cubeOf g ω)) X
      fun o ↦ p (edgeSet o) := by
  constructor
  · intro o A hoA
    rw [← h.setOf_eq] at hoA ⊢
    exact h.extension.start _ _ hoA
  · intro o A hoA t x
    rw [← h.setOf_eq] at hoA ⊢
    have h1 := h.extension.step _ _ hoA t x
    have h2 : {ω | ∀ s ≤ t + 1, X s ω = x s} = {ω | ∀ s ≤ t, X s ω = x s} ∩ {ω | X (t + 1) ω = x (t + 1)} := by
      ext ω
      constructor
      · exact fun h ↦ ⟨fun s hs ↦ h s (by omega), h (t + 1) le_rfl⟩
      · rintro ⟨h5, h6⟩ s hs
        rcases Nat.le_succ_iff.1 hs with hs | rfl
        · exact h5 s hs
        · exact h6
    by_cases h3 : ProbabilityTheory.cond P {ω | orientedCube g ω = edgeSet o ∧ D ω = A}
        {ω | ∀ s ≤ t, X s ω = x s} = 0
    · rw [h2, measure_mono_null Set.inter_subset_left h3, h3, zero_mul]
    · rw [h2, ← cond_mul_eq_inter (measurableSet_path_le h.measurable t x), h1 h3, mul_comm]
      congr 2
      by_cases h4 : ∃ s ≤ t, x s ∈ (A : Set (Vertex N))
      · have h5 : ∃ s ≤ t, x s ∈ A := h4
        simp only [h4, h5, if_true, decide_true, RandomGames.row, RandomGames.srw, adj_iff]
      · have h5 : ¬∃ s ≤ t, x s ∈ A := h4
        simp only [h4, h5, if_false, decide_false, RandomGames.row, Bool.false_eq_true]

/-- The probabilities of the events that depend on the oriented hypercube, the designated vertices and the path. -/
theorem IsConstruction.measureReal_eq_integral (h : IsConstruction P β κ₁ κ₂ g η p D X S) (hg : IsRandomGame P ν g)
    (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) (hN : 1 ≤ N) (h0 : 0 ≤ beta ν) (h1 : beta ν ≤ 1 / 2)
    {𝓔 : RandomGames.Orientation N → Finset (Vertex N) → (ℕ → Vertex N) → Prop}
    (h𝓔 : ∀ o A, MeasurableSet {x | 𝓔 o A x}) :
    P.real {ω | 𝓔 (cubeOf g ω) (designatedFor β (fun v ↦ η v ω) (cubeOf g ω)) fun t ↦ X t ω} =
      ∫ ω, (RandomGames.signLaw (beta ν) h0 h1).annealed
        (fun (o : RandomGames.Orientation N) (χ : RandomGames.Clocks N) ↦
          𝓔 o (designatedFor β (fun v ↦ η v ω) o)
            (RandomGames.walk (fun o ↦ p (edgeSet o)) o (designatedFor β (fun v ↦ η v ω) o) χ)) ∂P := by
  have hη : Measurable fun ω v ↦ η v ω := measurable_pi_lambda _ h.clock_measurable
  refine h.isExtendedChain.measureReal_eq_integral (a := fun ω o ↦ designatedFor β (fun v ↦ η v ω) o) hN
    (h.transition.isTransition hg hα) h.measurable (RandomGames.measurableSet_ofPayoff_eq hg.measurable)
    (RandomGames.measureReal_ofPayoff hg.measurable hg.indep hg.law h0 h1)
    (fun o A ↦ hη (measurableSet_designatedFor o A)) (fun ω ↦ rfl) (fun o A ↦ ?_) h𝓔
  -- the clocks are independent of the oriented hypercube
  have h2 : MeasurableSet {f : Fin N × Vertex N → ℝ | RandomGames.ofPayoff (fun i u ↦ f (i, u)) = o} :=
    RandomGames.measurableSet_ofPayoff_eq (g := fun i u (f : Fin N × Vertex N → ℝ) ↦ f (i, u))
      (fun i u ↦ measurable_pi_apply (i, u)) _
  have h3 := h.clock_indep_payoff.measure_inter_preimage_eq_mul _ _ h2 (measurableSet_designatedFor (β := β) o A)
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal h3

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
/-- The events that depend on the oriented hypercube, the designated vertices and the path are measurable. -/
theorem IsConstruction.measurableSet_event (h : IsConstruction P β κ₁ κ₂ g η p D X S) (hg : IsRandomGame P ν g)
    {𝓔 : RandomGames.Orientation N → Finset (Vertex N) → (ℕ → Vertex N) → Prop}
    (h𝓔 : ∀ o A, MeasurableSet {x | 𝓔 o A x}) :
    MeasurableSet {ω | 𝓔 (cubeOf g ω) (designatedFor β (fun v ↦ η v ω) (cubeOf g ω)) fun t ↦ X t ω} := by
  have hη : Measurable fun ω v ↦ η v ω := measurable_pi_lambda _ h.clock_measurable
  have h1 : {ω | 𝓔 (cubeOf g ω) (designatedFor β (fun v ↦ η v ω) (cubeOf g ω)) fun t ↦ X t ω} =
      ⋃ o, ⋃ A, ({ω | cubeOf g ω = o} ∩ {ω | designatedFor β (fun v ↦ η v ω) o = A}) ∩
        {ω | 𝓔 o A fun t ↦ X t ω} := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · exact fun hω ↦ ⟨_, _, ⟨rfl, rfl⟩, hω⟩
    · rintro ⟨o, A, ⟨rfl, rfl⟩, hω⟩
      exact hω
  rw [h1]
  exact MeasurableSet.iUnion fun o ↦ MeasurableSet.iUnion fun A ↦
    ((RandomGames.measurableSet_ofPayoff_eq hg.measurable o).inter (hη (measurableSet_designatedFor o A))).inter
      ((measurable_pi_lambda (fun ω t ↦ X t ω) h.measurable) (h𝓔 o A))

/-- An inequality between the annealed probabilities of two events for all values of the clocks. -/
theorem IsConstruction.mul_measureReal_le (h : IsConstruction P β κ₁ κ₂ g η p D X S) (hg : IsRandomGame P ν g)
    (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) (hN : 1 ≤ N) (h0 : 0 ≤ beta ν) (h1 : beta ν ≤ 1 / 2)
    {𝓔 𝓔' : RandomGames.Orientation N → Finset (Vertex N) → (ℕ → Vertex N) → Prop}
    (h𝓔 : ∀ o A, MeasurableSet {x | 𝓔 o A x}) (h𝓔' : ∀ o A, MeasurableSet {x | 𝓔' o A x}) {b : ℝ}
    (hb : ∀ y : Vertex N → ℝ, b * (RandomGames.signLaw (beta ν) h0 h1).annealed
      (fun (o : RandomGames.Orientation N) (χ : RandomGames.Clocks N) ↦ 𝓔 o (designatedFor β y o)
        (RandomGames.walk (fun o ↦ p (edgeSet o)) o (designatedFor β y o) χ)) ≤
      (RandomGames.signLaw (beta ν) h0 h1).annealed
        (fun (o : RandomGames.Orientation N) (χ : RandomGames.Clocks N) ↦ 𝓔' o (designatedFor β y o)
          (RandomGames.walk (fun o ↦ p (edgeSet o)) o (designatedFor β y o) χ))) :
    b * P.real {ω | 𝓔 (cubeOf g ω) (designatedFor β (fun v ↦ η v ω) (cubeOf g ω)) fun t ↦ X t ω} ≤
      P.real {ω | 𝓔' (cubeOf g ω) (designatedFor β (fun v ↦ η v ω) (cubeOf g ω)) fun t ↦ X t ω} := by
  have hη : Measurable fun ω v ↦ η v ω := measurable_pi_lambda _ h.clock_measurable
  have hint : ∀ {𝓔 : RandomGames.Orientation N → Finset (Vertex N) → (ℕ → Vertex N) → Prop},
      Integrable (fun ω ↦ (RandomGames.signLaw (beta ν) h0 h1).annealed
        (fun (o : RandomGames.Orientation N) (χ : RandomGames.Clocks N) ↦
          𝓔 o (designatedFor β (fun v ↦ η v ω) o)
            (RandomGames.walk (fun o ↦ p (edgeSet o)) o (designatedFor β (fun v ↦ η v ω) o) χ))) P := by
    intro 𝓔
    have h2 : ∀ ω, (RandomGames.signLaw (beta ν) h0 h1).annealed
        (fun (o : RandomGames.Orientation N) (χ : RandomGames.Clocks N) ↦ 𝓔 o (designatedFor β (fun v ↦ η v ω) o)
          (RandomGames.walk (fun o ↦ p (edgeSet o)) o (designatedFor β (fun v ↦ η v ω) o) χ)) =
        ∑ o ∈ (Finset.univ : Finset (RandomGames.Orientation N)), (RandomGames.signLaw (beta ν) h0 h1).wt o *
          (RandomGames.clocksLaw N).real {χ | 𝓔 o (designatedFor β (fun v ↦ η v ω) o)
            (RandomGames.walk (fun o ↦ p (edgeSet o)) o (designatedFor β (fun v ↦ η v ω) o) χ)} := fun ω ↦
      RandomGames.ProbVec.annealed_eq_sum _ _ _ fun o ↦ Finset.mem_univ o
    simp only [h2]
    exact integrable_finsetSum _ fun o _ ↦ (RandomGames.integrable_comp_finite
      (fun A ↦ hη (measurableSet_designatedFor o A)) fun A ↦ (RandomGames.clocksLaw N).real
        {χ | 𝓔 o A (RandomGames.walk (fun o ↦ p (edgeSet o)) o A χ)}).const_mul _
  rw [h.measureReal_eq_integral hg hα hN h0 h1 h𝓔, h.measureReal_eq_integral hg hα hN h0 h1 h𝓔', ← integral_const_mul]
  exact integral_mono (hint.const_mul b) hint fun ω ↦ hb _

/-- If the annealed probabilities of an event are bounded for all values of the clocks, then its probability is bounded. -/
theorem IsConstruction.measureReal_le (h : IsConstruction P β κ₁ κ₂ g η p D X S) (hg : IsRandomGame P ν g)
    (hα : alpha ν ∈ Set.Ioo (0 : ℝ) 1) (hN : 1 ≤ N) (h0 : 0 ≤ beta ν) (h1 : beta ν ≤ 1 / 2)
    {𝓔 : RandomGames.Orientation N → Finset (Vertex N) → (ℕ → Vertex N) → Prop}
    (h𝓔 : ∀ o A, MeasurableSet {x | 𝓔 o A x}) {b : ℝ}
    (hb : ∀ y : Vertex N → ℝ, (RandomGames.signLaw (beta ν) h0 h1).annealed
      (fun (o : RandomGames.Orientation N) (χ : RandomGames.Clocks N) ↦ 𝓔 o (designatedFor β y o)
        (RandomGames.walk (fun o ↦ p (edgeSet o)) o (designatedFor β y o) χ)) ≤ b) :
    P.real {ω | 𝓔 (cubeOf g ω) (designatedFor β (fun v ↦ η v ω) (cubeOf g ω)) fun t ↦ X t ω} ≤ b := by
  rw [h.measureReal_eq_integral hg hα hN h0 h1 h𝓔]
  have h2 : 0 ≤ b := (RandomGames.ProbVec.annealed_nonneg _ _).trans (hb fun _ ↦ 0)
  calc _ ≤ ∫ _ω, b ∂P := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun ω ↦ RandomGames.ProbVec.annealed_nonneg _ _) (integrable_const b)
          (Filter.Eventually.of_forall fun ω ↦ hb _)
    _ = b := by simp

end Construction

/-! ### The discovery of the clusters -/

section Times

variable {D : Finset (Vertex N)} {x : ℕ → Vertex N} {S : ℕ → ℕ∞} {Q R : ℕ → Prop}

/-- The cluster number `j + 1` is discovered, the condition `Q` holds at the first `j` discovery times, and `R` holds at the
discovery time `S_{j+1}`. -/
theorem AreDiscoveryTimes.arrives_iff (hS : AreDiscoveryTimes β (D : Set (Vertex N)) x S) (j : ℕ) :
    (∃ t, RandomGames.Arrives (mBeta β) D x Q j t ∧ R t) ↔
      (∀ i, 1 ≤ i → i ≤ j → S i < ⊤ ∧ Q (S i).toNat) ∧ S (j + 1) < ⊤ ∧ R (S (j + 1)).toNat := by
  constructor
  · rintro ⟨t, ⟨s, W, h1, h2⟩, h3⟩
    have h4 : RandomGames.Disc (mBeta β) D x (fun _ ↦ True) (j + 1) t (W ∪ RandomGames.clusterOf (mBeta β) D (x t)) :=
      .succ (h1.imp fun _ _ _ ↦ trivial) h2 trivial
    have h5 := (hS.disc h4).1
    refine ⟨(hS.disc h1).2.1, h5 ▸ ENat.natCast_lt_top t, ?_⟩
    rwa [h5, ENat.toNat_natCast]
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨s, W, h4⟩ := (hS.discovers_iff (Q := Q) j).2 h1
    obtain ⟨t, W', h5⟩ := (hS.discovers_iff (Q := fun _ ↦ True) (j + 1)).2 fun i hi hij ↦ by
      rcases Nat.le_succ_iff.1 hij with hij | rfl
      · exact ⟨(h1 i hi hij).1, trivial⟩
      · exact ⟨h2, trivial⟩
    have h6 := (hS.disc h5).1
    cases h5 with
    | succ h7 h8 _ =>
      obtain ⟨rfl, rfl⟩ := h4.unique h7
      refine ⟨t, ⟨s, W, h4, h8⟩, ?_⟩
      rwa [h6, ENat.toNat_natCast] at h3

end Times

/-! ### The estimate of the corrected version of Lemma 3.4 -/

section Comparison

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : Fin N → Vertex N → Ω → ℝ} {η : Vertex N → Ω → ℝ} {ζ : Ω → Z}

theorem measurableSet_inter_designatedFor (o : RandomGames.Orientation N) (𝔡 : Finset (Vertex N)) :
    MeasurableSet {y : Vertex N → ℝ |
      neighbourhood β (𝔡 : Set (Vertex N)) ∩ designatedSet β (edgeSet o) y = 𝔡} := by
  have h : {y : Vertex N → ℝ | neighbourhood β (𝔡 : Set (Vertex N)) ∩ designatedSet β (edgeSet o) y = 𝔡} =
      (fun y (U : Finset (Vertex N)) ↦ RandomGames.minClock y U) ⁻¹' {des | neighbourhood β (𝔡 : Set (Vertex N)) ∩
        (RandomGames.designated (mBeta β) des o : Set (Vertex N)) = 𝔡} := by
    ext y
    rw [Set.mem_ofPred_eq, designatedSet_edgeSet]
    rfl
  rw [h]
  exact measurable_minClock (Set.toFinite _).measurableSet

/-- The estimate of the corrected version of Lemma 3.4, with the constant of the library. -/
theorem measureReal_not_isPNE_le (hg : IsRandomGame P ν g) (h0 : 0 < beta ν) (h1 : beta ν < 1 / 2) (hN : 1 ≤ N)
    (hη : ∀ v, Measurable (η v)) (hζ : Measurable ζ)
    (hind : IndepFun (fun ω (a : Fin N × Vertex N) ↦ g a.1 a.2 ω) (fun ω ↦ (fun v ↦ η v ω, ζ ω)) P)
    (𝔡 : Finset (Vertex N)) (A : Set (Vertex N × Vertex N) → (Vertex N → ℝ) → Z → Prop)
    (h𝔡 : 𝔡.card ≤ mBeta (beta ν)) (hA : ∀ H, MeasurableSet {z : (Vertex N → ℝ) × Z | A H z.1 z.2})
    (hinv : ∀ (g₁ g₂ : Fin N → Vertex N → ℝ) (y : Vertex N → ℝ) (z : Z) (T : Finset (Vertex N)) (v : Vertex N),
      A (orientedEdges g₁) y z → IsTrap (orientedEdges g₁) T → T.card ≤ mBeta (beta ν) → IsDesignated y T v →
      v ∈ 𝔡 → (∀ u w, u ∉ T → w ∉ T → ((u, w) ∈ orientedEdges g₂ ↔ (u, w) ∈ orientedEdges g₁)) →
      designatedSet (beta ν) (orientedEdges g₂) y = designatedSet (beta ν) (orientedEdges g₁) y →
      A (orientedEdges g₂) y z) :
    MeasurableSet {ω | A (orientedCube g ω) (fun v ↦ η v ω) (ζ ω) ∧
      neighbourhood (beta ν) 𝔡 ∩ designatedSet (beta ν) (orientedCube g ω) (fun v ↦ η v ω) = 𝔡} ∧
    P.real ({ω | A (orientedCube g ω) (fun v ↦ η v ω) (ζ ω) ∧
        neighbourhood (beta ν) 𝔡 ∩ designatedSet (beta ν) (orientedCube g ω) (fun v ↦ η v ω) = 𝔡} ∩
      {ω | ¬(𝔡 : Set (Vertex N)) ⊆ pneSet (orientedCube g ω) ∧ IsUncrowded (beta ν) (orientedCube g ω)}) ≤
      RandomGames.comparisonConst (beta ν) (mBeta (beta ν)) N *
        P.real {ω | A (orientedCube g ω) (fun v ↦ η v ω) (ζ ω) ∧
          neighbourhood (beta ν) 𝔡 ∩ designatedSet (beta ν) (orientedCube g ω) (fun v ↦ η v ω) = 𝔡} := by
  -- the events for given values `w` of the clocks
  let F : RandomGames.Orientation N → (Vertex N → ℝ) × Z → Prop := fun o w ↦ A (edgeSet o) w.1 w.2 ∧
    neighbourhood (beta ν) (𝔡 : Set (Vertex N)) ∩ designatedSet (beta ν) (edgeSet o) w.1 = 𝔡
  let F' : RandomGames.Orientation N → (Vertex N → ℝ) × Z → Prop := fun o w ↦
    F o w ∧ (∃ d ∈ 𝔡, ¬RandomGames.IsPNE o d) ∧ RandomGames.Uncrowded (mBeta (beta ν)) o
  have hF : ∀ o, MeasurableSet {w | F o w} := fun o ↦
    (hA (edgeSet o)).inter (measurable_fst (measurableSet_inter_designatedFor o 𝔡))
  have hF' : ∀ o, MeasurableSet {w | F' o w} := fun o ↦ (hF o).inter (MeasurableSet.const _)
  have hw : Measurable fun ω ↦ ((fun v ↦ η v ω, ζ ω) : (Vertex N → ℝ) × Z) :=
    (measurable_pi_lambda _ hη).prodMk hζ
  have hG := RandomGames.measurableSet_ofPayoff_eq hg.measurable
  have h2 : ∀ (o : RandomGames.Orientation N) (B : Set ((Vertex N → ℝ) × Z)), MeasurableSet B →
      P.real ({ω | cubeOf g ω = o} ∩ (fun ω ↦ ((fun v ↦ η v ω, ζ ω) : (Vertex N → ℝ) × Z)) ⁻¹' B) =
        P.real {ω | cubeOf g ω = o} * P.real ((fun ω ↦ ((fun v ↦ η v ω, ζ ω) : (Vertex N → ℝ) × Z)) ⁻¹' B) := by
    intro o B hB
    have h3 : MeasurableSet {f : Fin N × Vertex N → ℝ | RandomGames.ofPayoff (fun i u ↦ f (i, u)) = o} :=
      RandomGames.measurableSet_ofPayoff_eq (g := fun i u (f : Fin N × Vertex N → ℝ) ↦ f (i, u))
        (fun i u ↦ measurable_pi_apply (i, u)) _
    have h4 := hind.measure_inter_preimage_eq_mul _ _ h3 hB
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal h4
  have hlaw := RandomGames.measureReal_ofPayoff hg.measurable hg.indep hg.law h0.le h1.le
  obtain ⟨h5, h6⟩ := RandomGames.ProbVec.measureReal_eq_integral_pr (P := P) _ hG hlaw hw h2 hF
  obtain ⟨h7, h8⟩ := RandomGames.ProbVec.measureReal_eq_integral_pr (P := P) _ hG hlaw hw h2 hF'
  -- the two events
  have h9 : {ω | A (orientedCube g ω) (fun v ↦ η v ω) (ζ ω) ∧
      neighbourhood (beta ν) 𝔡 ∩ designatedSet (beta ν) (orientedCube g ω) (fun v ↦ η v ω) = 𝔡} =
      {ω | F (cubeOf g ω) (fun v ↦ η v ω, ζ ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, orientedCube_eq]
    rfl
  have h10 : {ω | A (orientedCube g ω) (fun v ↦ η v ω) (ζ ω) ∧
        neighbourhood (beta ν) 𝔡 ∩ designatedSet (beta ν) (orientedCube g ω) (fun v ↦ η v ω) = 𝔡} ∩
      {ω | ¬(𝔡 : Set (Vertex N)) ⊆ pneSet (orientedCube g ω) ∧ IsUncrowded (beta ν) (orientedCube g ω)} =
      {ω | F' (cubeOf g ω) (fun v ↦ η v ω, ζ ω)} := by
    rw [h9]
    ext ω
    refine and_congr_right fun _ ↦ ?_
    rw [Set.mem_ofPred_eq, orientedCube_eq]
    refine and_congr ?_ isUncrowded_edgeSet
    rw [Set.not_subset]
    exact exists_congr fun d ↦ and_congr_right fun _ ↦ not_congr mem_pneSet_edgeSet
  refine ⟨?_, ?_⟩
  · rw [h9]
    have h11 : {ω | F (cubeOf g ω) (fun v ↦ η v ω, ζ ω)} = ⋃ o, ({ω | cubeOf g ω = o} ∩
        (fun ω ↦ ((fun v ↦ η v ω, ζ ω) : (Vertex N → ℝ) × Z)) ⁻¹' {w | F o w}) := by
      ext ω
      simp only [Set.mem_iUnion]
      constructor
      · exact fun h ↦ ⟨_, rfl, h⟩
      · rintro ⟨o, rfl, h⟩
        exact h
    rw [h11]
    exact MeasurableSet.iUnion fun o ↦ (hG o).inter (hw (hF o))
  · rw [h10, h9]
    refine h7.trans_le (le_trans ?_ (congrArg _ h5.symm).le)
    rw [← integral_const_mul]
    refine integral_mono h8 (h6.const_mul _) fun ω ↦ ?_
    refine RandomGames.pr_not_isPNE_le h0 h1 hN (des := RandomGames.minClock fun v ↦ η v ω)
      (fun U hU ↦ RandomGames.minClock_mem _ hU) h𝔡 (fun o ho d hd ↦ ?_) fun T hTm hT𝔡 o o' ho hT hoo' hD ↦ ?_
    · -- the elements of `𝔡` are designated vertices
      have h12 := (Set.ext_iff.1 ho.2 d).2 (Finset.mem_coe.2 hd)
      rw [designatedSet_edgeSet] at h12
      exact Finset.mem_coe.1 h12.2
    · -- a change of the orientations of the edges that are incident to `T`
      have h13 : designatedSet (beta ν) (edgeSet o') (fun v ↦ η v ω) =
          designatedSet (beta ν) (edgeSet o) fun v ↦ η v ω := by
        rw [designatedSet_edgeSet, designatedSet_edgeSet]
        exact congrArg _ hD
      refine ⟨?_, by rw [h13]; exact ho.2⟩
      obtain ⟨g₁, hg₁⟩ := exists_ofPayoff_eq o
      obtain ⟨g₂, hg₂⟩ := exists_ofPayoff_eq o'
      have h14 : orientedEdges g₁ = edgeSet o := by rw [orientedEdges_eq, hg₁]
      have h15 : orientedEdges g₂ = edgeSet o' := by rw [orientedEdges_eq, hg₂]
      have h16 := hinv g₁ g₂ (fun v ↦ η v ω) (ζ ω) T (RandomGames.minClock (fun v ↦ η v ω) T)
      rw [h14, h15] at h16
      refine h16 ho.1 (isTrap_edgeSet.2 hT) hTm (isDesignated_minClock _ hT.nonempty) hT𝔡 (fun u w hu hw ↦ ?_) h13
      refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
      simp only at hi
      rw [RandomGames.Out, RandomGames.Out, hoo' u i hu (hi ▸ hw)]

end Comparison

/-! ### The events for given values of the oriented hypercube, of the set `𝒟` and of the path -/

section Events

variable (m q j : ℕ) (o : RandomGames.Orientation N) (A : Finset (Vertex N)) (x : ℕ → Vertex N)

/-- One of the first `q` clusters is not discovered, or it is not good. -/
def NotAllGood (_ : RandomGames.Orientation N) (A : Finset (Vertex N)) (x : ℕ → Vertex N) : Prop :=
  ¬∀ k ≤ q, RandomGames.Discovers m A x (fun r ↦ RandomGames.IsGood m A (x r)) k

/-- One of the first `q` clusters is not discovered, or it is not good, or it contains a designated vertex that is not a
PNE. -/
def NotAllPNE : Prop := ¬∀ k ≤ q, RandomGames.Discovers m A x (RandomGames.GoodPNE m A o x) k

/-- The cluster number `j + 1` is discovered, the first `j + 1` clusters are good and contain only PNEs, the events `𝒜_i`,
`i ≤ j`, do not occur, and `𝟎 ∉ Π_N`. -/
def ArrivesPNE : Prop :=
  (∃ t, RandomGames.Arrives m A x (RandomGames.GoodMiss m A o x) j t ∧ RandomGames.GoodPNE m A o x t) ∧
    RandomGames.Profile.zero ∉ RandomGames.nearSet m A

/-- The event `ArrivesPNE` and the event `𝒜_{j+1}` occur. -/
def ArrivesHits : Prop :=
  (∃ t, RandomGames.Arrives m A x (RandomGames.GoodMiss m A o x) j t ∧
    RandomGames.GoodPNE m A o x t ∧ RandomGames.Hits m A x t) ∧
    RandomGames.Profile.zero ∉ RandomGames.nearSet m A

theorem measurableSet_notAllGood : MeasurableSet {x | NotAllGood m q o A x} := by
  have h : {x | NotAllGood m q o A x} = (⋂ k, ⋂ (_ : k ≤ q),
      {x | RandomGames.Discovers m A x (fun r ↦ RandomGames.IsGood m A (x r)) k})ᶜ := by
    ext x
    simp only [NotAllGood, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter]
  rw [h]
  exact (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    RandomGames.measurableSet_discovers (fun x r ↦ RandomGames.IsGood m A (x r)) k 0
      fun x x' t hx r hr hQ ↦ hx r (by omega) ▸ hQ).compl

theorem measurableSet_notAllPNE : MeasurableSet {x | NotAllPNE m q o A x} := by
  have h : {x | NotAllPNE m q o A x} = (⋂ k, ⋂ (_ : k ≤ q),
      {x | RandomGames.Discovers m A x (RandomGames.GoodPNE m A o x) k})ᶜ := by
    ext x
    simp only [NotAllPNE, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter]
  rw [h]
  exact (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    RandomGames.measurableSet_discovers (fun x ↦ RandomGames.GoodPNE m A o x) k 0
      fun x x' t hx r hr hQ ↦ hQ.congr (hx r (by omega))).compl

variable {m j o A} in
theorem goodMiss_congr {x x' : ℕ → Vertex N} {r : ℕ} (h1 : x r = x' r) (h2 : x (r + (m - 1)) = x' (r + (m - 1)))
    (h : RandomGames.GoodMiss m A o x r) : RandomGames.GoodMiss m A o x' r :=
  ⟨h.1.congr h1, fun hhit ↦ h.2 (by rwa [RandomGames.Hits, h1, h2])⟩

theorem measurableSet_arrivesPNE : MeasurableSet {x | ArrivesPNE m j o A x} := by
  have h : {x | ArrivesPNE m j o A x} = (⋃ t, {x | RandomGames.Arrives m A x (RandomGames.GoodMiss m A o x) j t ∧
      RandomGames.GoodPNE m A o x t}) ∩ {_x | RandomGames.Profile.zero ∉ RandomGames.nearSet m A} := by
    ext x
    simp only [ArrivesPNE, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
  rw [h]
  refine (MeasurableSet.iUnion fun t ↦ RandomGames.measurableSet_path (t + (m - 1)) fun x x' hx h ↦ ?_).inter
    (MeasurableSet.const _)
  exact ⟨h.1.congr (fun r hr ↦ hx r (by omega)) fun r hr ↦ goodMiss_congr (hx r (by omega)) (hx _ (by omega)),
    h.2.congr (hx t (by omega))⟩

theorem measurableSet_arrivesHits : MeasurableSet {x | ArrivesHits m j o A x} := by
  have h : {x | ArrivesHits m j o A x} = (⋃ t, {x | RandomGames.Arrives m A x (RandomGames.GoodMiss m A o x) j t ∧
      RandomGames.GoodPNE m A o x t ∧ RandomGames.Hits m A x t}) ∩
        {_x | RandomGames.Profile.zero ∉ RandomGames.nearSet m A} := by
    ext x
    simp only [ArrivesHits, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
  rw [h]
  refine (MeasurableSet.iUnion fun t ↦ RandomGames.measurableSet_path (t + (m - 1)) fun x x' hx h ↦ ?_).inter
    (MeasurableSet.const _)
  refine ⟨h.1.congr (fun r hr ↦ hx r (by omega)) fun r hr ↦ goodMiss_congr (hx r (by omega)) (hx _ (by omega)),
    h.2.1.congr (hx t (by omega)), ?_⟩
  rw [RandomGames.Hits, ← hx t (by omega), ← hx _ le_rfl]
  exact h.2.2

end Events

/-! ### The events of Section 3 -/

section EventIff

variable {Ω : Type*} {G : Ω → Set (Vertex N × Vertex N)} {D : Ω → Set (Vertex N)} {X : ℕ → Ω → Vertex N}
  {S : ℕ → Ω → ℕ∞} {ω : Ω} {o : RandomGames.Orientation N} {A : Finset (Vertex N)}

theorem mem_eventJ_iff (hD : D ω = A) {k : ℕ} : ω ∈ eventJ β D X S k ↔
    S k ω < ⊤ ∧ RandomGames.IsGood (mBeta β) A (X (S k ω).toNat ω) := by
  rw [eventJ, Set.mem_ofPred_eq, hD, isGoodCluster_coe]

theorem mem_eventB_iff (hG : G ω = edgeSet o) (hD : D ω = A) {k : ℕ} : ω ∈ eventB β G D X S k ↔
    ∀ d ∈ A ∩ RandomGames.clusterOf (mBeta β) A (X (S k ω).toNat ω), RandomGames.IsPNE o d := by
  rw [eventB, Set.mem_ofPred_eq, hD, hG, cluster_coe, ← Finset.coe_inter]
  exact forall₂_congr fun d _ ↦ mem_pneSet_edgeSet

theorem mem_eventA_iff (hD : D ω = A) {k : ℕ} : ω ∈ eventA β D X S k ↔
    RandomGames.Hits (mBeta β) A (fun t ↦ X t ω) (S k ω).toNat := by
  rw [eventA, Set.mem_ofPred_eq, hD, cluster_coe, RandomGames.Hits, Finset.mem_inter, Set.mem_inter_iff,
    Finset.mem_coe, Finset.mem_coe, and_comm]

theorem mem_eventBJ_iff (hG : G ω = edgeSet o) (hD : D ω = A) {k : ℕ} :
    ω ∈ eventB β G D X S k ∩ eventJ β D X S k ↔
      S k ω < ⊤ ∧ RandomGames.GoodPNE (mBeta β) A o (fun t ↦ X t ω) (S k ω).toNat := by
  rw [Set.mem_inter_iff, mem_eventJ_iff hD, mem_eventB_iff hG hD]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2, h.1⟩, fun h ↦ ⟨h.2.2, h.1, h.2.1⟩⟩

theorem mem_eventG_iff (hG : G ω = edgeSet o) (hD : D ω = A) {k : ℕ} : ω ∈ eventG β G D X S k ↔
    ∀ i, 1 ≤ i → i ≤ k → S i ω < ⊤ ∧ RandomGames.GoodMiss (mBeta β) A o (fun t ↦ X t ω) (S i ω).toNat := by
  rw [eventG, Set.mem_iInter₂]
  constructor
  · intro h i hi hik
    have h1 := h i (Finset.mem_Icc.2 ⟨hi, hik⟩)
    rw [Set.inter_assoc, Set.mem_inter_iff, mem_eventBJ_iff hG hD, Set.mem_compl_iff, mem_eventA_iff hD] at h1
    exact ⟨h1.2.1, h1.2.2, h1.1⟩
  · intro h i hi
    rw [Finset.mem_Icc] at hi
    have h1 := h i hi.1 hi.2
    rw [Set.inter_assoc, Set.mem_inter_iff, mem_eventBJ_iff hG hD, Set.mem_compl_iff, mem_eventA_iff hD]
    exact ⟨h1.2.2, h1.1, h1.2.1⟩

theorem zero_mem_neighbourhood_iff (hD : D ω = A) :
    zero N ∈ neighbourhood β (D ω) ↔ RandomGames.Profile.zero ∈ RandomGames.nearSet (mBeta β) A := by
  rw [hD, neighbourhood_coe]
  exact Iff.rfl

variable (hG : G ω = edgeSet o) (hD : D ω = A)
  (hS : AreDiscoveryTimes β (D ω) (fun t ↦ X t ω) fun k ↦ S k ω)

include hG hD hS

theorem mem_iInter_eventBJ_iff (q : ℕ) :
    ω ∈ ⋂ k ∈ Finset.Icc 1 q, eventB β G D X S k ∩ eventJ β D X S k ↔
      ¬NotAllPNE (mBeta β) q o A fun t ↦ X t ω := by
  rw [hD] at hS
  rw [NotAllPNE, not_not, Set.mem_iInter₂]
  constructor
  · intro h k hk
    exact (hS.discovers_iff k).2 fun i hi hik ↦
      (mem_eventBJ_iff hG hD).1 (h i (Finset.mem_Icc.2 ⟨hi, hik.trans hk⟩))
  · intro h k hk
    rw [Finset.mem_Icc] at hk
    exact (mem_eventBJ_iff hG hD).2 ((hS.discovers_iff k).1 (h k hk.2) k hk.1 le_rfl)

theorem mem_eventBJG_iff (j : ℕ) :
    ω ∈ eventB β G D X S (j + 1) ∩ eventJ β D X S (j + 1) ∩ eventG β G D X S j ∩
      {ω | zero N ∉ neighbourhood β (D ω)} ↔ ArrivesPNE (mBeta β) j o A fun t ↦ X t ω := by
  have hS' := hS
  rw [hD] at hS'
  rw [ArrivesPNE, hS'.arrives_iff, Set.mem_inter_iff, Set.mem_inter_iff, mem_eventBJ_iff hG hD, mem_eventG_iff hG hD,
    Set.mem_ofPred_eq, zero_mem_neighbourhood_iff hD]
  tauto

theorem mem_eventABJG_iff (j : ℕ) :
    ω ∈ eventB β G D X S (j + 1) ∩ eventJ β D X S (j + 1) ∩ eventG β G D X S j ∩
      {ω | zero N ∉ neighbourhood β (D ω)} ∩ eventA β D X S (j + 1) ↔
        ArrivesHits (mBeta β) j o A fun t ↦ X t ω := by
  have hS' := hS
  rw [hD] at hS'
  rw [ArrivesHits, hS'.arrives_iff, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_inter_iff, mem_eventBJ_iff hG hD,
    mem_eventG_iff hG hD, Set.mem_ofPred_eq, zero_mem_neighbourhood_iff hD, mem_eventA_iff hD]
  tauto

end EventIff

end StatementCheck
