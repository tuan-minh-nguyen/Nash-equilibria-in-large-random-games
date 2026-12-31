module

public import StatementCheck.Existence

/-! # The examples of the manuscript, and the existence of the processes

* `simpleWalk_isAdmissible`: Example 1.1, the simple random walk on the hypercube, stopped at the PNEs.
* `biasedWalk_isAdmissible`: Example 1.2. For `λ_N = 1` this is the best response dynamic.
* `exists_alpha_eq`: each number in `[0, 1]` is the probability `α` for some law of the payoffs.
* `exists_process`: for each law `ν` and for all transition probabilities that satisfy the conditions in Assumption 1.2
  there are random games and processes that satisfy the hypotheses of Theorem 1.3.
* `exists_percolation`: the percolations in Lemma 2.2 exist.
* `exists_construction`: the random variables of Section 3 exist. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace StatementCheck

section Transition

variable {N : ℕ}

/-- **Example 1.1.** The simple random walk on the hypercube, stopped at the PNEs, satisfies the conditions of
Assumption 1.2 with `κ₁ = κ₂ = 1`. -/
theorem simpleWalk_isAdmissible (hN : 1 ≤ N) : IsAdmissibleFamily 1 1 (simpleWalk (N := N)) :=
  ⟨fun _ ↦ isAdmissible_simpleWalk hN _, fun g g' x h y _ ↦ by simp only [simpleWalk, pneSet_congr h]⟩

/-- **Example 1.2.** Let `λ_N ∈ (0, 1]` with `λ_N ≥ κ₁ N^(-κ₂)`, where `κ₁ > 0`. The random walk that moves along the outward directed edges
with weight `λ_N` and along the inward directed edges with weight `1 - λ_N` satisfies the conditions of Assumption 1.2 with
the constants `κ₁` and `κ₂ + 1`. -/
theorem biasedWalk_isAdmissible (hN : 1 ≤ N) {κ₁ κ₂ lam : ℝ} (hκ₁ : 0 < κ₁) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hlam : κ₁ * (N : ℝ) ^ (-κ₂) ≤ lam) : IsAdmissibleFamily κ₁ (κ₂ + 1) (biasedWalk (N := N) lam) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- the total weight
  have hsum : ∀ (g : Fin N → Vertex N → ℝ) x, lam * {z | (x, z) ∈ orientedEdges g}.ncard +
      (1 - lam) * {z | (z, x) ∈ orientedEdges g}.ncard = ∑ y, (lam * (if (x, y) ∈ orientedEdges g then 1 else 0) +
        (1 - lam) * (if (y, x) ∈ orientedEdges g then 1 else 0)) := fun g x ↦ by
    rw [outDegree_eq, inDegree_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ (g : Fin N → Vertex N → ℝ) x y, 0 ≤ lam * (if (x, y) ∈ orientedEdges g then (1 : ℝ) else 0) +
      (1 - lam) * (if (y, x) ∈ orientedEdges g then 1 else 0) := fun g x y ↦
    add_nonneg (mul_nonneg h0.le (by split_ifs <;> norm_num))
      (mul_nonneg (by linarith) (by split_ifs <;> norm_num))
  have hpos : ∀ (g : Fin N → Vertex N → ℝ), ∀ x ∉ pneSet (orientedEdges g),
      0 < ∑ y, (lam * (if (x, y) ∈ orientedEdges g then (1 : ℝ) else 0) +
        (1 - lam) * (if (y, x) ∈ orientedEdges g then 1 else 0)) := fun g x hx ↦ by
    simp only [pneSet, Set.mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨y, hy⟩ := hx
    refine Finset.sum_pos' (fun z _ ↦ hterm g x z) ⟨y, Finset.mem_univ y, ?_⟩
    rw [if_pos hy, if_neg (not_mem_of_mem_orientedEdges hy)]
    linarith
  have hle : ∀ (g : Fin N → Vertex N → ℝ) x, ∑ y, (lam * (if (x, y) ∈ orientedEdges g then (1 : ℝ) else 0) +
      (1 - lam) * (if (y, x) ∈ orientedEdges g then 1 else 0)) ≤ N := fun g x ↦ by
    calc _ ≤ ∑ y, (if Adj x y then (1 : ℝ) else 0) := Finset.sum_le_sum fun y _ ↦ by
          by_cases hy : Adj x y
          · rw [if_pos hy]
            by_cases h2 : (x, y) ∈ orientedEdges g
            · rw [if_pos h2, if_neg (not_mem_of_mem_orientedEdges h2)]
              linarith
            · rw [if_neg h2]
              split_ifs <;> linarith
          · rw [if_neg hy, if_neg fun h ↦ hy (adj_of_mem_orientedEdges h),
              if_neg fun h ↦ hy (adj_symm (adj_of_mem_orientedEdges h))]
            simp
      _ = N := by rw [Finset.sum_boole, card_adj]
  refine ⟨fun g ↦ ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y _ hxy ↦ ?_⟩,
    fun g g' x h y hy ↦ ?_⟩
  · rw [biasedWalk, hsum]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    all_goals exact div_nonneg (by linarith) (Finset.sum_nonneg fun z _ ↦ hterm g x z)
  · by_cases hx : x ∈ pneSet (orientedEdges g)
    · simp [biasedWalk, hx]
    · simp only [biasedWalk, hx, if_false]
      rw [← Finset.sum_div, hsum, div_self (hpos g x hx).ne']
  · simp [biasedWalk, hx]
  · by_contra hcon
    refine hy ?_
    rw [biasedWalk, if_neg hx, if_neg fun h ↦ hcon (adj_of_mem_orientedEdges h),
      if_neg fun h ↦ hcon (adj_symm (adj_of_mem_orientedEdges h))]
    simp
  · rw [biasedWalk, if_neg hx, hsum, if_pos hxy, if_neg (not_mem_of_mem_orientedEdges hxy), mul_one, mul_zero,
      add_zero, le_div_iff₀ (hpos g x hx)]
    calc κ₁ * (N : ℝ) ^ (-(κ₂ + 1)) * _ ≤ κ₁ * (N : ℝ) ^ (-(κ₂ + 1)) * N :=
          mul_le_mul_of_nonneg_left (hle g x) (by positivity)
      _ = κ₁ * (N : ℝ) ^ (-κ₂) := by
          rw [mul_assoc, neg_add, ← sub_eq_add_neg, Real.rpow_sub_one hN'.ne', div_mul_cancel₀ _ hN'.ne']
      _ ≤ lam := hlam
  · have h2 : ∀ z, ((x, z) ∈ orientedEdges g ↔ (x, z) ∈ orientedEdges g') ∧
        ((z, x) ∈ orientedEdges g ↔ (z, x) ∈ orientedEdges g') := fun z ↦ by
      by_cases hz : Adj x z
      · exact h z hz
      · exact ⟨iff_of_false (fun h ↦ hz (adj_of_mem_orientedEdges h)) fun h ↦ hz (adj_of_mem_orientedEdges h),
          iff_of_false (fun h ↦ hz (adj_symm (adj_of_mem_orientedEdges h)))
            fun h ↦ hz (adj_symm (adj_of_mem_orientedEdges h))⟩
    simp only [biasedWalk, pneSet_congr h, h2]

end Transition

/-! ### The existence of the processes -/

/-- Each number `a ∈ [0, 1]` is the probability `α = P(Z₁ = Z₂)` for some law of the payoffs: let `Z = 0` with probability
`√a`, and let `Z` be uniformly distributed on `[0, 1]` otherwise. -/
theorem exists_alpha_eq {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ alpha ν = a := by
  have hs0 := Real.sqrt_nonneg a
  have hs1 : √a ≤ 1 := Real.sqrt_le_one.2 h1
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  let ν : Measure ℝ := ENNReal.ofReal √a • Measure.dirac 0 + ENNReal.ofReal (1 - √a) • μ
  have hμ : μ Set.univ = 1 := by simp [μ]
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, hμ, mul_one]
    rw [← ENNReal.ofReal_add hs0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]⟩
  have hx : ∀ x : ℝ, ν {x} = ({0} : Set ℝ).indicator (fun _ ↦ ENNReal.ofReal √a) x := fun x ↦ by
    simp only [ν, μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_singleton, mul_zero, add_zero]
    by_cases h : x = 0
    · simp [h]
    · simp [h, Ne.symm h]
  refine ⟨ν, hν, ?_⟩
  have hdiag : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have h2 : (ν.prod ν) {z | z.1 = z.2} = ENNReal.ofReal a := by
    rw [Measure.prod_apply hdiag]
    have h3 : ∀ x : ℝ, Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := fun x ↦ by
      ext y
      exact eq_comm
    simp only [h3, hx]
    rw [lintegral_indicator (measurableSet_singleton 0), setLIntegral_const, hx]
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem]
    rw [← ENNReal.ofReal_mul hs0, Real.mul_self_sqrt h0]
  rw [alpha, measureReal_def, h2, ENNReal.toReal_ofReal h0]

/-- **The existence of the processes.** For each law `ν` of the payoffs, and for all transition probabilities that satisfy
the conditions in Assumption 1.2, there are random games `Γ_N` and processes `X^(N)`, `N ≥ 2`, on the same probability
space for which the hypotheses of Theorem 1.3 on the payoffs and on the quenched laws hold. -/
theorem exists_process (ν : Measure ℝ) [IsProbabilityMeasure ν] {κ₁ κ₂ : ℝ}
    (p : ∀ N, Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ)
    (hp : ∀ N, 2 ≤ N → IsAdmissibleFamily κ₁ κ₂ (p N)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (g : ∀ N, Fin N → Vertex N → Ω → ℝ)
      (X : ∀ N, ℕ → Ω → Vertex N), IsProbabilityMeasure P ∧ (∀ N, 2 ≤ N → IsRandomGame P ν (g N)) ∧
        (∀ N, 2 ≤ N → ∀ t, Measurable (X N t)) ∧
        ∀ N, 2 ≤ N → SatisfiesAssumption P κ₁ κ₂ (orientedCube (g N)) (X N) :=
  ⟨Sample, inferInstance, sampleLaw ν, fun N i u ω ↦ ω.1 ⟨N, i, u⟩, fun N t ω ↦ sampleWalk (p N) t ω, inferInstance,
    fun N _ ↦ isRandomGame_sample ν N, fun N hN t ↦ measurable_sampleWalk (by omega) (hp N hN) t,
    fun N hN ↦ satisfiesAssumption_sample (by omega) (hp N hN)⟩

/-- **The existence of the percolations.** For each law `ν` of the payoffs and for `β ∈ [0, 1]` there are random games and
bond percolations with parameter `β` that are independent of the payoffs, as in the hypotheses of Lemma 2.2. -/
theorem exists_percolation (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (g : ∀ N, Fin N → Vertex N → Ω → ℝ)
      (B : ∀ N, Ω → Set (Sym2 (Vertex N))), IsProbabilityMeasure P ∧ (∀ N, 2 ≤ N → IsRandomGame P ν (g N)) ∧
        (∀ N, 2 ≤ N → IsBondPercolation P β (B N)) ∧
        ∀ N, 2 ≤ N → IndepFun (fun ω (a : Fin N × Vertex N) ↦ g N a.1 a.2 ω) (B N) P := by
  have := isProbabilityMeasure_stateLaw h0 h1
  let P : Measure (Sample × ((Σ N : ℕ, Sym2 (Vertex N)) → Bool)) :=
    (sampleLaw ν).prod (Measure.infinitePi fun _ ↦ stateLaw β)
  have hP : IsProbabilityMeasure P := inferInstance
  have hfst : MeasurePreserving Prod.fst P (sampleLaw ν) := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd P (Measure.infinitePi fun _ ↦ stateLaw β) := measurePreserving_snd
  refine ⟨_, inferInstance, P, fun N i u ω ↦ ω.1.1 ⟨N, i, u⟩, fun N ω ↦ samplePercolation N ω.2, hP,
    fun N _ ↦ (isRandomGame_sample ν N).comp hfst, fun N _ ↦ ?_, fun N _ ↦ ?_⟩
  · have h2 := isBondPercolation_sample h0 h1 N
    refine ⟨fun ω ↦ h2.subset ω.2, fun e he ↦ measurable_snd (h2.measurableSet e he), fun e he ↦ ?_, ?_⟩
    · rw [← h2.measure_mem e he]
      exact hsnd.measure_preimage (h2.measurableSet e he).nullMeasurableSet
    · refine (iIndepSet_iff_meas_biInter fun e : cubeEdges N ↦ measurable_snd (h2.measurableSet e.1 e.2)).2 fun s ↦ ?_
      have h3 := (iIndepSet_iff_meas_biInter fun e : cubeEdges N ↦ h2.measurableSet e.1 e.2).1 h2.indep s
      have h4 : (⋂ e ∈ s, (Prod.snd : Sample × ((Σ N : ℕ, Sym2 (Vertex N)) → Bool) → _) ⁻¹'
          {y | e.1 ∈ samplePercolation N y}) = Prod.snd ⁻¹' ⋂ e ∈ s, {y | e.1 ∈ samplePercolation N y} := by
        simp only [Set.preimage_iInter]
      rw [h4, hsnd.measure_preimage (Finset.measurableSet_biInter s fun e _ ↦
        h2.measurableSet e.1 e.2).nullMeasurableSet, h3]
      exact Finset.prod_congr rfl fun e _ ↦
        (hsnd.measure_preimage (h2.measurableSet e.1 e.2).nullMeasurableSet).symm
  · exact indepFun_prod (X := fun (ω : Sample) (a : Fin N × Vertex N) ↦ ω.1 ⟨N, a.1, a.2⟩)
      (Y := samplePercolation N) (by fun_prop) (measurable_samplePercolation N)

/-- **The existence of the random variables in Section 3.** For each law `ν` of the payoffs, and for all transition
probabilities that satisfy the conditions in Assumption 1.2, there are random games, clocks `η^v` and processes `X̃` that
satisfy the hypotheses of Lemmas 3.3, 3.5 and 3.6. -/
theorem exists_construction (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ) {κ₁ κ₂ : ℝ}
    (p : ∀ N, Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ)
    (hp : ∀ N, 2 ≤ N → IsAdmissibleFamily κ₁ κ₂ (p N)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (g : ∀ N, Fin N → Vertex N → Ω → ℝ)
      (η : ∀ N, Vertex N → Ω → ℝ) (D : ∀ N, Ω → Set (Vertex N)) (X : ∀ N, ℕ → Ω → Vertex N) (S : ℕ → ℕ → Ω → ℕ∞),
      IsProbabilityMeasure P ∧ (∀ N, 2 ≤ N → IsRandomGame P ν (g N)) ∧
        ∀ N, 2 ≤ N → IsConstruction P β κ₁ κ₂ (g N) (η N) (p N) (D N) (X N) (S N) := by
  let D : ∀ N, Sample' → Set (Vertex N) := fun N ω ↦
    designatedSet β (orientedCube (fun i u (ω : Sample') ↦ ω.1.1 ⟨N, i, u⟩) ω) (ω.2 N)
  let X : ∀ N, ℕ → Sample' → Vertex N := fun N t ω ↦ sampleExtension β (p N) t ω
  choose S hS using fun (N : ℕ) (ω : Sample') ↦ exists_areDiscoveryTimes β (D N ω) fun t ↦ X N t ω
  have hsnd : MeasurePreserving (Prod.snd : Sample' → _) ((sampleLaw ν).prod vertexClockLaw) vertexClockLaw :=
    measurePreserving_snd
  have hfst : MeasurePreserving (Prod.fst : Sample' → _) ((sampleLaw ν).prod vertexClockLaw) (sampleLaw ν) :=
    measurePreserving_fst
  refine ⟨Sample', inferInstance, (sampleLaw ν).prod vertexClockLaw, fun N i u ω ↦ ω.1.1 ⟨N, i, u⟩,
    fun N v ω ↦ ω.2 N v, D, X, fun N k ω ↦ S N ω k, inferInstance, fun N _ ↦ (isRandomGame_sample ν N).comp hfst,
    fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have heval : MeasurePreserving (fun ω : Sample' ↦ ω.2 N) ((sampleLaw ν).prod vertexClockLaw)
      (Measure.pi fun _ : Vertex N ↦ expMeasure 1) :=
    (measurePreserving_eval_infinitePi (fun N ↦ Measure.pi fun _ : Vertex N ↦ expMeasure 1) N).comp hsnd
  refine ⟨fun v ↦ (measurable_pi_apply v).comp heval.measurable, ?_, fun v ↦ ?_, ?_, fun ω ↦ rfl, ?_,
    measurable_sampleExtension β hN1 (hp N hN), isExtension_sample β hN1 (hp N hN), fun ω ↦ hS N ω⟩
  · exact iIndepFun_comp heval (fun v ↦ measurable_pi_apply v)
      (iIndepFun_pi (X := fun _ : Vertex N ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
  · exact ((measurePreserving_eval (fun _ : Vertex N ↦ expMeasure 1) v).comp heval).map_eq
  · exact indepFun_prod (X := fun (ω : Sample) (a : Fin N × Vertex N) ↦ ω.1 ⟨N, a.1, a.2⟩)
      (Y := fun (y : ∀ N, Vertex N → ℝ) v ↦ y N v) (by fun_prop) (by fun_prop)
  · -- the transition probabilities
    have hout : ∀ H, ((sampleLaw ν).prod vertexClockLaw)
        {ω | orientedCube (fun i u (ω : Sample') ↦ ω.1.1 ⟨N, i, u⟩) ω = H} ≠ 0 →
        ∃ g : Fin N → Vertex N → ℝ, orientedEdges g = H := fun H hH ↦ by
      obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hH
      exact ⟨_, hω⟩
    refine ⟨fun H hH ↦ ?_, fun H H' hH hH' x h ↦ ?_⟩
    · obtain ⟨g, rfl⟩ := hout H hH
      exact (hp N hN).1 g
    · obtain ⟨g, rfl⟩ := hout H hH
      obtain ⟨g', rfl⟩ := hout H' hH'
      exact (hp N hN).2 g g' x h

end StatementCheck
