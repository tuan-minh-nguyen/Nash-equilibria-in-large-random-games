module

public import StatementCheck.Theorems

/-! # The examples of the manuscript, and the existence of the processes

* `simpleWalk`, `simpleWalk_isAdmissible`: Example 1.1, the simple random walk on the hypercube, stopped at the PNEs.
* `biasedWalk`, `biasedWalk_isAdmissible`: Example 1.2. For `λ_N = 1` this is the best response dynamic.
* `exists_process`: for each law `ν` and for all transition probabilities that satisfy the conditions in Assumption 1.2
  there are random games and processes that satisfy the hypotheses of Theorem 1.3. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace StatementCheck

section Transition

variable {N : ℕ}

/-- Example 1.1: the transition probabilities of the simple random walk on the hypercube, stopped at the PNEs. -/
noncomputable def simpleWalk (H : Set (Vertex N × Vertex N)) (x y : Vertex N) : ℝ :=
  if x ∈ pneSet H then (if y = x then 1 else 0) else if Adj x y then (N : ℝ)⁻¹ else 0

/-- Example 1.2: when the process is not at a PNE, its transition probability from `x` to `y` is proportional to `lam` if
the edge is oriented from `x` to `y`, and proportional to `1 - lam` if it is oriented from `y` to `x`. -/
noncomputable def biasedWalk (lam : ℝ) (H : Set (Vertex N × Vertex N)) (x y : Vertex N) : ℝ :=
  if x ∈ pneSet H then (if y = x then 1 else 0)
  else (lam * (if (x, y) ∈ H then 1 else 0) + (1 - lam) * (if (y, x) ∈ H then 1 else 0)) /
    (lam * {z | (x, z) ∈ H}.ncard + (1 - lam) * {z | (z, x) ∈ H}.ncard)

/-- The conditions of Assumption 1.2 on the transition probabilities `p H x y` for the oriented hypercubes `H` of all
games with `N` players. -/
def IsAdmissibleFamily (κ₁ κ₂ : ℝ) (p : Set (Vertex N × Vertex N) → Vertex N → Vertex N → ℝ) : Prop :=
  (∀ g : Fin N → Vertex N → ℝ, IsAdmissible κ₁ κ₂ (orientedEdges g) (p (orientedEdges g))) ∧
  ∀ g g' : Fin N → Vertex N → ℝ, ∀ x,
    (∀ y, Adj x y → ((x, y) ∈ orientedEdges g ↔ (x, y) ∈ orientedEdges g') ∧
      ((y, x) ∈ orientedEdges g ↔ (y, x) ∈ orientedEdges g')) →
    ∀ y, Adj x y → p (orientedEdges g) x y = p (orientedEdges g') x y

theorem adj_of_mem_orientedEdges {g : Fin N → Vertex N → ℝ} {x y : Vertex N} (h : (x, y) ∈ orientedEdges g) :
    Adj x y := by
  rw [orientedEdges_eq] at h
  exact adj_iff.2 (RandomGames.Arc.adj h)

theorem adj_symm {x y : Vertex N} (h : Adj x y) : Adj y x := by rwa [Adj, hammingDist_comm]

theorem card_adj (x : Vertex N) : (Finset.univ.filter fun y ↦ Adj x y).card = N := by
  have h1 : (Finset.univ.filter fun y ↦ Adj x y) = Finset.univ.image fun i ↦ RandomGames.Profile.flip x i := by
    ext y
    rw [Finset.mem_filter, Finset.mem_image, adj_iff]
    exact ⟨fun ⟨_, i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi.symm⟩, fun ⟨i, _, hi⟩ ↦ ⟨Finset.mem_univ y, i, hi.symm⟩⟩
  rw [h1, Finset.card_image_of_injective _ (RandomGames.Profile.flip_injective x), Finset.card_univ, Fintype.card_fin]

theorem pneSet_congr {g g' : Fin N → Vertex N → ℝ} {x : Vertex N}
    (h : ∀ y, Adj x y → ((x, y) ∈ orientedEdges g ↔ (x, y) ∈ orientedEdges g') ∧
      ((y, x) ∈ orientedEdges g ↔ (y, x) ∈ orientedEdges g')) :
    x ∈ pneSet (orientedEdges g) ↔ x ∈ pneSet (orientedEdges g') := by
  refine forall_congr' fun y ↦ ?_
  by_cases hy : Adj x y
  · exact not_congr (h y hy).1
  · exact iff_of_true (fun h ↦ hy (adj_of_mem_orientedEdges h)) fun h ↦ hy (adj_of_mem_orientedEdges h)

/-- **Example 1.1.** The simple random walk on the hypercube, stopped at the PNEs, satisfies the conditions of
Assumption 1.2 with `κ₁ = κ₂ = 1`. -/
theorem simpleWalk_isAdmissible (hN : 1 ≤ N) : IsAdmissibleFamily 1 1 (simpleWalk (N := N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun g ↦ ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hxy _ ↦ ?_⟩,
    fun g g' x h y hy ↦ ?_⟩
  · rw [simpleWalk]
    split_ifs <;> positivity
  · by_cases hx : x ∈ pneSet (orientedEdges g)
    · simp [simpleWalk, hx]
    · simp only [simpleWalk, hx, if_false]
      rw [← Finset.sum_filter, Finset.sum_const, card_adj, nsmul_eq_mul]
      field_simp
  · simp [simpleWalk, hx]
  · by_contra hcon
    exact hy (by simp [simpleWalk, hx, hcon])
  · simp only [simpleWalk, hx, if_false, hxy, if_true]
    rw [one_mul, Real.rpow_neg_one]
  · simp only [simpleWalk, pneSet_congr h]

theorem outDegree_eq (g : Fin N → Vertex N → ℝ) (x : Vertex N) :
    ({z | (x, z) ∈ orientedEdges g}.ncard : ℝ) = ∑ y, if (x, y) ∈ orientedEdges g then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, ← Set.ncard_coe_finset]
  simp

theorem inDegree_eq (g : Fin N → Vertex N → ℝ) (x : Vertex N) :
    ({z | (z, x) ∈ orientedEdges g}.ncard : ℝ) = ∑ y, if (y, x) ∈ orientedEdges g then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, ← Set.ncard_coe_finset]
  simp

/-- An edge has at most one orientation. -/
theorem not_mem_of_mem_orientedEdges {g : Fin N → Vertex N → ℝ} {x y : Vertex N} (h : (x, y) ∈ orientedEdges g) :
    (y, x) ∉ orientedEdges g := by
  rw [orientedEdges_eq] at h ⊢
  exact RandomGames.Arc.asymm h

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

section Existence

/-- Each partially oriented hypercube of the library is the one of a game. -/
theorem exists_ofPayoff_eq {N : ℕ} (o : RandomGames.Orientation N) :
    ∃ g : Fin N → Vertex N → ℝ, RandomGames.ofPayoff g = o := by
  refine ⟨fun i u ↦ if RandomGames.Out o (RandomGames.Profile.flip u i) i then 1 else 0, ?_⟩
  refine edgeSet_injective (Set.ext ?_)
  rintro ⟨u, v⟩
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [RandomGames.out_ofPayoff_iff, RandomGames.Profile.flip_flip]
  by_cases h : RandomGames.Out o u i
  · simp [h, h.not_flip]
  · by_cases h' : RandomGames.Out o (RandomGames.Profile.flip u i) i <;> simp [h, h']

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
  refine ⟨p, fun H hH ↦ ?_, fun H H' hH hH' x h ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hout H hH
    refine ⟨?_, hp.1 g⟩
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
  · obtain ⟨g, rfl⟩ := hout H hH
    obtain ⟨g', rfl⟩ := hout H' hH'
    exact hp.2 g g' x h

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

end Existence

end StatementCheck
