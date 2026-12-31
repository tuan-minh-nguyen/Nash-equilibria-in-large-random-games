module

public import RandomGames.Game.Law
public import StatementCheck.Hypercube

/-! # Absorbing sets and percolation

* `mem_absorbingSets_iff`, `toZero_edgeSet`, `fromZero_edgeSet`, `ball_eq`: the absorbing sets, the sets of the vertices
  that are accessible from `𝟎` or from which `𝟎` is accessible, and the balls agree with those of the library.
* `updated_edgeSet`: the percolations `ℬ_k`.
* `isLargestComponent_iff`: the largest connected components.
* `measureReal_joint`: the joint law of the oriented hypercube and of an independent percolation.
* `isBondPercolation_of_states`: a percolation is determined by the law of the states of the edges.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace StatementCheck

variable {N : ℕ} {o : RandomGames.Orientation N}

/-! ### Absorbing sets -/

theorem mem_absorbingSets_iff {U : Finset (Vertex N)} : U ∈ absorbingSets (edgeSet o) ↔ RandomGames.IsAbs o U := by
  refine or_congr (exists_congr fun v ↦ and_congr_left fun _ ↦ mem_pneSet_edgeSet) isTrap_edgeSet

theorem toZero_edgeSet : toZero (edgeSet o) = RandomGames.toZero o := by
  ext v
  rw [Finset.mem_coe, RandomGames.mem_toZero, ← accessible_edgeSet]
  exact ⟨fun h ↦ h.elim id fun h ↦ accessible_edgeSet.2 (h ▸ RandomGames.Acc.refl o v), .inl⟩

theorem fromZero_edgeSet : fromZero (edgeSet o) = RandomGames.fromZero o := by
  ext v
  rw [Finset.mem_coe, RandomGames.mem_fromZero, ← accessible_edgeSet]
  exact ⟨fun h ↦ h.elim id fun h ↦ accessible_edgeSet.2 (h ▸ RandomGames.Acc.refl o v), .inl⟩

theorem ball_eq {r : ℝ} (hr : 0 ≤ r) (v : Vertex N) : ball r v = RandomGames.ball ⌊r⌋₊ v := by
  ext u
  rw [Finset.mem_coe, RandomGames.mem_ball, Nat.le_floor_iff hr]
  rfl

theorem mBeta_eq (β : ℝ) : mBeta β = RandomGames.mBeta β := rfl

/-! ### Percolation -/

/-- The edge of the hypercube as an unordered pair of vertices. -/
def pair (e : RandomGames.Edge N) : Sym2 (Vertex N) := s(e.fst, e.snd)

theorem pair_edge (u : Vertex N) (i : Fin N) : pair (RandomGames.edge u i) = s(u, RandomGames.Profile.flip u i) := by
  rcases RandomGames.fst_snd_edge u i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [pair, h1, h2]
  · rw [pair, h1, h2, Sym2.eq_swap]

theorem adj_fst_snd (e : RandomGames.Edge N) : Adj e.fst e.snd := adj_iff.2 ⟨e.1.2, rfl⟩

theorem mem_cubeEdges_iff {e : Sym2 (Vertex N)} : e ∈ cubeEdges N ↔ ∃ e' : RandomGames.Edge N, pair e' = e := by
  constructor
  · rintro ⟨u, v, h, rfl⟩
    obtain ⟨i, rfl⟩ := adj_iff.1 h
    exact ⟨RandomGames.edge u i, pair_edge u i⟩
  · rintro ⟨e', rfl⟩
    exact ⟨_, _, adj_fst_snd e', rfl⟩

theorem pair_injective : Function.Injective (pair (N := N)) := by
  intro e e' h
  have h1 := RandomGames.edge_fst e
  have h2 := RandomGames.edge_fst e'
  rw [← h1, ← h2]
  rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h5 : e.1.2 = e'.1.2 := by
      rw [RandomGames.Edge.snd, RandomGames.Edge.snd] at h4
      have h6 : e.1.1 = e'.1.1 := h3
      rw [h6] at h4
      exact RandomGames.Profile.flip_injective _ h4
    rw [h3, h5]
  · exfalso
    have h5 : e.fst e.1.2 = false := e.2
    have h6 : e'.fst e'.1.2 = false := e'.2
    have h7 : e'.snd e'.1.2 = true := by simp [RandomGames.Edge.snd, RandomGames.Profile.flip, e'.2]
    rw [← h3] at h7
    have h8 : e.snd e.1.2 = true := by simp [RandomGames.Edge.snd, RandomGames.Profile.flip, e.2]
    rw [h4] at h8
    by_cases h9 : e.1.2 = e'.1.2
    · rw [h9, h6] at h8
      exact absurd h8 (by simp)
    · have h10 : e.snd e'.1.2 = e.fst e'.1.2 :=
        RandomGames.Profile.flip_of_ne _ (Ne.symm h9)
      rw [h4, h6] at h10
      rw [h7] at h10
      exact absurd h10 (by simp)

/-- The states of the edges in the percolation with the set `b` of open edges. -/
noncomputable def states (b : Set (Sym2 (Vertex N))) : RandomGames.Edge N → Bool := fun e ↦ decide (pair e ∈ b)

theorem states_eq_true {b : Set (Sym2 (Vertex N))} {e : RandomGames.Edge N} : states b e = true ↔ pair e ∈ b :=
  decide_eq_true_iff

theorem measurable_states : Measurable (states (N := N)) := by
  refine measurable_pi_lambda (states (N := N)) fun e ↦ measurable_to_bool ?_
  have h : (fun b : Set (Sym2 (Vertex N)) ↦ states b e) ⁻¹' {true} = {b | pair e ∈ b} := by
    ext b
    exact states_eq_true
  rw [h]
  exact measurableSet_setOfPred.2 (measurable_set_mem (pair e))

theorem explored_edgeSet (k : ℕ) :
    explored (edgeSet o) k = RandomGames.explore (RandomGames.Arc o) k := by
  induction k with
  | zero =>
    ext v
    simp only [explored, RandomGames.explore, Finset.coe_singleton]
    rfl
  | succ k ih =>
    ext v
    rw [Finset.mem_coe, RandomGames.mem_explore_succ, explored, ih]
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, mem_edgeSet]
    tauto

theorem mem_updated_succ {H : Set (Vertex N × Vertex N)} {b : Set (Sym2 (Vertex N))} {k : ℕ} {u v : Vertex N}
    (h : Adj u v) : s(u, v) ∈ updated H b (k + 1) ↔
      if u ∈ explored H k ∧ v ∉ explored H k then (v, u) ∈ H
      else if v ∈ explored H k ∧ u ∉ explored H k then (u, v) ∈ H else s(u, v) ∈ updated H b k := by
  have h' : Adj v u := by rwa [Adj, hammingDist_comm]
  simp only [updated, Set.mem_union, Set.mem_ofPred_eq, Sym2.eq_iff]
  by_cases hu : u ∈ explored H k <;> by_cases hv : v ∈ explored H k
  · simp only [hu, hv, not_true, and_false, if_false]
    constructor
    · rintro (⟨h1, -⟩ | ⟨a, ha, c, hc, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
      · exact h1
      · exact absurd hv hc
      · exact absurd hu hc
    · refine fun h1 ↦ .inl ⟨h1, ?_⟩
      rintro ⟨a, ha, c, hc, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hc hv
      · exact hc hu
  · simp only [hu, hv, not_false_iff, and_true, if_true]
    constructor
    · rintro (⟨-, h1⟩ | ⟨a, ha, c, hc, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1⟩)
      · exact absurd ⟨u, hu, v, hv, h, .inl ⟨rfl, rfl⟩⟩ h1
      · exact h1
      · exact absurd ha hv
    · exact fun h1 ↦ .inr ⟨u, hu, v, hv, h, .inl ⟨rfl, rfl⟩, h1⟩
  · simp only [hu, hv, not_true, and_false, if_false, not_false_iff, and_true, if_true]
    constructor
    · rintro (⟨-, h1⟩ | ⟨a, ha, c, hc, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1⟩)
      · exact absurd ⟨v, hv, u, hu, h', .inr ⟨rfl, rfl⟩⟩ h1
      · exact absurd ha hu
      · exact h1
    · exact fun h1 ↦ .inr ⟨v, hv, u, hu, h', .inr ⟨rfl, rfl⟩, h1⟩
  · simp only [hu, hv, false_and, if_false]
    constructor
    · rintro (⟨h1, -⟩ | ⟨a, ha, c, hc, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
      · exact h1
      · exact absurd ha hu
      · exact absurd ha hv
    · refine fun h1 ↦ .inl ⟨h1, ?_⟩
      rintro ⟨a, ha, c, hc, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hu ha
      · exact hv ha

/-- The percolations `ℬ_k` agree with those of the library. -/
theorem updated_edgeSet (b : Set (Sym2 (Vertex N))) (k : ℕ) :
    states (updated (edgeSet o) b k) = RandomGames.coupled o (states b) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext e
    rw [Bool.eq_iff_iff, states_eq_true, pair, mem_updated_succ (adj_fst_snd e), RandomGames.coupled, ← ih,
      explored_edgeSet]
    simp only [Finset.mem_coe, mem_edgeSet]
    split_ifs
    · rw [decide_eq_true_iff]
    · rw [decide_eq_true_iff]
    · exact states_eq_true.symm

theorem updated_subset {H : Set (Vertex N × Vertex N)} {b : Set (Sym2 (Vertex N))} (hb : b ⊆ cubeEdges N) (k : ℕ) :
    updated H b k ⊆ cubeEdges N := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    rintro e (⟨h, -⟩ | ⟨u, -, w, -, h, rfl, -⟩)
    · exact ih h
    · exact ⟨u, w, h, rfl⟩

theorem states_coupledPercolation (b : Set (Sym2 (Vertex N))) :
    states (coupledPercolation (edgeSet o) b) = RandomGames.coupledPercolation o (states b) := updated_edgeSet b _

theorem openAdj_states {b : Set (Sym2 (Vertex N))} (hb : b ⊆ cubeEdges N) {u v : Vertex N} :
    (SimpleGraph.fromEdgeSet b).Adj u v ↔ RandomGames.OpenAdj (states b) u v := by
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨h, hne⟩
    obtain ⟨u', v', h1, h2⟩ := hb h
    have h3 : Adj u v := by
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · rwa [Adj, hammingDist_comm]
    obtain ⟨i, rfl⟩ := adj_iff.1 h3
    exact ⟨i, rfl, states_eq_true.2 (by rwa [pair_edge])⟩
  · rintro ⟨i, rfl, h⟩
    rw [states_eq_true, pair_edge] at h
    exact ⟨h, (RandomGames.Profile.flip_ne u i).symm⟩

theorem component_eq {b : Set (Sym2 (Vertex N))} (hb : b ⊆ cubeEdges N) (v : Vertex N) :
    component b v = RandomGames.cluster (states b) v := by
  ext w
  rw [Finset.mem_coe, RandomGames.mem_cluster, component, Set.mem_ofPred_eq, SimpleGraph.reachable_iff_reflTransGen]
  have h : (SimpleGraph.fromEdgeSet b).Adj = RandomGames.OpenAdj (states b) := by
    funext u v
    exact propext (openAdj_states hb)
  rw [h]
  rfl

theorem isLargestComponent_iff {b : Set (Sym2 (Vertex N))} (hb : b ⊆ cubeEdges N) {L : Finset (Vertex N)} :
    IsLargestComponent b L ↔ RandomGames.IsLargestCluster (states b) L := by
  refine and_congr (exists_congr fun v ↦ ?_) (forall_congr' fun v ↦ ?_)
  · rw [component_eq hb, Finset.coe_inj]
  · rw [component_eq hb, Set.ncard_coe_finset, Set.ncard_coe_finset]

/-! ### The joint law of the oriented hypercube and of the percolation -/

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ}
  [IsProbabilityMeasure ν] {g : Fin N → Vertex N → Ω → ℝ} {β : ℝ} {B : Ω → Set (Sym2 (Vertex N))}

omit [IsProbabilityMeasure P] in
theorem IsBondPercolation.measurableSet_states (hB : IsBondPercolation P β B) (e : RandomGames.Edge N) (c : Bool) :
    MeasurableSet {ω | states (B ω) e = c} := by
  have h1 := hB.measurableSet (pair e) (mem_cubeEdges_iff.2 ⟨e, rfl⟩)
  cases c
  · have h2 : {ω | states (B ω) e = false} = {ω | pair e ∈ B ω}ᶜ := by
      ext ω
      rw [Set.mem_ofPred_eq, ← Bool.not_eq_true, states_eq_true]
      rfl
    rw [h2]
    exact h1.compl
  · have h2 : {ω | states (B ω) e = true} = {ω | pair e ∈ B ω} := by
      ext ω
      exact states_eq_true
    rwa [h2]

/-- The law of a bond percolation. -/
theorem IsBondPercolation.measureReal_states (hB : IsBondPercolation P β B) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (c : RandomGames.Edge N → Bool) :
    P.real {ω | states (B ω) = c} = (RandomGames.bernoulli β h0 h1).wt c := by
  let E' : RandomGames.Edge N → cubeEdges N := fun e ↦ ⟨pair e, mem_cubeEdges_iff.2 ⟨e, rfl⟩⟩
  have hE' : Function.Injective E' := fun e e' h ↦ pair_injective (congrArg Subtype.val h)
  have h2 : iIndep (fun e : RandomGames.Edge N ↦ MeasurableSpace.generateFrom {{ω | pair e ∈ B ω}}) P :=
    iIndep.precomp hE' hB.indep
  have h3 : ∀ e, MeasurableSet[MeasurableSpace.generateFrom {{ω | pair e ∈ B ω}}] {ω | states (B ω) e = c e} := by
    intro e
    have h4 : MeasurableSet[MeasurableSpace.generateFrom {{ω | pair e ∈ B ω}}] {ω | pair e ∈ B ω} :=
      MeasurableSpace.measurableSet_generateFrom rfl
    cases c e
    · have h5 : {ω | states (B ω) e = false} = {ω | pair e ∈ B ω}ᶜ := by
        ext ω
        rw [Set.mem_ofPred_eq, ← Bool.not_eq_true, states_eq_true]
        rfl
      rw [h5]
      exact @MeasurableSet.compl _ _ (MeasurableSpace.generateFrom {{ω | pair e ∈ B ω}}) h4
    · have h5 : {ω | states (B ω) e = true} = {ω | pair e ∈ B ω} := by
        ext ω
        exact states_eq_true
      rwa [h5]
  have h4 : {ω | states (B ω) = c} = ⋂ e, {ω | states (B ω) e = c e} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
  have h5 : ∀ e, P.real {ω | states (B ω) e = c e} = (RandomGames.bernoulli β h0 h1).w (c e) := by
    intro e
    have h6 := hB.measure_mem (pair e) (mem_cubeEdges_iff.2 ⟨e, rfl⟩)
    have h7 : P.real {ω | pair e ∈ B ω} = β := by rw [measureReal_def, h6, ENNReal.toReal_ofReal h0]
    cases c e
    · have h8 : {ω | states (B ω) e = false} = {ω | pair e ∈ B ω}ᶜ := by
        ext ω
        rw [Set.mem_ofPred_eq, ← Bool.not_eq_true, states_eq_true]
        rfl
      rw [h8, probReal_compl_eq_one_sub (hB.measurableSet _ (mem_cubeEdges_iff.2 ⟨e, rfl⟩)), h7]
      simp [RandomGames.bernoulli]
    · have h8 : {ω | states (B ω) e = true} = {ω | pair e ∈ B ω} := by
        ext ω
        exact states_eq_true
      rw [h8, h7]
      simp [RandomGames.bernoulli]
  rw [h4, measureReal_def, h2.meas_iInter h3, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun e _ ↦ h5 e

/-- The joint law of the oriented hypercube of a random game and of a bond percolation that is independent of the
payoffs. -/
theorem measureReal_joint (hg : IsRandomGame P ν g) (hB : IsBondPercolation P β B)
    (hind : IndepFun (fun ω (a : Fin N × Vertex N) ↦ g a.1 a.2 ω) (fun ω e ↦ states (B ω) e) P)
    (h0 : 0 ≤ (1 - RandomGames.tieProb ν) / 2) (h1 : (1 - RandomGames.tieProb ν) / 2 ≤ 1 / 2) (h0' : 0 ≤ β)
    (h1' : β ≤ 1) (z : RandomGames.Edge N → SignType × Bool) :
    P.real {ω | (fun e ↦ (RandomGames.ofPayoff (fun i u ↦ g i u ω) e, states (B ω) e)) = z} =
      ((RandomGames.signLaw _ h0 h1).prod (RandomGames.bernoulli β h0' h1')).wt z := by
  have h2 : {ω | (fun e ↦ (RandomGames.ofPayoff (fun i u ↦ g i u ω) e, states (B ω) e)) = z} =
      {ω | RandomGames.ofPayoff (fun i u ↦ g i u ω) = fun e ↦ (z e).1} ∩ {ω | states (B ω) = fun e ↦ (z e).2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, funext_iff, Prod.ext_iff, forall_and]
  have h3 : MeasurableSet {f : Fin N × Vertex N → ℝ |
      RandomGames.ofPayoff (fun i u ↦ f (i, u)) = fun e ↦ (z e).1} :=
    RandomGames.measurableSet_ofPayoff_eq (g := fun i u (f : Fin N × Vertex N → ℝ) ↦ f (i, u))
      (fun i u ↦ measurable_pi_apply (i, u)) _
  have h4 := hind.measure_inter_preimage_eq_mul {f | RandomGames.ofPayoff (fun i u ↦ f (i, u)) = fun e ↦ (z e).1}
    {fun e ↦ (z e).2} h3 (measurableSet_singleton _)
  have h5 : P.real ({ω | RandomGames.ofPayoff (fun i u ↦ g i u ω) = fun e ↦ (z e).1} ∩
      {ω | states (B ω) = fun e ↦ (z e).2}) =
      P.real {ω | RandomGames.ofPayoff (fun i u ↦ g i u ω) = fun e ↦ (z e).1} *
        P.real {ω | states (B ω) = fun e ↦ (z e).2} := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal h4
  rw [h2, h5, RandomGames.measureReal_ofPayoff hg.measurable hg.indep hg.law h0 h1,
    hB.measureReal_states h0' h1', RandomGames.ProbVec.wt, RandomGames.ProbVec.wt, RandomGames.ProbVec.wt,
    ← Finset.prod_mul_distrib]
  rfl

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
theorem measurableSet_joint (hg : IsRandomGame P ν g) (hB : IsBondPercolation P β B)
    (z : RandomGames.Edge N → SignType × Bool) :
    MeasurableSet {ω | (fun e ↦ (RandomGames.ofPayoff (fun i u ↦ g i u ω) e, states (B ω) e)) = z} := by
  have h2 : {ω | (fun e ↦ (RandomGames.ofPayoff (fun i u ↦ g i u ω) e, states (B ω) e)) = z} =
      {ω | RandomGames.ofPayoff (fun i u ↦ g i u ω) = fun e ↦ (z e).1} ∩ ⋂ e, {ω | states (B ω) e = (z e).2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, funext_iff, Prod.ext_iff, forall_and]
  rw [h2]
  exact (RandomGames.measurableSet_ofPayoff_eq hg.measurable _).inter
    (MeasurableSet.iInter fun e ↦ hB.measurableSet_states e _)

/-- A random set of edges is a bond percolation if the states of the edges have the law of a bond percolation. -/
theorem isBondPercolation_of_states (hsub : ∀ ω, B ω ⊆ cubeEdges N) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hmeas : ∀ c, MeasurableSet {ω | states (B ω) = c})
    (hlaw : ∀ c, P.real {ω | states (B ω) = c} = (RandomGames.bernoulli β h0 h1).wt c) : IsBondPercolation P β B := by
  -- the probability that all edges of a finite set are open
  have h2 : ∀ F : Finset (RandomGames.Edge N), P {ω | ∀ e ∈ F, pair e ∈ B ω} = ENNReal.ofReal β ^ F.card := fun F ↦ by
    have h3 := RandomGames.ProbVec.measureReal_eq_pr (RandomGames.bernoulli β h0 h1) hmeas hlaw
      fun c ↦ ∀ e ∈ F, c e = true
    rw [RandomGames.ProbVec.pr_forall_mem _ F fun _ s ↦ s = true, Finset.prod_const, RandomGames.mass_open] at h3
    simp only [states_eq_true] at h3
    rw [← ofReal_measureReal, h3, ENNReal.ofReal_pow h0]
  have h4 : ∀ e : RandomGames.Edge N, MeasurableSet {ω | pair e ∈ B ω} := fun e ↦ by
    have h5 : {ω | pair e ∈ B ω} = ⋃ c, ⋃ (_ : c e = true), {ω | states (B ω) = c} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, exists_eq_right', states_eq_true]
    rw [h5]
    exact MeasurableSet.iUnion fun c ↦ MeasurableSet.iUnion fun _ ↦ hmeas c
  have h6 : ∀ e : RandomGames.Edge N, P {ω | pair e ∈ B ω} = ENNReal.ofReal β := fun e ↦ by
    simpa using h2 {e}
  refine ⟨hsub, fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
  · obtain ⟨e', rfl⟩ := mem_cubeEdges_iff.1 he
    exact h4 e'
  · obtain ⟨e', rfl⟩ := mem_cubeEdges_iff.1 he
    exact h6 e'
  · have h7 : ∀ e : cubeEdges N, ∃ e' : RandomGames.Edge N, pair e' = e.1 := fun e ↦ mem_cubeEdges_iff.1 e.2
    choose φ hφ using h7
    have h8 : Function.Injective φ := fun e e' h ↦ Subtype.ext (by rw [← hφ e, ← hφ e', h])
    have h9 : ∀ e : cubeEdges N, {ω | e.1 ∈ B ω} = {ω | pair (φ e) ∈ B ω} := fun e ↦ by rw [hφ]
    simp only [h9]
    refine (iIndepSet_iff_meas_biInter fun e ↦ h4 (φ e)).2 fun s ↦ ?_
    simp only [h6, Finset.prod_const]
    rw [← Finset.card_image_of_injective s h8, ← h2]
    congr 1
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.forall_mem_image]

end Law

end StatementCheck
