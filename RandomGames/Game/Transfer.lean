module

public import Mathlib.Probability.ConditionalProbability
public import RandomGames.Main.Canonical

/-! # From the canonical construction to general processes

Let `G` be a random partially oriented hypercube, and let `X` be a process such that, conditionally on `G = o`, the
process `X` is a Markov chain with the transition probabilities `p o` that starts from `0`. The conditional law of `X`
is the law of the process that is constructed from the clocks.

* `IsQuenchedChain`: the condition on the process.
* `cond_eq_clocksLaw`: the probabilities of the events that depend on finitely many steps are the same.
* `measureReal_not_hitsPNEFirst`: the probability of the event `{τ ≥ ξ}` is the annealed probability for the
  canonical construction.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace RandomGames

/-! ### Events that depend on finitely many steps -/

section Cylinder

variable {Ω Ω' V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype V]

/-- The path that is constant after the time `t`. -/
def stopPath {t : ℕ} (y : Fin (t + 1) → V) (s : ℕ) : V := y ⟨min s t, by omega⟩

omit [Fintype V] in
theorem stopPath_apply {t : ℕ} (x : ℕ → V) {s : ℕ} (hs : s ≤ t) :
    stopPath (fun i : Fin (t + 1) ↦ x i) s = x s := by
  simp only [stopPath, min_eq_left hs]

/-- The probability of an event that depends on finitely many steps is a sum over the paths. -/
theorem measure_eq_sum_cylinder {Q : Measure Ω} {X : ℕ → Ω → V} (hX : ∀ t v, MeasurableSet {ω | X t ω = v}) (t : ℕ)
    {𝒜 : (ℕ → V) → Prop} (h𝒜 : ∀ x x', (∀ s ≤ t, x s = x' s) → 𝒜 x → 𝒜 x') :
    Q {ω | 𝒜 fun s ↦ X s ω} = ∑ y ∈ univ.filter (fun y : Fin (t + 1) → V ↦ 𝒜 (stopPath y)),
      Q {ω | ∀ s ≤ t, X s ω = stopPath y s} := by
  rw [← measure_biUnion_finset]
  · congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, Set.mem_iUnion, exists_prop]
    constructor
    · intro hω
      exact ⟨fun i ↦ X i ω, h𝒜 _ _ (fun s hs ↦ (stopPath_apply (fun s ↦ X s ω) hs).symm) hω,
        fun s hs ↦ (stopPath_apply (fun s ↦ X s ω) hs).symm⟩
    · rintro ⟨y, hy, hω⟩
      exact h𝒜 _ _ (fun s hs ↦ (hω s hs).symm) hy
  · intro y _ y' _ hyy'
    refine Set.disjoint_left.2 fun ω h1 h2 ↦ hyy' (funext fun i ↦ ?_)
    have h3 := (h1 i (by omega)).symm.trans (h2 i (by omega))
    have h4 : (⟨min (i : ℕ) t, by omega⟩ : Fin (t + 1)) = i := Fin.ext (min_eq_left (by omega))
    simpa only [stopPath, h4] using h3
  · intro y _
    have h1 : {ω | ∀ s ≤ t, X s ω = stopPath y s} = ⋂ s, ⋂ (_ : s ≤ t), {ω | X s ω = stopPath y s} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h1]
    exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦ hX s _

/-- If the finite-dimensional laws of two processes are the same, then the probabilities of the events that depend on
finitely many steps are the same. -/
theorem measure_eq_of_cylinder {Q : Measure Ω} {Q' : Measure Ω'} {X : ℕ → Ω → V} {X' : ℕ → Ω' → V}
    (hX : ∀ t v, MeasurableSet {ω | X t ω = v}) (hX' : ∀ t v, MeasurableSet {ω | X' t ω = v})
    (h : ∀ t (x : ℕ → V), Q {ω | ∀ s ≤ t, X s ω = x s} = Q' {ω | ∀ s ≤ t, X' s ω = x s}) (t : ℕ)
    {𝒜 : (ℕ → V) → Prop} (h𝒜 : ∀ x x', (∀ s ≤ t, x s = x' s) → 𝒜 x → 𝒜 x') :
    Q {ω | 𝒜 fun s ↦ X s ω} = Q' {ω | 𝒜 fun s ↦ X' s ω} := by
  rw [measure_eq_sum_cylinder hX t h𝒜, measure_eq_sum_cylinder hX' t h𝒜]
  exact sum_congr rfl fun y _ ↦ h t _

end Cylinder

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- For each possible outcome `o` of the oriented hypercube `G`, the process `X` is, under the conditional probability
given `{G = o}`, a time-homogeneous Markov chain with the transition probabilities `p o` that starts from `0`. -/
structure IsQuenchedChain (P : Measure Ω) (G : Ω → Orientation N) (X : ℕ → Ω → Profile N)
    (p : Orientation N → Profile N → Profile N → ℝ) : Prop where
  start : ∀ o, P {ω | G ω = o} ≠ 0 →
    ProbabilityTheory.cond P {ω | G ω = o} {ω | X 0 ω = Profile.zero} = 1
  step : ∀ o, P {ω | G ω = o} ≠ 0 → ∀ (t : ℕ) (x : ℕ → Profile N),
    ProbabilityTheory.cond P {ω | G ω = o} {ω | ∀ s ≤ t + 1, X s ω = x s} =
      ProbabilityTheory.cond P {ω | G ω = o} {ω | ∀ s ≤ t, X s ω = x s} *
        ENNReal.ofReal (p o (x t) (x (t + 1)))

variable {p : Orientation N → Profile N → Profile N → ℝ} {c : ℝ}

theorem chain_empty (o : Orientation N) (χ : Clocks N) (t : ℕ) :
    chain (row p o) ∅ χ t = (origWalk p o χ t, false) := by
  have h1 : (chain (row p o) ∅ χ t).2 = false := by
    rw [← Bool.not_eq_true, chain_snd_iff]
    rintro ⟨s, _, hs⟩
    simp at hs
  exact Prod.ext rfl h1

theorem measurableSet_origWalk (hN : 1 ≤ N) (hp : IsTransition p c) (o : Orientation N) (t : ℕ) (v : Profile N) :
    MeasurableSet {χ : Clocks N | origWalk p o χ t = v} :=
  UpTo.measurableSet (D := ∅) (isStochastic_row hN hp o) (upTo_apply (t := t) le_rfl fun s ↦ s.1 = v)

/-- The finite-dimensional laws of the process that is constructed from the clocks. -/
theorem clocksLaw_cylinder_succ (hN : 1 ≤ N) (hp : IsTransition p c) (o : Orientation N) (t : ℕ)
    (x : ℕ → Profile N) :
    clocksLaw N {χ | ∀ s ≤ t + 1, origWalk p o χ s = x s} =
      clocksLaw N {χ | ∀ s ≤ t, origWalk p o χ s = x s} * ENNReal.ofReal (p o (x t) (x (t + 1))) := by
  have h1 := clocksLaw_step (D := ∅) (isStochastic_row hN hp o) (t := t)
    (𝒜 := fun z ↦ ∀ s ≤ t, (z s).1 = x s) (fun z z' hz h s hs ↦ hz s hs ▸ h s hs) (x t, false) (x (t + 1))
  have h2 : {χ : Clocks N | (∀ s ≤ t, (chain (row p o) ∅ χ s).1 = x s) ∧ chain (row p o) ∅ χ t = (x t, false)} =
      {χ | ∀ s ≤ t, origWalk p o χ s = x s} := by
    ext χ
    simp only [Set.mem_ofPred_eq, chain_empty]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h t le_rfl]⟩⟩
  have h3 : {χ : Clocks N | ((∀ s ≤ t, (chain (row p o) ∅ χ s).1 = x s) ∧
      chain (row p o) ∅ χ t = (x t, false)) ∧ (chain (row p o) ∅ χ (t + 1)).1 = x (t + 1)} =
      {χ | ∀ s ≤ t + 1, origWalk p o χ s = x s} := by
    ext χ
    simp only [Set.mem_ofPred_eq, chain_empty]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩ s hs
      rcases Nat.le_succ_iff.1 hs with hs | rfl
      · exact h s hs
      · exact h'
    · intro h
      exact ⟨⟨fun s hs ↦ h s (by omega), by rw [h t (by omega)]⟩, h (t + 1) le_rfl⟩
  rw [h2, h3] at h1
  rw [← ofReal_measureReal (μ := clocksLaw N) (s := {χ | ∀ s ≤ t + 1, origWalk p o χ s = x s}), h1,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  rfl

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Orientation N} {X : ℕ → Ω → Profile N}

/-- Conditionally on `G = o`, the finite-dimensional laws of `X` are those of the process that is constructed from the
clocks. -/
theorem IsQuenchedChain.cond_cylinder (h : IsQuenchedChain P G X p) (hN : 1 ≤ N) (hp : IsTransition p c)
    (hX : ∀ t v, MeasurableSet {ω | X t ω = v}) {o : Orientation N} (ho : P {ω | G ω = o} ≠ 0) (t : ℕ)
    (x : ℕ → Profile N) :
    ProbabilityTheory.cond P {ω | G ω = o} {ω | ∀ s ≤ t, X s ω = x s} =
      clocksLaw N {χ | ∀ s ≤ t, origWalk p o χ s = x s} := by
  induction t with
  | zero =>
    have := cond_isProbabilityMeasure (μ := P) ho
    simp only [Nat.le_zero, forall_eq]
    have h2 : ∀ χ : Clocks N, origWalk p o χ 0 = Profile.zero := fun _ ↦ rfl
    simp only [h2]
    by_cases hx : Profile.zero = x 0
    · rw [← hx, h.start o ho]
      simp
    · have h3 : ProbabilityTheory.cond P {ω | G ω = o} {ω | X 0 ω = Profile.zero}ᶜ = 0 :=
        (prob_compl_eq_zero_iff (hX 0 _)).2 (h.start o ho)
      have h4 : ProbabilityTheory.cond P {ω | G ω = o} {ω | X 0 ω = x 0} = 0 :=
        measure_mono_null (fun ω (hω : X 0 ω = x 0) (hω' : X 0 ω = Profile.zero) ↦ hx (hω'.symm.trans hω)) h3
      rw [h4]
      simp [hx]
  | succ t ih => rw [h.step o ho, clocksLaw_cylinder_succ hN hp, ih]

/-- The path hits a PNE until the time `n`, and it does not hit a trap before. -/
def HitsPNEBefore (o : Orientation N) (n : ℕ) (x : ℕ → Profile N) : Prop :=
  ∃ σ ≤ n, IsPNE o (x σ) ∧ ∀ r ≤ σ, ∀ T, IsTrap o T → x r ∉ T

theorem HitsPNEBefore.congr {o : Orientation N} {n : ℕ} {x x' : ℕ → Profile N} (hx : ∀ s ≤ n, x s = x' s)
    (h : HitsPNEBefore o n x) : HitsPNEBefore o n x' := by
  obtain ⟨σ, hσ, h1, h2⟩ := h
  exact ⟨σ, hσ, hx σ hσ ▸ h1, fun r hr ↦ hx r (hr.trans hσ) ▸ h2 r hr⟩

omit [MeasurableSpace Ω] in
theorem setOf_hitsPNEFirst (o : Orientation N) (X : ℕ → Ω → Profile N) :
    {ω | HitsPNEFirst o fun t ↦ X t ω} = ⋃ n, {ω | HitsPNEBefore o n fun t ↦ X t ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨σ, h1, h2⟩ ↦ ⟨σ, σ, le_rfl, h1, h2⟩, fun ⟨_, σ, _, h1, h2⟩ ↦ ⟨σ, h1, h2⟩⟩

theorem measure_hitsPNEFirst (Q : Measure Ω) (o : Orientation N) (X : ℕ → Ω → Profile N) :
    Q {ω | HitsPNEFirst o fun t ↦ X t ω} = ⨆ n, Q {ω | HitsPNEBefore o n fun t ↦ X t ω} := by
  rw [setOf_hitsPNEFirst, Monotone.measure_iUnion]
  exact fun n n' hn ω ⟨σ, hσ, h1⟩ ↦ ⟨σ, hσ.trans hn, h1⟩

/-- Conditionally on `G = o`, the probability of the event `{τ < ξ}` is the one for the process that is constructed from
the clocks. -/
theorem IsQuenchedChain.cond_hitsPNEFirst (h : IsQuenchedChain P G X p) (hN : 1 ≤ N) (hp : IsTransition p c)
    (hX : ∀ t v, MeasurableSet {ω | X t ω = v}) {o : Orientation N} (ho : P {ω | G ω = o} ≠ 0) :
    ProbabilityTheory.cond P {ω | G ω = o} {ω | HitsPNEFirst o fun t ↦ X t ω} =
      clocksLaw N {χ | HitsPNEFirst o fun t ↦ origWalk p o χ t} := by
  rw [measure_hitsPNEFirst, measure_hitsPNEFirst (clocksLaw N) o fun t χ ↦ origWalk p o χ t]
  exact iSup_congr fun n ↦ measure_eq_of_cylinder hX (measurableSet_origWalk hN hp o)
    (h.cond_cylinder hN hp hX ho) n fun x x' hx h ↦ h.congr hx

theorem measurableSet_hitsPNEFirst (hX : ∀ t v, MeasurableSet {ω | X t ω = v}) (o : Orientation N) :
    MeasurableSet {ω | HitsPNEFirst o fun t ↦ X t ω} := by
  have h1 : ∀ t (q : Profile N → Prop), MeasurableSet {ω | q (X t ω)} := fun t q ↦ by
    have h2 : {ω | q (X t ω)} = ⋃ v, ⋃ (_ : q v), {ω | X t ω = v} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, exists_eq_right']
    rw [h2]
    exact MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦ hX t v
  have h3 : {ω | HitsPNEFirst o fun t ↦ X t ω} = ⋃ σ, ({ω | IsPNE o (X σ ω)} ∩
      ⋂ r, ⋂ (_ : r ≤ σ), {ω | ∀ T, IsTrap o T → X r ω ∉ T}) := by
    ext ω
    simp only [HitsPNEFirst, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
  rw [h3]
  exact MeasurableSet.iUnion fun σ ↦ (h1 σ _).inter (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
    h1 r fun v ↦ ∀ T, IsTrap o T → v ∉ T)

/-- The probability of the event `{G = o} ∩ {τ ≥ ξ}`. -/
theorem IsQuenchedChain.measureReal_inter (h : IsQuenchedChain P G X p) (hN : 1 ≤ N) (hp : IsTransition p c)
    (hX : ∀ t v, MeasurableSet {ω | X t ω = v}) (hG : ∀ o, MeasurableSet {ω | G ω = o}) (o : Orientation N) :
    P.real ({ω | G ω = o} ∩ {ω | HitsPNEFirst o fun t ↦ X t ω}ᶜ) =
      P.real {ω | G ω = o} * (clocksLaw N).real {χ | HitsPNEFirst o fun t ↦ origWalk p o χ t}ᶜ := by
  by_cases ho : P {ω | G ω = o} = 0
  · rw [measureReal_def, measureReal_def, ho, measure_mono_null Set.inter_subset_left ho]
    simp
  · have := cond_isProbabilityMeasure (μ := P) ho
    rw [measureReal_def, ← cond_mul_eq_inter (hG o), ENNReal.toReal_mul, mul_comm,
      prob_compl_eq_one_sub (measurableSet_hitsPNEFirst hX o), h.cond_hitsPNEFirst hN hp hX ho,
      ← prob_compl_eq_one_sub (measurableSet_hitsPNEFirst (measurableSet_origWalk hN hp o) o)]
    rfl

/-- The probability of the event `{τ ≥ ξ}` is the annealed probability for the canonical construction. -/
theorem IsQuenchedChain.measureReal_not_hitsPNEFirst (h : IsQuenchedChain P G X p) (hN : 1 ≤ N)
    (hp : IsTransition p c) (hX : ∀ t v, MeasurableSet {ω | X t ω = v}) (hG : ∀ o, MeasurableSet {ω | G ω = o})
    {ρ : ProbVec SignType} (hlaw : ∀ o, P.real {ω | G ω = o} = ρ.wt o) :
    P.real {ω | ¬HitsPNEFirst (G ω) fun t ↦ X t ω} =
      ρ.annealed fun (o : Orientation N) (χ : Clocks N) ↦ ¬HitsPNEFirst o (origWalk p o χ) := by
  have h1 : {ω | ¬HitsPNEFirst (G ω) fun t ↦ X t ω} =
      ⋃ o ∈ (univ : Finset (Orientation N)), ({ω | G ω = o} ∩ {ω | HitsPNEFirst o fun t ↦ X t ω}ᶜ) := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · exact fun hω ↦ ⟨G ω, mem_univ _, rfl, hω⟩
    · rintro ⟨o, -, rfl, hω⟩
      exact hω
  have h2 := measureReal_biUnion_finset (μ := P) (s := (univ : Finset (Orientation N)))
    (f := fun o ↦ {ω | G ω = o} ∩ {ω | HitsPNEFirst o fun t ↦ X t ω}ᶜ)
    (fun o _ o' _ hoo' ↦ Set.disjoint_left.2 fun ω h2 h3 ↦ hoo' (h2.1.symm.trans h3.1))
    fun o _ ↦ (hG o).inter (measurableSet_hitsPNEFirst hX o).compl
  rw [h1, h2, ρ.annealed_eq_sum _ (univ : Finset (Orientation N)) fun o ↦ mem_univ o]
  refine sum_congr rfl fun o _ ↦ ?_
  rw [h.measureReal_inter hN hp hX hG o, hlaw o]
  rfl

end RandomGames
