module

public import RandomGames.Main.GoodClusters

/-! # All designated vertices in the clusters that are discovered are equilibria: Lemma 3.5

For a set `T` of vertices let `𝓕_T` be the event that the designated vertex of `T` belongs to the cluster number
`k + 1`. When this cluster is discovered, the process has not visited the vertices of `T` and their neighbours.
Hence `𝓕_T` depends only on the clocks, on the set `𝒟` and on the orientations of the edges that are not incident to
`T`, and the probability of `𝓕_T ∩ {T is a trap}` is bounded with the comparison of traps and PNEs. There are only
polynomially many sets `T` for each designated vertex.

* `ArrivesNear`: the event `𝓕_T`.
* `ArrivesNear.congr`: this event does not depend on the orientations of the edges that are incident to `T`.
* `annealed_trap_le`: the estimate (3.10).
* `expSmall_not_only_equilibria`: Lemma 3.5.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Classical

namespace RandomGames

variable {N : ℕ} {β : ℝ}

/-- There are at most `(#B + 1) ^ r` subsets of `B` with at most `r` elements. -/
theorem card_powerset_filter_le {α : Type*} (B : Finset α) (r : ℕ) :
    #(B.powerset.filter fun T ↦ #T ≤ r) ≤ (#B + 1) ^ r := by
  have h1 : (B.powerset.filter fun T ↦ #T ≤ r) = (range (r + 1)).biUnion fun k ↦ powersetCard k B := by
    ext F
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨fun h ↦ ⟨#F, by omega, h.1, rfl⟩, fun ⟨k, hk, h, h'⟩ ↦ ⟨h, by omega⟩⟩
  calc #(B.powerset.filter fun T ↦ #T ≤ r) ≤ ∑ k ∈ range (r + 1), #(powersetCard k B) := by
        rw [h1]; exact card_biUnion_le
    _ = ∑ k ∈ range (r + 1), (#B).choose k := by simp
    _ ≤ ∑ k ∈ range (r + 1), #B ^ k * 1 ^ (r - k) * r.choose k := by
        refine sum_le_sum fun k hk ↦ ?_
        rw [one_pow, mul_one]
        calc (#B).choose k ≤ #B ^ k := Nat.choose_le_pow _ k
          _ ≤ #B ^ k * r.choose k := Nat.le_mul_of_pos_right _
              (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk)))
    _ = (#B + 1) ^ r := (add_pow _ 1 r).symm

/-- The sets that can be the vertex sets of traps with at most `m` elements that contain `d`. -/
noncomputable def trapSets (m : ℕ) (d : Profile N) : Finset (Finset (Profile N)) :=
  (ball m d).powerset.filter fun T ↦ #T ≤ m

theorem card_trapSets_le (hN : 1 ≤ N) (m : ℕ) (d : Profile N) :
    #(trapSets m d) ≤ (N + 1) ^ ((m + 1) * m) := by
  refine (card_powerset_filter_le _ _).trans ?_
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ m
  have h1 : #(ball m d) ≤ (N + 1) ^ m := (card_ball m d).trans_le (card_smallSets_le N m)
  have h2 : 1 ≤ (N + 1) ^ m := Nat.one_le_pow _ _ (by omega)
  calc #(ball m d) + 1 ≤ (N + 1) ^ m * 2 := by omega
    _ ≤ (N + 1) ^ (m + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (by omega)

/-- If each point belongs to at most `M` of the events, then the sum of their probabilities is at most `M`. -/
theorem sum_measureReal_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Finset ι) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) {M : ℝ}
    (h : ∀ ω, (#(J.filter fun i ↦ ω ∈ A i) : ℝ) ≤ M) : ∑ i ∈ J, μ.real (A i) ≤ M := by
  have h1 : ∀ i, Integrable ((A i).indicator (1 : Ω → ℝ)) μ := fun i ↦
    (integrable_const (1 : ℝ)).indicator (hA i)
  calc ∑ i ∈ J, μ.real (A i) = ∑ i ∈ J, ∫ ω, (A i).indicator (1 : Ω → ℝ) ω ∂μ :=
        sum_congr rfl fun i _ ↦ (integral_indicator_one (hA i)).symm
    _ = ∫ ω, ∑ i ∈ J, (A i).indicator (1 : Ω → ℝ) ω ∂μ := (integral_finsetSum _ fun i _ ↦ h1 i).symm
    _ ≤ ∫ _ω, M ∂μ := by
        refine integral_mono (integrable_finsetSum _ fun i _ ↦ h1 i) (integrable_const M) fun ω ↦ ?_
        refine le_trans (le_of_eq ?_) (h ω)
        simp [Set.indicator_apply]
    _ = M := by simp

variable {p : Orientation N → Profile N → Profile N → ℝ} {c : ℝ} {m : ℕ}
  {des : Finset (Profile N) → Profile N}

/-- An event that depends only on the path up to a given time is measurable. -/
theorem measurableSet_walk (hN : 1 ≤ N) (hp : IsTransition p c) (o : Orientation N) (D : Finset (Profile N)) (t : ℕ)
    {𝒜 : (ℕ → Profile N) → Prop} (h : ∀ x x', (∀ r ≤ t, x r = x' r) → 𝒜 x → 𝒜 x') :
    MeasurableSet {χ : Clocks N | 𝒜 (walk p o D χ)} :=
  UpTo.measurableSet (𝒜 := fun z ↦ 𝒜 fun r ↦ (z r).1) (isStochastic_row hN hp o)
    fun z z' hz ↦ h _ _ fun r hr ↦ by rw [hz r hr]

/-- The event that the cluster number `k + 1` is discovered at time `t`, that the first `k + 1` clusters are good and
that the designated vertex of `T` belongs to the cluster number `k + 1`. -/
def ArrivesNear (p : Orientation N → Profile N → Profile N → ℝ) (m : ℕ) (des : Finset (Profile N) → Profile N)
    (T : Finset (Profile N)) (k t : ℕ) (o : Orientation N) (χ : Clocks N) : Prop :=
  Arrives m (designated m des o) (walk p o (designated m des o) χ)
    (fun r ↦ IsGood m (designated m des o) (walk p o (designated m des o) χ r)) k t ∧
  IsGood m (designated m des o) (walk p o (designated m des o) χ t) ∧
  des T ∈ designated m des o ∧ des T ∈ comp m (designated m des o) (walk p o (designated m des o) χ t) ∧
  Profile.zero ∉ nearSet m (designated m des o)

theorem measurableSet_arrivesNear (hN : 1 ≤ N) (hp : IsTransition p c) (T : Finset (Profile N)) (k t : ℕ)
    (o : Orientation N) : MeasurableSet {χ | ArrivesNear p m des T k t o χ} := by
  refine measurableSet_walk hN hp o _ t (𝒜 := fun x ↦ Arrives m (designated m des o) x
    (fun r ↦ IsGood m (designated m des o) (x r)) k t ∧ IsGood m (designated m des o) (x t) ∧
    des T ∈ designated m des o ∧ des T ∈ comp m (designated m des o) (x t) ∧
    Profile.zero ∉ nearSet m (designated m des o)) fun x x' hx h ↦ ?_
  rw [← hx t le_rfl]
  exact ⟨h.1.congr hx fun r hr hr' ↦ hx r hr.le ▸ hr', h.2⟩

/-- The event `ArrivesNear` does not depend on the orientations of the edges that are incident to the trap `T`, if the
set of the designated vertices is kept. -/
theorem ArrivesNear.congr (hp : IsTransition p c) (hdes : ∀ U, U.Nonempty → des U ∈ U)
    {T : Finset (Profile N)} (hTm : #T ≤ m) {k t : ℕ} {o o' : Orientation N} {χ : Clocks N}
    (h : ArrivesNear p m des T k t o χ) (hT : IsTrap o T)
    (ho : ∀ x i, x ∉ T → x.flip i ∉ T → o' (edge x i) = o (edge x i))
    (hD : designated m des o' = designated m des o) : ArrivesNear p m des T k t o' χ := by
  have hm : 1 ≤ m := by have := hT.four_le_card; omega
  have hdT := hdes T hT.nonempty
  -- the vertices of `T` and their neighbours belong to the cluster number `k + 1`
  have h1 : ∀ v, hammingDist v (des T) ≤ m - 1 →
      v ∈ comp m (designated m des o) (walk p o (designated m des o) χ t) := fun v hv ↦
    mem_comp_of_dist_le h.2.2.1 h.2.2.2.1 hv
  have h2 : ∀ v ∈ T, hammingDist v (des T) + 2 ≤ m := fun v hv ↦
    (hT.hammingDist_add_two_le hv hdT).trans hTm
  -- they are not visited before the discovery of the cluster
  have h3 : ∀ r < t, walk p o (designated m des o) χ r ∉
      comp m (designated m des o) (walk p o (designated m des o) χ t) := fun r hr ↦
    h.1.notMem_comp hm (fun _ hr ↦ hr) h.2.2.2.2 hr
  have h4 := walk_congr_env hp (o := o) (o' := o') (designated m des o) χ (t := t) fun r hr i ↦ by
    refine (ho _ i (fun hx ↦ h3 r hr (h1 _ ?_)) fun hx ↦ h3 r hr (h1 _ ?_)).symm
    · have := h2 _ hx
      omega
    · have h5 := h2 _ hx
      have h6 := (adj_flip (walk p o (designated m des o) χ r) i).le_hammingDist (des T)
      omega
  rw [ArrivesNear, hD, ← h4 t le_rfl]
  exact ⟨h.1.congr h4 fun r hr hr' ↦ h4 r hr.le ▸ hr', h.2⟩

theorem ArrivesNear.unique {T T' : Finset (Profile N)} {k t t' : ℕ} {o : Orientation N} {χ : Clocks N}
    (h : ArrivesNear p m des T k t o χ) (h' : ArrivesNear p m des T' k t' o χ) : t = t' := h.1.unique h'.1

/-- The number of the sets `T` whose designated vertex belongs to the cluster number `k + 1`. -/
theorem card_arrivesNear_le (hN : 1 ≤ N) (hm : 1 ≤ m) (k : ℕ) (o : Orientation N) (χ : Clocks N) :
    #((univ.filter fun T ↦ T ∈ trapSets m (des T)).filter fun T ↦ ∃ t, ArrivesNear p m des T k t o χ) ≤
      m * (N + 1) ^ ((m + 1) * m) := by
  by_cases h : ∃ T t, ArrivesNear p m des T k t o χ
  · obtain ⟨T₀, t₀, h₀⟩ := h
    set D := designated m des o
    set u := walk p o D χ t₀
    have h1 : ((univ.filter fun T ↦ T ∈ trapSets m (des T)).filter
        fun T ↦ ∃ t, ArrivesNear p m des T k t o χ) ⊆ (designatedOf m D u).biUnion fun d ↦ trapSets m d := by
      intro T hT
      rw [mem_filter, mem_filter] at hT
      obtain ⟨⟨-, hT⟩, t, ht⟩ := hT
      obtain rfl := h₀.unique ht
      refine mem_biUnion.2 ⟨des T, ?_, hT⟩
      rw [← ht.2.1.inter_comp hm ht.1.mem]
      exact mem_inter.2 ⟨ht.2.2.1, ht.2.2.2.1⟩
    calc _ ≤ _ := card_le_card h1
      _ ≤ #(designatedOf m D u) * (N + 1) ^ ((m + 1) * m) :=
          card_biUnion_le_card_mul _ _ _ fun d _ ↦ card_trapSets_le hN m d
      _ ≤ _ := Nat.mul_le_mul_right _ (card_designatedOf_le m D u)
  · push Not at h
    rw [filter_eq_empty_iff.2 fun T _ ⟨t, ht⟩ ↦ h T t ht]
    simp

/-- The estimate (3.10): the probability that the first `k + 1` clusters are good and that the cluster number `k + 1`
contains the designated vertex of a trap. -/
theorem annealed_trap_le (h0 : 0 < β) (h1 : β < 1 / 2) (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : IsTransition p c)
    (hdes : ∀ U, U.Nonempty → des U ∈ U) (k : ℕ) :
    (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦
      ∃ T ∈ univ.filter (fun T ↦ T ∈ trapSets m (des T)), ∃ t, ArrivesNear p m des T k t o χ ∧ IsTrap o T ∧
        Uncrowded m o) ≤
      switchConst β m * (1 - β) ^ (3 * N) * (m * ((N : ℝ) + 1) ^ ((m + 1) * m)) := by
  have hC : 0 ≤ switchConst β m * (1 - β) ^ (3 * N) :=
    mul_nonneg (switchConst_pos h0 h1 m).le (pow_nonneg (by linarith) _)
  have hmeas : ∀ T t (o : Orientation N), MeasurableSet
      {χ : Clocks N | ArrivesNear p m des T k t o χ ∧ IsTrap o T ∧ Uncrowded m o} := fun T t o ↦
    (measurableSet_arrivesNear hN hp T k t o).inter (MeasurableSet.const _)
  -- the comparison for a given set `T`
  have h2 : ∀ T ∈ univ.filter (fun T : Finset (Profile N) ↦ T ∈ trapSets m (des T)),
      (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦
        ∃ t, ArrivesNear p m des T k t o χ ∧ IsTrap o T ∧ Uncrowded m o) ≤
      switchConst β m * (1 - β) ^ (3 * N) * (signLaw β h0.le h1.le).annealed
        fun (o : Orientation N) (χ : Clocks N) ↦ ∃ t, ArrivesNear p m des T k t o χ := by
    intro T hT
    have hTm : #T ≤ m := (mem_filter.1 (mem_filter.1 hT).2).2
    refine ProbVec.annealed_exists_le_mul _ (hmeas T) (fun t t' o χ h h' ↦ h.1.unique h'.1)
      (fun t o ↦ measurableSet_arrivesNear hN hp T k t o) (fun t t' o χ h h' ↦ h.unique h') fun t ↦ ?_
    refine ProbVec.annealed_le_mul _ (hmeas T t) (measurableSet_arrivesNear hN hp T k t) fun χ ↦ ?_
    by_cases hT4 : 4 ≤ #T
    · exact pr_isTrap_le h0 h1 hdes hT4 hTm fun o o' h hT ho hD ↦ h.congr hp hdes hTm hT ho hD
    · refine le_trans (le_of_eq ?_) (mul_nonneg hC (ProbVec.pr_nonneg _ _))
      exact (ProbVec.pr_congr _ fun o ↦ ⟨fun h ↦ hT4 h.2.1.four_le_card, False.elim⟩).trans
        (ProbVec.pr_false _)
  refine (ProbVec.annealed_exists_le _ _ _).trans ((sum_le_sum h2).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  simp only [ProbVec.annealed]
  rw [← ProbVec.ex_sum]
  refine (ProbVec.ex_mono _ fun o ↦ ?_).trans_eq (ProbVec.ex_const _ _)
  refine sum_measureReal_le (clocksLaw N) _ (fun T ↦ {χ | ∃ t, ArrivesNear p m des T k t o χ}) (fun T ↦ ?_)
    fun χ ↦ ?_
  · have h3 : {χ : Clocks N | ∃ t, ArrivesNear p m des T k t o χ} = ⋃ t, {χ | ArrivesNear p m des T k t o χ} := by
      ext χ
      simp
    rw [h3]
    exact MeasurableSet.iUnion fun t ↦ measurableSet_arrivesNear hN hp T k t o
  · exact_mod_cast card_arrivesNear_le hN hm k o χ

/-- The cluster of `X̃_r` is good, and all designated vertices in this cluster are PNEs. -/
def GoodPNE (m : ℕ) (D : Finset (Profile N)) (o : Orientation N) (x : ℕ → Profile N) (r : ℕ) : Prop :=
  IsGood m D (x r) ∧ ∀ d ∈ D ∩ clusterOf m D (x r), IsPNE o d

/-- If the first `q` clusters are good and if one of them contains the designated vertex of a trap, then the event
`ArrivesNear` occurs for this trap. -/
theorem exists_arrivesNear (hdes : ∀ U, U.Nonempty → des U ∈ U) {o : Orientation N} {χ : Clocks N} {q : ℕ}
    (h0 : Profile.zero ∉ nearSet m (designated m des o))
    (h : ∀ k ≤ q, Discovers m (designated m des o) (walk p o (designated m des o) χ)
      (fun r ↦ IsGood m (designated m des o) (walk p o (designated m des o) χ r)) k)
    (h' : ¬∀ k ≤ q, Discovers m (designated m des o) (walk p o (designated m des o) χ)
      (GoodPNE m (designated m des o) o (walk p o (designated m des o) χ)) k) :
    ∃ k ∈ range q, ∃ T ∈ univ.filter (fun T ↦ T ∈ trapSets m (des T)), ∃ t,
      ArrivesNear p m des T k t o χ ∧ IsTrap o T := by
  set D := designated m des o
  set x := walk p o D χ
  push Not at h'
  have hk := Nat.find_spec h'
  have hmin := fun j ↦ Nat.find_min (H := h') (m := j)
  generalize Nat.find h' = k at hk hmin
  rcases k with _ | k
  · exact absurd ⟨0, ∅, .zero⟩ hk.2
  have h1 : Discovers m D x (GoodPNE m D o x) k := by
    have := hmin k (Nat.lt_succ_self k)
    rw [not_and, not_not] at this
    exact this (by omega)
  obtain ⟨t, ⟨s, W, h2, h3⟩, h4⟩ := exists_disc_succ_iff.1 (h (k + 1) hk.1)
  obtain ⟨s', W', h5⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2.unique h5
  obtain ⟨d, hd, hdp⟩ : ∃ d ∈ D ∩ clusterOf m D (x t), ¬IsPNE o d := by
    by_contra hcon
    push Not at hcon
    exact hk.2 ⟨t, _, h5.succ h3 ⟨h4, hcon⟩⟩
  rw [mem_inter] at hd
  obtain ⟨T, hT, hTm, rfl, hdT⟩ := exists_isTrap_of_mem_designated hdes hd.1 hdp
  refine ⟨k, mem_range.2 (by omega), T, mem_filter.2 ⟨mem_univ _, ?_⟩, t, ⟨⟨s, W, h2, h3⟩, h4, hd.1,
    clusterOf_subset_comp m D _ hd.2, h0⟩, hT⟩
  refine mem_filter.2 ⟨mem_powerset.2 fun v hv ↦ mem_ball.2 ?_, hTm⟩
  have := hT.hammingDist_add_two_le hv hdT
  omega

/-- **Lemma 3.5.** With a probability that is exponentially close to one, `S_k < ∞`, the cluster of `X̃_{S_k}` is good
and all designated vertices in this cluster are PNEs, for `1 ≤ k ≤ q_N`. The bound does not depend on the transition
probabilities of the process. -/
theorem expSmall_not_only_equilibria (h0 : 0 < β) (h1 : β < 1 / 2) {q : ℕ → ℕ} (hq : SubExp fun N ↦ (q N : ℝ)) :
    ∃ f : ℕ → ℝ, ExpSmall f ∧ ∀ N, 1 ≤ N → ∀ (p : Orientation N → Profile N → Profile N → ℝ) (c : ℝ),
      IsTransition p c → 0 < c → ∀ des : Finset (Profile N) → Profile N, (∀ U, U.Nonempty → des U ∈ U) →
      (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦ Atypical (mBeta β) (q N) o ∨
        ¬∀ k ≤ q N, Discovers (mBeta β) (designated (mBeta β) des o) (walk p o (designated (mBeta β) des o) χ)
          (GoodPNE (mBeta β) (designated (mBeta β) des o) o (walk p o (designated (mBeta β) des o) χ)) k) ≤
        f N := by
  obtain ⟨f, hf, hf'⟩ := expSmall_not_discovers h0 h1 hq
  have hm := one_le_mBeta h0 h1.le
  set m := mBeta β
  have hq0 : 0 < 1 - β := by linarith
  have e1 : ExpSmall fun N ↦ (q N : ℝ) * (switchConst β m * m * (((N : ℝ) + 1) ^ ((m + 1) * m) *
      ((1 - β) ^ 3) ^ N)) := by
    refine ExpSmall.subExp_mul (ExpSmall.const_mul (ExpSmall.pow_mul (expSmall_pow (by positivity) ?_) _) ?_) hq
      fun N ↦ by positivity
    · exact pow_lt_one₀ hq0.le (by linarith) (by norm_num)
    · exact mul_nonneg (switchConst_pos h0 h1 m).le (by positivity)
  refine ⟨_, (expSmall_atypical h0 h1 hq).add (hf.add e1), fun N hN p c hp hc des hdes ↦ ?_⟩
  -- a trap in one of the clusters
  have h2 : (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦ ∃ k ∈ range (q N),
      ∃ T ∈ univ.filter (fun T ↦ T ∈ trapSets m (des T)), ∃ t, ArrivesNear p m des T k t o χ ∧ IsTrap o T ∧
        Uncrowded m o) ≤
      q N * (switchConst β m * m * (((N : ℝ) + 1) ^ ((m + 1) * m) * ((1 - β) ^ 3) ^ N)) := by
    refine (ProbVec.annealed_exists_le _ _ _).trans ((sum_le_sum fun k _ ↦
      annealed_trap_le h0 h1 hN hm hp hdes k).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, ← pow_mul]
    ring
  rw [← ProbVec.annealed_env (N := N)]
  refine le_trans (ProbVec.annealed_mono _ fun o χ h ↦ ?_) ((ProbVec.annealed_or_le _ _ _).trans
    (add_le_add le_rfl ((ProbVec.annealed_or_le _ _ _).trans (add_le_add (hf' N hN p c hp hc des hdes) h2))))
  by_cases ho : Atypical m (q N) o
  · exact .inl ho
  · refine .inr ?_
    by_cases hd : ∀ k ≤ q N, Discovers m (designated m des o) (walk p o (designated m des o) χ)
      (fun r ↦ IsGood m (designated m des o) (walk p o (designated m des o) χ r)) k
    · right
      have ho' := ho
      simp only [Atypical, not_or, not_exists, not_and, not_not] at ho'
      obtain ⟨k, hk, T, hT, t, ht, hTo⟩ := exists_arrivesNear hdes (ho'.2.2.2.1 des hdes) hd
        (h.resolve_left ho)
      exact ⟨k, hk, T, hT, t, ht, hTo, ho'.2.2.2.2⟩
    · exact .inl hd

end RandomGames
