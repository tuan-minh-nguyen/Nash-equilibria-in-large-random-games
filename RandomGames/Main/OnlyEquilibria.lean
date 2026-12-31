module

public import RandomGames.Cluster.Comparison
public import RandomGames.Main.GoodClusters

/-! # All designated vertices in the clusters that are discovered are equilibria: Lemma 3.5

For a set `𝔡` of vertices let `𝓕` be the event that the cluster number `k + 1` is discovered at time `t`, that the first
`k + 1` clusters are good and that `𝔡` is the set of the designated vertices in the cluster number `k + 1`. When this
cluster is discovered, the process has not visited its vertices. Hence `𝓕` does not depend on the orientations of the
edges that are incident to the traps whose designated vertices belong to `𝔡`, if the set `𝒟` is kept, and the corrected
version of Lemma 3.4 applies. The estimate follows by a summation over the values of `S_{k+1}` and of `𝔡`.

* `ArrivesWith`: the event `𝓕`.
* `ArrivesWith.congr`: this event does not depend on the orientations of the edges that are incident to the traps.
* `annealed_not_isPNE_le`: the estimate (3.12).
* `expSmall_not_only_equilibria`: Lemma 3.5.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Classical

namespace RandomGames

variable {N : ℕ} {β : ℝ} {p : Orientation N → Profile N → Profile N → ℝ} {c : ℝ} {m : ℕ}
  {des : Finset (Profile N) → Profile N}

/-- An event that depends only on the path up to a given time is measurable. -/
theorem measurableSet_walk (hN : 1 ≤ N) (hp : IsTransition p c) (o : Orientation N) (D : Finset (Profile N)) (t : ℕ)
    {𝒜 : (ℕ → Profile N) → Prop} (h : ∀ x x', (∀ r ≤ t, x r = x' r) → 𝒜 x → 𝒜 x') :
    MeasurableSet {χ : Clocks N | 𝒜 (walk p o D χ)} :=
  UpTo.measurableSet (𝒜 := fun z ↦ 𝒜 fun r ↦ (z r).1) (isStochastic_row hN hp o)
    fun z z' hz ↦ h _ _ fun r hr ↦ by rw [hz r hr]

/-- The event that the cluster number `k + 1` is discovered at time `t`, that the first `k + 1` clusters are good, that
`𝔡` is the set of the designated vertices in the cluster number `k + 1`, and that `0 ∉ Π_N`. -/
def ArrivesWith (p : Orientation N → Profile N → Profile N → ℝ) (m : ℕ) (des : Finset (Profile N) → Profile N)
    (𝔡 : Finset (Profile N)) (k t : ℕ) (o : Orientation N) (χ : Clocks N) : Prop :=
  Arrives m (designated m des o) (walk p o (designated m des o) χ)
    (fun r ↦ IsGood m (designated m des o) (walk p o (designated m des o) χ r)) k t ∧
  IsGood m (designated m des o) (walk p o (designated m des o) χ t) ∧
  designated m des o ∩ clusterOf m (designated m des o) (walk p o (designated m des o) χ t) = 𝔡 ∧
  Profile.zero ∉ nearSet m (designated m des o)

theorem measurableSet_arrivesWith (hN : 1 ≤ N) (hp : IsTransition p c) (𝔡 : Finset (Profile N)) (k t : ℕ)
    (o : Orientation N) : MeasurableSet {χ | ArrivesWith p m des 𝔡 k t o χ} := by
  refine measurableSet_walk hN hp o _ t (𝒜 := fun x ↦ Arrives m (designated m des o) x
    (fun r ↦ IsGood m (designated m des o) (x r)) k t ∧ IsGood m (designated m des o) (x t) ∧
    designated m des o ∩ clusterOf m (designated m des o) (x t) = 𝔡 ∧
    Profile.zero ∉ nearSet m (designated m des o)) fun x x' hx h ↦ ?_
  rw [← hx t le_rfl]
  exact ⟨h.1.congr hx fun r hr hr' ↦ hx r hr.le ▸ hr', h.2⟩

/-- The event `ArrivesWith` does not depend on the orientations of the edges that are incident to a trap whose designated
vertex belongs to `𝔡`, if the set of the designated vertices is kept. -/
theorem ArrivesWith.congr (hp : IsTransition p c) (hdes : ∀ U, U.Nonempty → des U ∈ U)
    {𝔡 T : Finset (Profile N)} (hTm : #T ≤ m) (hT𝔡 : des T ∈ 𝔡) {k t : ℕ} {o o' : Orientation N} {χ : Clocks N}
    (h : ArrivesWith p m des 𝔡 k t o χ) (hT : IsTrap o T)
    (ho : ∀ x i, x ∉ T → x.flip i ∉ T → o' (edge x i) = o (edge x i))
    (hD : designated m des o' = designated m des o) : ArrivesWith p m des 𝔡 k t o' χ := by
  have hm : 1 ≤ m := by have := hT.four_le_card; omega
  have hdT := hdes T hT.nonempty
  have hdT' := mem_inter.1 (h.2.2.1 ▸ hT𝔡)
  -- the vertices of `T` and their neighbours belong to the cluster number `k + 1`
  have h1 : ∀ v, hammingDist v (des T) ≤ m - 1 →
      v ∈ comp m (designated m des o) (walk p o (designated m des o) χ t) := fun v hv ↦
    mem_comp_of_dist_le hdT'.1 (clusterOf_subset_comp m _ _ hdT'.2) hv
  have h2 : ∀ v ∈ T, hammingDist v (des T) + 2 ≤ m := fun v hv ↦
    (hT.hammingDist_add_two_le hv hdT).trans hTm
  -- they are not visited before the discovery of the cluster
  have h3 : ∀ r < t, walk p o (designated m des o) χ r ∉
      comp m (designated m des o) (walk p o (designated m des o) χ t) := fun r hr ↦
    h.1.notMem_comp hm (fun _ hr ↦ hr) h.2.2.2 hr
  have h4 := walk_congr_env hp (o := o) (o' := o') (designated m des o) χ (t := t) fun r hr i ↦ by
    refine (ho _ i (fun hx ↦ h3 r hr (h1 _ ?_)) fun hx ↦ h3 r hr (h1 _ ?_)).symm
    · have := h2 _ hx
      omega
    · have h5 := h2 _ hx
      have h6 := (adj_flip (walk p o (designated m des o) χ r) i).le_hammingDist (des T)
      omega
  rw [ArrivesWith, hD, ← h4 t le_rfl]
  exact ⟨h.1.congr h4 fun r hr hr' ↦ h4 r hr.le ▸ hr', h.2⟩

/-- The estimate (3.12): the probability that the first `k + 1` clusters are good and that the cluster number `k + 1`
contains the designated vertex of a trap, on the events `0 ∉ Π_N` and `Uncrowded`. -/
theorem annealed_not_isPNE_le (h0 : 0 < β) (h1 : β < 1 / 2) (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : IsTransition p c)
    (hdes : ∀ U, U.Nonempty → des U ∈ U) (k : ℕ) :
    (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦
      ∃ z : ℕ × Finset (Profile N), ArrivesWith p m des z.2 k z.1 o χ ∧ (∃ d ∈ z.2, ¬IsPNE o d) ∧ Uncrowded m o) ≤
      comparisonConst β m N := by
  have huniq : ∀ (z z' : ℕ × Finset (Profile N)) (o : Orientation N) (χ : Clocks N),
      ArrivesWith p m des z.2 k z.1 o χ → ArrivesWith p m des z'.2 k z'.1 o χ → z = z' := by
    rintro ⟨t, 𝔡⟩ ⟨t', 𝔡'⟩ o χ h h'
    simp only at h h'
    obtain rfl := h.1.unique h'.1
    rw [← h.2.2.1, ← h'.2.2.1]
  have h2 := (signLaw β h0.le h1.le).annealed_exists_le_mul
    (A := fun (z : ℕ × Finset (Profile N)) (o : Orientation N) (χ : Clocks N) ↦
      ArrivesWith p m des z.2 k z.1 o χ ∧ (∃ d ∈ z.2, ¬IsPNE o d) ∧ Uncrowded m o)
    (B := fun (z : ℕ × Finset (Profile N)) (o : Orientation N) (χ : Clocks N) ↦
      ArrivesWith p m des z.2 k z.1 o χ) (κ := comparisonConst β m N)
    (fun z o ↦ (measurableSet_arrivesWith hN hp z.2 k z.1 o).inter (MeasurableSet.const _))
    (fun z z' o χ h h' ↦ huniq z z' o χ h.1 h'.1) (fun z o ↦ measurableSet_arrivesWith hN hp z.2 k z.1 o) huniq
    fun z ↦ ?_
  · refine h2.trans ((mul_le_mul_of_nonneg_left (ProbVec.annealed_le_one _ _)
      (comparisonConst_nonneg h0 h1 m N)).trans_eq (mul_one _))
  · refine ProbVec.annealed_le_mul _ (fun o ↦ (measurableSet_arrivesWith hN hp z.2 k z.1 o).inter
      (MeasurableSet.const _)) (measurableSet_arrivesWith hN hp z.2 k z.1) fun χ ↦ ?_
    by_cases h𝔡 : #z.2 ≤ m
    · exact pr_not_isPNE_le h0 h1 hN hdes h𝔡 (fun o h ↦ h.2.2.1 ▸ inter_subset_left)
        fun T hTm hT𝔡 o o' h hT ho hD ↦ h.congr hp hdes hTm hT𝔡 hT ho hD
    · -- a good cluster contains at most `m` designated vertices
      refine le_trans (le_of_eq ?_)
        (mul_nonneg (comparisonConst_nonneg h0 h1 m N) (ProbVec.pr_nonneg _ _))
      refine (ProbVec.pr_congr _ fun o ↦ ⟨fun h ↦ h𝔡 ?_, False.elim⟩).trans (ProbVec.pr_false _)
      rw [← h.1.2.2.1, h.1.2.1.inter_clusterOf hm h.1.1.mem]
      exact card_designatedOf_le m _ _

/-- The cluster of `X̃_r` is good, and all designated vertices in this cluster are PNEs. -/
def GoodPNE (m : ℕ) (D : Finset (Profile N)) (o : Orientation N) (x : ℕ → Profile N) (r : ℕ) : Prop :=
  IsGood m D (x r) ∧ ∀ d ∈ D ∩ clusterOf m D (x r), IsPNE o d

/-- If the first `q` clusters are good and if one of them contains a designated vertex that is not a PNE, then the event
`ArrivesWith` occurs for this cluster. -/
theorem exists_arrivesWith {o : Orientation N} {χ : Clocks N} {q : ℕ}
    (h0 : Profile.zero ∉ nearSet m (designated m des o))
    (h : ∀ k ≤ q, Discovers m (designated m des o) (walk p o (designated m des o) χ)
      (fun r ↦ IsGood m (designated m des o) (walk p o (designated m des o) χ r)) k)
    (h' : ¬∀ k ≤ q, Discovers m (designated m des o) (walk p o (designated m des o) χ)
      (GoodPNE m (designated m des o) o (walk p o (designated m des o) χ)) k) :
    ∃ k ∈ range q, ∃ z : ℕ × Finset (Profile N),
      ArrivesWith p m des z.2 k z.1 o χ ∧ ∃ d ∈ z.2, ¬IsPNE o d := by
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
  exact ⟨k, mem_range.2 (by omega), (t, D ∩ clusterOf m D (x t)), ⟨⟨s, W, h2, h3⟩, h4, rfl, h0⟩, d, hd, hdp⟩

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
  have e1 : ExpSmall fun N ↦ (q N : ℝ) * comparisonConst β m N :=
    (expSmall_comparisonConst h0 h1 m).subExp_mul hq fun N ↦ by positivity
  refine ⟨_, (expSmall_atypical h0 h1 hq).add (hf.add e1), fun N hN p c hp hc des hdes ↦ ?_⟩
  -- a designated vertex in one of the clusters is not a PNE
  have h2 : (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦ ∃ k ∈ range (q N),
      ∃ z : ℕ × Finset (Profile N), ArrivesWith p m des z.2 k z.1 o χ ∧ (∃ d ∈ z.2, ¬IsPNE o d) ∧ Uncrowded m o) ≤
      q N * comparisonConst β m N := by
    refine (ProbVec.annealed_exists_le _ _ _).trans ((sum_le_sum fun k _ ↦
      annealed_not_isPNE_le h0 h1 hN hm hp hdes k).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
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
      obtain ⟨k, hk, z, hz, hzd⟩ := exists_arrivesWith (ho'.2.2.2.1 des hdes) hd (h.resolve_left ho)
      exact ⟨k, hk, z, hz, hzd, ho'.2.2.2.2⟩
    · exact .inl hd

end RandomGames
