module

public import RandomGames.Cluster.Reorient
public import RandomGames.Main.OnlyEquilibria

/-! # The probability to hit an equilibrium in a new cluster: Lemma 3.6

* `Hits m D x r`: at time `r + m - 1` the path is at a designated vertex of the cluster of `x r`. For `r = S_k` this
  is the event `𝒜_k`.
* `ArrivesGood`: the event `{S_{k+1} = t} ∩ 𝓑_{k+1} ∩ 𝓙_{k+1} ∩ 𝓖_k ∩ {0 ∉ Π_N}`.
* `arrivesGood_reorient`: this event is preserved if the edges of a shortest path from `X̃_t` to a designated vertex
  are oriented towards this designated vertex.
* `mul_annealed_arrivesAt_le`, `mul_annealed_arrivesAt_le'`: the two steps in the proof of Lemma 3.6.
* `mul_annealed_arrivesGood_le`: Lemma 3.6.
* `annealed_goodMiss_le`: the probability that none of the events `𝒜_k`, `k ≤ q`, occurs and that all clusters
  are good and contain no designated vertices of traps is at most `(1 - κ) ^ q`.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped Classical

namespace RandomGames

variable {N : ℕ} {β : ℝ}

/-- At time `r + m - 1` the path is at a designated vertex of the cluster of `x r`. -/
def Hits (m : ℕ) (D : Finset (Profile N)) (x : ℕ → Profile N) (r : ℕ) : Prop :=
  x (r + (m - 1)) ∈ D ∩ clusterOf m D (x r)

/-- The cluster of `x r` is good, all designated vertices in this cluster are PNEs, and the event `Hits` does not
occur. -/
def GoodMiss (m : ℕ) (D : Finset (Profile N)) (o : Orientation N) (x : ℕ → Profile N) (r : ℕ) : Prop :=
  GoodPNE m D o x r ∧ ¬Hits m D x r

/-- A version of `GoodMiss` that depends only on the path up to time `t`. -/
def GoodMissBefore (m : ℕ) (D : Finset (Profile N)) (o : Orientation N) (x : ℕ → Profile N) (t r : ℕ) : Prop :=
  GoodPNE m D o x r ∧ (r + (m - 1) < t → ¬Hits m D x r)

variable {m : ℕ} {D : Finset (Profile N)} {o : Orientation N} {x x' : ℕ → Profile N}

/-- If a new cluster is discovered at time `t`, then the event `Hits` does not occur for the discovery times `r` with
`t ≤ r + m - 1`. -/
theorem Arrives.goodMiss (hm : 1 ≤ m) (hx : ∀ r, Adj (x r) (x (r + 1))) {k t : ℕ}
    (h : Arrives m D x (GoodMissBefore m D o x t) k t) : Arrives m D x (GoodMiss m D o x) k t := by
  obtain ⟨s, W, h1, h2⟩ := h
  refine ⟨s, W, h1.imp_of_subset fun r hr hmem hsub hQ ↦ ⟨hQ.1, fun hhit ↦ ?_⟩, h2⟩
  by_cases hrt : r + (m - 1) < t
  · exact hQ.2 hrt hhit
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (not_lt.1 hrt)
    have h3 := hammingDist_path_le hx t j
    have h4 := h2.lt
    rw [← hj] at h3
    have h5 := mem_inter.1 hhit
    have h6 : x t ∈ comp m D (x r) :=
      mem_comp_of_dist_le h5.1 (clusterOf_subset_comp m D _ h5.2) (h3.trans (by omega))
    rw [← hQ.1.1.clusterOf_eq hm hmem] at h6
    exact h2.notMem (hsub h6)

theorem GoodPNE.congr {r : ℕ} (h : GoodPNE m D o x r) (hx : x r = x' r) : GoodPNE m D o x' r := by
  rwa [GoodPNE, ← hx]

theorem GoodMissBefore.congr {t r : ℕ} (hr : r < t) (h : GoodMissBefore m D o x t r)
    (hx : ∀ r ≤ t, x r = x' r) : GoodMissBefore m D o x' t r := by
  refine ⟨h.1.congr (hx r hr.le), fun hrt ↦ ?_⟩
  rw [Hits, ← hx _ hrt.le, ← hx r hr.le]
  exact h.2 hrt

/-- The cluster number `k + 1` is discovered at time `t`, the first `k + 1` clusters are good and contain no designated
vertices of traps, the event `Hits` does not occur for the first `k` clusters, and `0 ∉ Π_N`. -/
def ArrivesGood (m : ℕ) (D : Finset (Profile N)) (o : Orientation N) (k t : ℕ) (x : ℕ → Profile N) : Prop :=
  Arrives m D x (GoodMissBefore m D o x t) k t ∧ GoodPNE m D o x t ∧ Profile.zero ∉ nearSet m D

theorem ArrivesGood.congr {k t : ℕ} (h : ArrivesGood m D o k t x) (hx : ∀ r ≤ t, x r = x' r) :
    ArrivesGood m D o k t x' :=
  ⟨h.1.congr hx fun _ hr hr' ↦ hr'.congr hr hx, h.2.1.congr (hx t le_rfl), h.2.2⟩

variable {p : Orientation N → Profile N → Profile N → ℝ} {c : ℝ} {des : Finset (Profile N) → Profile N}

/-- If a shortest path from the vertex `X̃_t` to a designated vertex is oriented towards this designated vertex, then
the path up to time `t`, the set `𝒟` and the event `ArrivesGood` do not change. -/
theorem arrivesGood_reorient (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : IsTransition p c)
    (hdes : ∀ U, U.Nonempty → des U ∈ U) {χ : Clocks N} {k t : ℕ}
    (h : ArrivesGood m (designated m des o) o k t (walk p o (designated m des o) χ)) {y : ℕ → Profile N}
    {i : ℕ → Fin N} {v : Profile N} (hy : IsGeodesic y i (m - 1) (walk p o (designated m des o) χ t) v)
    (hv : v ∈ designated m des o) :
    designated m des (reorient y i (m - 1) v o) = designated m des o ∧
    ArrivesGood m (designated m des o) (reorient y i (m - 1) v o) k t
      (walk p (reorient y i (m - 1) v o) (designated m des o) χ) ∧
    walk p (reorient y i (m - 1) v o) (designated m des o) χ t = walk p o (designated m des o) χ t := by
  set D := designated m des o
  set x := walk p o D χ with hxdef
  have hadj : ∀ r, Adj (x r) (x (r + 1)) :=
    walk_adj hN hp (fun v hv ↦ hv.mem_designated hdes hm) χ
  have hfar : ∀ d ∈ D, m - 1 ≤ hammingDist (x t) d := fun d hd ↦
    h.1.le_hammingDist hm (fun r hr ↦ hr.1.1) h.2.2 hadj hd
  have hpne : ∀ d ∈ D, d ∈ comp m D (x t) → IsPNE o d := fun d hd hdc ↦ by
    rw [← h.2.1.1.clusterOf_eq hm h.1.mem] at hdc
    exact h.2.1.2 d (mem_inter.2 ⟨hd, hdc⟩)
  have h1 := designated_reorient hdes hy hv hfar hpne
  have h2 : ∀ d ∈ D, IsPNE (reorient y i (m - 1) v o) d ↔ IsPNE o d := fun d hd ↦
    isPNE_reorient_iff hy hv hfar hpne hd
  have h3 := walk_congr_env hp (o := o) (o' := reorient y i (m - 1) v o) D χ (t := t) fun r hr j ↦ by
    refine (reorient_of_notMem fun hmem ↦ ?_).symm
    exact h.1.notMem_comp hm (fun r hr ↦ hr.1.1) h.2.2 hr (hy.mem_comp_of_edge_mem hv hmem)
  refine ⟨h1, ArrivesGood.congr (x := x) ?_ h3, (h3 t le_rfl).symm⟩
  have h4 : ∀ r, GoodPNE m D o x r → GoodPNE m D (reorient y i (m - 1) v o) x r := fun r hr ↦
    ⟨hr.1, fun d hd ↦ (h2 d (mem_inter.1 hd).1).2 (hr.2 d hd)⟩
  exact ⟨h.1.congr (fun _ _ ↦ rfl) fun r _ hr ↦ ⟨h4 r hr.1, hr.2⟩, h4 t h.2.1, h.2.2⟩

theorem measurableSet_arrivesGood (hN : 1 ≤ N) (hp : IsTransition p c) (o : Orientation N) (k t : ℕ)
    (q : Profile N → Prop) (r : Prop) :
    MeasurableSet {χ : Clocks N | ArrivesGood m D o k t (walk p o D χ) ∧ q (walk p o D χ t) ∧ r} :=
  measurableSet_walk hN hp o D t (𝒜 := fun x ↦ ArrivesGood m D o k t x ∧ q (x t) ∧ r)
    fun _ _ hx h ↦ ⟨h.1.congr hx, hx t le_rfl ▸ h.2.1, h.2.2⟩

/-- A lower bound for the transition probabilities of the extended process along the oriented edges. -/
theorem le_row_of_arc (hp : IsTransition p c) {x y : Profile N} (h : Arc o x y) (b : Bool) :
    min c (N : ℝ)⁻¹ ≤ row p o x b y := by
  cases b
  · exact (min_le_left _ _).trans (hp.le o x y h)
  · simp only [row, if_true, srw, h.adj]
    exact min_le_right _ _

/-- The event `ArrivesGood` for given values `t` of `S_{k+1}`, `x₁` of `X̃_{S_{k+1}}` and `D₀` of the set `𝒟`. -/
def ArrivesAt (p : Orientation N → Profile N → Profile N → ℝ) (m : ℕ) (des : Finset (Profile N) → Profile N)
    (k t : ℕ) (x₁ : Profile N) (D₀ : Finset (Profile N)) (o : Orientation N) (χ : Clocks N) : Prop :=
  ArrivesGood m D₀ o k t (walk p o D₀ χ) ∧ walk p o D₀ χ t = x₁ ∧ designated m des o = D₀

theorem measurableSet_arrivesAt (hN : 1 ≤ N) (hp : IsTransition p c) (k t : ℕ) (x₁ : Profile N)
    (D₀ : Finset (Profile N)) (o : Orientation N) :
    MeasurableSet {χ | ArrivesAt p m des k t x₁ D₀ o χ} :=
  measurableSet_arrivesGood hN hp o k t (· = x₁) _

/-- All edges of a path of length `m - 1` are oriented towards `v` with a probability of at least `β ^ (m - 1)`. -/
theorem pow_le_pr_toward (h0 : 0 < β) (h1 : β < 1 / 2) (y : ℕ → Profile N) (i : ℕ → Fin N) (ℓ : ℕ)
    (v : Profile N) : β ^ ℓ ≤ (signLaw β h0.le h1.le).pr
      fun o : Orientation N ↦ ∀ e ∈ geodesicEdges y i ℓ, o e = toward v e := by
  rw [ProbVec.pr_forall_mem _ _ fun e s ↦ s = toward v e]
  have h4 : ∀ e : Edge N, (signLaw β h0.le h1.le).mass (fun s ↦ s = toward v e) = β := fun e ↦
    mass_out h0.le h1.le _
  rw [prod_congr rfl fun e _ ↦ h4 e, prod_const]
  exact pow_le_pow_of_le_one h0.le (by linarith) (card_image_le.trans_eq (card_range _))

/-- The first step in the proof of Lemma 3.6: the conditional probability that the edges of a shortest path are
oriented towards the designated vertex is at least `β ^ (m - 1)`. -/
theorem mul_annealed_arrivesAt_le (h0 : 0 < β) (h1 : β < 1 / 2) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hp : IsTransition p c) (hdes : ∀ U, U.Nonempty → des U ∈ U) (k t : ℕ) {x₁ v : Profile N}
    {D₀ : Finset (Profile N)} (hv : v ∈ D₀) {y : ℕ → Profile N} {i : ℕ → Fin N}
    (hy : IsGeodesic y i (m - 1) x₁ v) :
    β ^ (m - 1) * (signLaw β h0.le h1.le).annealed (ArrivesAt p m des k t x₁ D₀) ≤
      (signLaw β h0.le h1.le).annealed fun (o : Orientation N) (χ : Clocks N) ↦
        ArrivesAt p m des k t x₁ D₀ o χ ∧ ∀ e ∈ geodesicEdges y i (m - 1), o e = toward v e := by
  refine ProbVec.mul_annealed_le _ (measurableSet_arrivesAt hN hp k t x₁ D₀)
    (fun o ↦ (measurableSet_arrivesAt hN hp k t x₁ D₀ o).inter (MeasurableSet.const _)) fun χ ↦ ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pr_toward h0 h1 y i (m - 1) v) (ProbVec.pr_nonneg _ _)).trans
    ((signLaw β h0.le h1.le).pr_mul_pr_le (geodesicEdges y i (m - 1)) (toward v)
      (p := fun o ↦ ArrivesAt p m des k t x₁ D₀ o χ) fun o ho ↦ ?_)
  obtain ⟨ho1, rfl, rfl⟩ := ho
  obtain ⟨h3, h4, h5⟩ := arrivesGood_reorient hN hm hp hdes ho1 hy hv
  exact ⟨h4, h5, h3⟩

/-- The second step in the proof of Lemma 3.6: the process follows a path of oriented edges with a probability of at
least `min c (1 / N) ^ (m - 1)`. -/
theorem mul_annealed_arrivesAt_le' (h0 : 0 < β) (h1 : β < 1 / 2) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hp : IsTransition p c) (hc : 0 < c) (k t : ℕ) {x₁ v : Profile N} {D₀ : Finset (Profile N)} (hv : v ∈ D₀)
    {y : ℕ → Profile N} {i : ℕ → Fin N} (hy : IsGeodesic y i (m - 1) x₁ v) :
    min c (N : ℝ)⁻¹ ^ (m - 1) * (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦
        ArrivesAt p m des k t x₁ D₀ o χ ∧ ∀ e ∈ geodesicEdges y i (m - 1), o e = toward v e) ≤
      (signLaw β h0.le h1.le).annealed fun (o : Orientation N) (χ : Clocks N) ↦
        ArrivesAt p m des k t x₁ D₀ o χ ∧ Hits m D₀ (walk p o D₀ χ) t := by
  have hε : 0 ≤ min c (N : ℝ)⁻¹ := le_min hc.le (by positivity)
  rw [ProbVec.annealed, ← ProbVec.ex_const_mul]
  refine ProbVec.ex_mono _ fun o ↦ ?_
  by_cases ho : ∀ e ∈ geodesicEdges y i (m - 1), o e = toward v e
  · have h2 := clocksLaw_follow (D := D₀) (isStochastic_row hN hp o) (t := t)
      (𝒜 := fun z ↦ (ArrivesGood m D₀ o k t (fun r ↦ (z r).1) ∧ (z t).1 = x₁ ∧ designated m des o = D₀) ∧
        ∀ e ∈ geodesicEdges y i (m - 1), o e = toward v e)
      (fun z z' hz h ↦ ⟨⟨h.1.1.congr fun r hr ↦ by rw [hz r hr], hz t le_rfl ▸ h.1.2.1, h.1.2.2⟩, h.2⟩)
      hε y (fun z hz ↦ hz.1.2.1.trans hy.zero.symm) (m - 1) fun j hj b ↦ le_row_of_arc hp (by
        rw [hy.succ j hj, arc_flip_iff, Out, ho _ (mem_image_of_mem _ (mem_range.2 hj))]
        exact out_toward_iff.2 (hy.ne j hj)) b
    refine h2.trans (measureReal_mono fun χ hχ ↦ ?_)
    obtain ⟨⟨hχ1, -⟩, hχ2⟩ := hχ
    have hχ3 : ArrivesAt p m des k t x₁ D₀ o χ := hχ1
    refine ⟨hχ3, ?_⟩
    have h5 : walk p o D₀ χ (t + (m - 1)) = v := (hχ2 (m - 1) le_rfl).trans hy.last
    have h6 : v ∈ comp m D₀ x₁ := by
      have := hy.mem_comp hv le_rfl
      rwa [hy.last] at this
    rw [Hits, h5, mem_inter, hχ3.1.2.1.1.clusterOf_eq hm hχ3.1.1.mem, hχ3.2.1]
    exact ⟨hv, h6⟩
  · have h7 : {χ : Clocks N | ArrivesAt p m des k t x₁ D₀ o χ ∧
        ∀ e ∈ geodesicEdges y i (m - 1), o e = toward v e} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun χ hχ ↦ ho hχ.2
    rw [h7, measureReal_empty, mul_zero]
    exact measureReal_nonneg

/-- If the event `ArrivesAt` occurs, then there is a path of length `m - 1` from `x₁` to the closest designated
vertex. -/
theorem ArrivesAt.exists_isGeodesic (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : IsTransition p c)
    (hdes : ∀ U, U.Nonempty → des U ∈ U) {k t : ℕ} {x₁ : Profile N} {D₀ : Finset (Profile N)} {o : Orientation N}
    {χ : Clocks N} (h : ArrivesAt p m des k t x₁ D₀ o χ) :
    ∃ y i, ∃ v ∈ D₀, IsGeodesic y i (m - 1) x₁ v := by
  obtain ⟨h3, rfl, rfl⟩ := h
  obtain ⟨d, hd, hxd⟩ := mem_nearSet.1 h3.1.mem
  have h4 := h3.1.le_hammingDist hm (fun r hr ↦ hr.1.1) h3.2.2
    (walk_adj hN hp (fun v hv ↦ hv.mem_designated hdes hm) χ) hd
  obtain ⟨y, i, hy⟩ := RandomGames.exists_isGeodesic hN (walk p o (designated m des o) χ t) d
  rw [le_antisymm hxd h4] at hy
  exact ⟨y, i, d, hd, hy⟩

/-- The estimate of Lemma 3.6 for given values of `S_{k+1}`, of `X̃_{S_{k+1}}` and of the set `𝒟`. -/
theorem mul_annealed_arrivesAt_le_hits (h0 : 0 < β) (h1 : β < 1 / 2) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hp : IsTransition p c) (hc : 0 < c) (hdes : ∀ U, U.Nonempty → des U ∈ U) (k t : ℕ) (x₁ : Profile N)
    (D₀ : Finset (Profile N)) :
    (β * min c (N : ℝ)⁻¹) ^ (m - 1) * (signLaw β h0.le h1.le).annealed (ArrivesAt p m des k t x₁ D₀) ≤
      (signLaw β h0.le h1.le).annealed fun (o : Orientation N) (χ : Clocks N) ↦
        ArrivesAt p m des k t x₁ D₀ o χ ∧ Hits m D₀ (walk p o D₀ χ) t := by
  have hε : 0 ≤ min c (N : ℝ)⁻¹ := le_min hc.le (by positivity)
  by_cases hgeo : ∃ y i, ∃ v ∈ D₀, IsGeodesic y i (m - 1) x₁ v
  · obtain ⟨y, i, v, hv, hy⟩ := hgeo
    calc (β * min c (N : ℝ)⁻¹) ^ (m - 1) * (signLaw β h0.le h1.le).annealed (ArrivesAt p m des k t x₁ D₀)
        = min c (N : ℝ)⁻¹ ^ (m - 1) *
            (β ^ (m - 1) * (signLaw β h0.le h1.le).annealed (ArrivesAt p m des k t x₁ D₀)) := by
          rw [mul_pow]
          ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_annealed_arrivesAt_le h0 h1 hN hm hp hdes k t hv hy)
          (pow_nonneg hε _)).trans (mul_annealed_arrivesAt_le' h0 h1 hN hm hp hc k t hv hy)
  · have h2 : (signLaw β h0.le h1.le).annealed (ArrivesAt p m des k t x₁ D₀) = 0 := by
      refine le_antisymm ((ProbVec.annealed_mono _ (B := fun _ _ ↦ False) fun o χ h ↦
        hgeo (h.exists_isGeodesic hN hm hp hdes)).trans_eq ?_) (ProbVec.annealed_nonneg _ _)
      rw [ProbVec.annealed_env, ProbVec.pr_false]
    rw [h2, mul_zero]
    exact ProbVec.annealed_nonneg _ _

/-- **Lemma 3.6.** The conditional probability that the process hits a designated vertex after exactly `m - 1` steps in
the cluster number `k + 1`, given that `0 ∉ Π_N`, that this cluster is good and contains only PNEs, and that this did not
happen in the first `k` clusters, is at least `(β min (c, 1 / N)) ^ (m - 1)`. -/
theorem mul_annealed_arrivesGood_le (h0 : 0 < β) (h1 : β < 1 / 2) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hp : IsTransition p c) (hc : 0 < c) (hdes : ∀ U, U.Nonempty → des U ∈ U) (k : ℕ) :
    (β * min c (N : ℝ)⁻¹) ^ (m - 1) * (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦
      ∃ t, ArrivesGood m (designated m des o) o k t (walk p o (designated m des o) χ)) ≤
    (signLaw β h0.le h1.le).annealed fun (o : Orientation N) (χ : Clocks N) ↦
      ∃ t, ArrivesGood m (designated m des o) o k t (walk p o (designated m des o) χ) ∧
        Hits m (designated m des o) (walk p o (designated m des o) χ) t := by
  -- the value of `(S_{k+1}, X̃_{S_{k+1}}, 𝒟)` is unique
  have huniq : ∀ (a b : ℕ × Profile N × Finset (Profile N)) (o : Orientation N) (χ : Clocks N),
      ArrivesAt p m des k a.1 a.2.1 a.2.2 o χ → ArrivesAt p m des k b.1 b.2.1 b.2.2 o χ → a = b := by
    rintro ⟨t, x₁, D₀⟩ ⟨t', x₁', D₀'⟩ o χ ⟨h2, h3, h4⟩ ⟨h2', h3', h4'⟩
    simp only at h2 h3 h4 h2' h3' h4'
    obtain rfl := h4.symm.trans h4'
    obtain rfl := h2.1.unique h2'.1
    rw [← h3, ← h3']
  have h2 := (signLaw β h0.le h1.le).mul_annealed_exists_le
    (A := fun (a : ℕ × Profile N × Finset (Profile N)) (o : Orientation N) (χ : Clocks N) ↦
      ArrivesAt p m des k a.1 a.2.1 a.2.2 o χ)
    (B := fun (a : ℕ × Profile N × Finset (Profile N)) (o : Orientation N) (χ : Clocks N) ↦
      ArrivesAt p m des k a.1 a.2.1 a.2.2 o χ ∧ Hits m a.2.2 (walk p o a.2.2 χ) a.1)
    (fun a o ↦ measurableSet_arrivesAt hN hp k a.1 a.2.1 a.2.2 o) huniq (fun a o ↦ ?_)
    (fun a b o χ h h' ↦ huniq a b o χ h.1 h'.1) fun a ↦
      mul_annealed_arrivesAt_le_hits h0 h1 hN hm hp hc hdes k a.1 a.2.1 a.2.2
  · refine le_trans (le_of_eq ?_) (h2.trans (ProbVec.annealed_mono _ ?_))
    · congr 1
      refine ProbVec.annealed_congr _ fun o χ ↦ ⟨?_, ?_⟩
      · rintro ⟨t, ht⟩
        exact ⟨(t, walk p o (designated m des o) χ t, designated m des o), ht, rfl, rfl⟩
      · rintro ⟨⟨t, x₁, D₀⟩, ht, -, rfl⟩
        exact ⟨t, ht⟩
    · rintro o χ ⟨⟨t, x₁, D₀⟩, ⟨ht, -, rfl⟩, hhit⟩
      exact ⟨t, ht, hhit⟩
  · refine measurableSet_walk hN hp o a.2.2 (a.1 + (m - 1)) (𝒜 := fun x ↦ (ArrivesGood m a.2.2 o k a.1 x ∧
      x a.1 = a.2.1 ∧ designated m des o = a.2.2) ∧ Hits m a.2.2 x a.1) fun x x' hx h ↦ ?_
    refine ⟨⟨h.1.1.congr fun r hr ↦ hx r (by omega), hx a.1 (by omega) ▸ h.1.2.1, h.1.2.2⟩, ?_⟩
    rw [Hits, ← hx _ le_rfl, ← hx a.1 (by omega)]
    exact h.2

theorem measurableSet_exists_hits (hN : 1 ≤ N) (hp : IsTransition p c) (k : ℕ) (o : Orientation N)
    (D : Finset (Profile N)) :
    MeasurableSet {χ : Clocks N | ∃ t, ArrivesGood m D o k t (walk p o D χ) ∧ Hits m D (walk p o D χ) t} := by
  have h1 : {χ : Clocks N | ∃ t, ArrivesGood m D o k t (walk p o D χ) ∧ Hits m D (walk p o D χ) t} =
      ⋃ t, {χ | ArrivesGood m D o k t (walk p o D χ) ∧ Hits m D (walk p o D χ) t} := by
    ext χ
    simp
  rw [h1]
  refine MeasurableSet.iUnion fun t ↦ measurableSet_walk hN hp o D (t + (m - 1))
    (𝒜 := fun x ↦ ArrivesGood m D o k t x ∧ Hits m D x t) fun x x' hx h ↦ ?_
  refine ⟨h.1.congr fun r hr ↦ hx r (by omega), ?_⟩
  rw [Hits, ← hx _ le_rfl, ← hx t (by omega)]
  exact h.2

/-- The recursion for the probabilities of the events `𝓖_k`. -/
theorem annealed_goodMiss_succ_le (h0 : 0 < β) (h1 : β < 1 / 2) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hp : IsTransition p c) (hc : 0 < c) (hdes : ∀ U, U.Nonempty → des U ∈ U) (k : ℕ)
    (hκ : (β * min c (N : ℝ)⁻¹) ^ (m - 1) ≤ 1) :
    (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦
      Discovers m (designated m des o) (walk p o (designated m des o) χ)
        (GoodMiss m (designated m des o) o (walk p o (designated m des o) χ)) (k + 1) ∧
        Profile.zero ∉ nearSet m (designated m des o)) ≤
    (1 - (β * min c (N : ℝ)⁻¹) ^ (m - 1)) * (signLaw β h0.le h1.le).annealed
      fun (o : Orientation N) (χ : Clocks N) ↦
        Discovers m (designated m des o) (walk p o (designated m des o) χ)
          (GoodMiss m (designated m des o) o (walk p o (designated m des o) χ)) k ∧
          Profile.zero ∉ nearSet m (designated m des o) := by
  have h2 := mul_annealed_arrivesGood_le h0 h1 hN hm hp hc hdes k
  have h3 := (signLaw β h0.le h1.le).annealed_split (fun (o : Orientation N) (χ : Clocks N) ↦
    ∃ t, ArrivesGood m (designated m des o) o k t (walk p o (designated m des o) χ))
    (fun (o : Orientation N) (χ : Clocks N) ↦
      ∃ t, ArrivesGood m (designated m des o) o k t (walk p o (designated m des o) χ) ∧
        Hits m (designated m des o) (walk p o (designated m des o) χ) t)
    fun o ↦ measurableSet_exists_hits hN hp k o _
  have h4 := (signLaw β h0.le h1.le).annealed_mono (N := N) (A := fun (o : Orientation N) (χ : Clocks N) ↦
      ∃ t, ArrivesGood m (designated m des o) o k t (walk p o (designated m des o) χ) ∧
        Hits m (designated m des o) (walk p o (designated m des o) χ) t)
    (B := fun (o : Orientation N) (χ : Clocks N) ↦
      (∃ t, ArrivesGood m (designated m des o) o k t (walk p o (designated m des o) χ)) ∧
      ∃ t, ArrivesGood m (designated m des o) o k t (walk p o (designated m des o) χ) ∧
        Hits m (designated m des o) (walk p o (designated m des o) χ) t)
    fun o χ h ↦ ⟨⟨h.choose, h.choose_spec.1⟩, h⟩
  -- the event `𝓖_{k+1}` implies that `Hits` does not occur in the cluster number `k + 1`
  have h5 := (signLaw β h0.le h1.le).annealed_mono (N := N) (A := fun (o : Orientation N) (χ : Clocks N) ↦
      Discovers m (designated m des o) (walk p o (designated m des o) χ)
        (GoodMiss m (designated m des o) o (walk p o (designated m des o) χ)) (k + 1) ∧
        Profile.zero ∉ nearSet m (designated m des o))
    (B := fun (o : Orientation N) (χ : Clocks N) ↦
      (∃ t, ArrivesGood m (designated m des o) o k t (walk p o (designated m des o) χ)) ∧
      ¬∃ t, ArrivesGood m (designated m des o) o k t (walk p o (designated m des o) χ) ∧
        Hits m (designated m des o) (walk p o (designated m des o) χ) t)
    fun o χ h ↦ by
      obtain ⟨t, ht, hQ⟩ := exists_disc_succ_iff.1 h.1
      refine ⟨⟨t, ht.congr (fun _ _ ↦ rfl) fun r _ hr ↦ ⟨hr.1, fun _ ↦ hr.2⟩, hQ.1, h.2⟩, ?_⟩
      rintro ⟨t', ht', hhit⟩
      obtain rfl := ht.unique ht'.1
      exact hQ.2 hhit
  have h6 := (signLaw β h0.le h1.le).annealed_mono (N := N) (A := fun (o : Orientation N) (χ : Clocks N) ↦
      ∃ t, ArrivesGood m (designated m des o) o k t (walk p o (designated m des o) χ))
    (B := fun (o : Orientation N) (χ : Clocks N) ↦
      Discovers m (designated m des o) (walk p o (designated m des o) χ)
        (GoodMiss m (designated m des o) o (walk p o (designated m des o) χ)) k ∧
        Profile.zero ∉ nearSet m (designated m des o))
    fun o χ h ↦ by
      obtain ⟨t, ht⟩ := h
      obtain ⟨s, W, h7, -⟩ := ht.1.goodMiss hm
        (walk_adj hN hp (fun v hv ↦ hv.mem_designated hdes hm) χ)
      exact ⟨⟨s, W, h7⟩, ht.2.2⟩
  have h7 := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 hκ)
  rw [sub_mul, one_mul] at h7 ⊢
  linarith

/-- The probability that the first `k` clusters are good and contain no designated vertices of traps, and that the
process does not hit a designated vertex after exactly `m - 1` steps in one of these clusters. -/
theorem annealed_goodMiss_le (h0 : 0 < β) (h1 : β < 1 / 2) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hp : IsTransition p c) (hc : 0 < c) (hdes : ∀ U, U.Nonempty → des U ∈ U) (k : ℕ) :
    (signLaw β h0.le h1.le).annealed (fun (o : Orientation N) (χ : Clocks N) ↦
      Discovers m (designated m des o) (walk p o (designated m des o) χ)
        (GoodMiss m (designated m des o) o (walk p o (designated m des o) χ)) k ∧
        Profile.zero ∉ nearSet m (designated m des o)) ≤
    (1 - (β * min c (N : ℝ)⁻¹) ^ (m - 1)) ^ k := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 0 ≤ min c (N : ℝ)⁻¹ := le_min hc.le (by positivity)
  have h3 : min c (N : ℝ)⁻¹ ≤ 1 := (min_le_right _ _).trans (inv_le_one_of_one_le₀ hN')
  have hκ : (β * min c (N : ℝ)⁻¹) ^ (m - 1) ≤ 1 :=
    pow_le_one₀ (mul_nonneg h0.le h2) (by nlinarith)
  induction k with
  | zero =>
    rw [pow_zero]
    exact ProbVec.annealed_le_one _ _
  | succ k ih =>
    rw [pow_succ']
    exact (annealed_goodMiss_succ_le h0 h1 hN hm hp hc hdes k hκ).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hκ))

end RandomGames
