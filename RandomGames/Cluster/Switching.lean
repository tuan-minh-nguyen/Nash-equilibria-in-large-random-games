module

public import RandomGames.Cluster.Designated

/-! # Traps are much rarer than equilibria

This file contains the comparison behind Lemma 3.4. Let `T` be a set with at least four and at most `m`
elements and let `d ∈ T` be its designated vertex. We compare the event that `T` is a trap with the event that
`d` is a PNE.

For a given outcome `o` with the trap `T` we resample the orientations of the edges that are incident to `T`.
The orientations of the edges in `keptEdges m T d o` are kept: these are the edges inside of `T` that lead
towards `d`, and the edges between `T` and the neighbours with few outgoing edges. If no edge is oriented away
from `d` after the resampling, then `d` is a PNE and *the set of the designated vertices has not changed*
(`designated_piecewise`). Only a bounded number of edges is kept. Therefore the event that `T` is a trap is less
likely by a factor of the order `(1 - β) ^ (3 N)`, since at least four vertices of a trap have no edges that are
oriented out of the trap (`pr_isTrap_le`).
-/

@[expose] public section

open Finset Filter
open scoped Classical

namespace RandomGames

variable {N : ℕ} {β : ℝ} {m : ℕ} {des : Finset (Profile N) → Profile N}

/-- The edges at `T` whose orientations are kept. -/
noncomputable def keptEdges (m : ℕ) (T : Finset (Profile N)) (d : Profile N) (o : Orientation N) :
    Finset (Edge N) :=
  univ.filter fun e ↦ ∃ x ∈ T, ∃ i, e = edge x i ∧
    ((x ≠ d ∧ x.flip i ∈ T ∧ Out o x i) ∨ (x.flip i ∉ T ∧ outDeg o (x.flip i) ≤ 2 * m))

theorem card_keptEdges_le {T : Finset (Profile N)} (hTm : #T ≤ m) (d : Profile N) {o : Orientation N}
    (ho : Uncrowded m o) : #(keptEdges m T d o) ≤ 2 * m ^ 2 := by
  let J : Profile N → Finset (Fin N) := fun x ↦
    (univ.filter fun i ↦ x.flip i ∈ T) ∪ univ.filter fun i ↦ outDeg o (x.flip i) ≤ 2 * m
  have h1 : keptEdges m T d o ⊆ T.biUnion fun x ↦ (J x).image (edge x) := by
    intro e he
    obtain ⟨x, hx, i, rfl, h⟩ := (mem_filter.1 he).2
    refine mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ (mem_union.2 ?_)⟩
    rcases h with h | h
    · exact .inl (mem_filter.2 ⟨mem_univ i, h.2.1⟩)
    · exact .inr (mem_filter.2 ⟨mem_univ i, h.2⟩)
  calc #(keptEdges m T d o) ≤ ∑ x ∈ T, #((J x).image (edge x)) := (card_le_card h1).trans card_biUnion_le
    _ ≤ ∑ _x ∈ T, 2 * m := by
        refine sum_le_sum fun x _ ↦ card_image_le.trans ((card_union_le _ _).trans ?_)
        have h2 := card_flip_mem_le T x
        have h3 := ho x
        omega
    _ = #T * (2 * m) := by rw [sum_const, smul_eq_mul]
    _ ≤ m * (2 * m) := Nat.mul_le_mul_right _ hTm
    _ = 2 * m ^ 2 := by ring

/-- No kept edge is oriented away from `d`. -/
theorem not_out_of_mem_keptEdges {T : Finset (Profile N)} {d : Profile N} {o : Orientation N}
    (hT : IsTrap o T) (hd : d ∈ T) {i : Fin N} (h : edge d i ∈ keptEdges m T d o) : ¬Out o d i := by
  obtain ⟨x, hx, j, hxj, h⟩ := (mem_filter.1 h).2
  obtain ⟨rfl, hxd | hxd⟩ := edge_eq_iff.1 hxj
  · rcases h with h | h
    · exact absurd hxd h.1
    · rw [hxd] at h
      exact fun ho ↦ h.1 (hT.isAbs.mem_of_arc hd (arc_flip_iff.2 ho))
  · rcases h with h | h
    · intro ho
      rw [hxd] at h
      exact ho.not_flip h.2.2
    · rw [hxd, Profile.flip_flip] at h
      exact absurd hd h.1

/-- The conditions on the resampled orientations: the kept edges have the same orientation as in `o`, and no
edge is oriented away from `d`. -/
def ResampleCond (m : ℕ) (T : Finset (Profile N)) (d : Profile N) (o : Orientation N) (e : Edge N)
    (s : SignType) : Prop :=
  (e ∈ keptEdges m T d o → s = o e) ∧ (e ∈ univ.image (edge d) → ¬s = sgn (d e.1.2))

section Resample

variable {T : Finset (Profile N)} {d : Profile N} {o y : Orientation N}

theorem piecewise_of_notMem {x : Profile N} {i : Fin N} (h1 : x ∉ T) (h2 : x.flip i ∉ T) :
    (edgesAt T).piecewise y o (edge x i) = o (edge x i) :=
  piecewise_eq_of_notMem _ _ _ fun h ↦ (edge_mem_edgesAt.1 h).elim h1 h2

theorem piecewise_of_mem {x : Profile N} {i : Fin N} (h : x ∈ T ∨ x.flip i ∈ T) :
    (edgesAt T).piecewise y o (edge x i) = y (edge x i) :=
  piecewise_eq_of_mem _ _ _ (edge_mem_edgesAt.2 h)

variable (hy : ∀ e ∈ keptEdges m T d o ∪ univ.image (edge d), ResampleCond m T d o e (y e))

include hy

/-- After the resampling `d` is a PNE. -/
theorem isPNE_piecewise (hd : d ∈ T) : IsPNE ((edgesAt T).piecewise y o) d := by
  intro i
  rw [Out, piecewise_of_mem (.inl hd)]
  have h := mem_image_of_mem (edge d) (mem_univ i)
  exact (hy _ (mem_union_right _ h)).2 h

/-- After the resampling `d` is accessible from each vertex of `T`. -/
theorem acc_piecewise (hT : IsTrap o T) (hd : d ∈ T) {x : Profile N} (hx : x ∈ T) :
    Acc ((edgesAt T).piecewise y o) x d := by
  have h := hT.strongly_connected x hx d hd
  clear hx
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _ _
  | @head a b hab _ ih =>
    by_cases had : a = d
    · rw [had]; exact .refl _ _
    · obtain ⟨⟨i, rfl, hi⟩, ha, hb⟩ := hab
      refine Acc.trans (Arc.acc (arc_flip_iff.2 ?_)) ih
      have h1 : edge a i ∈ keptEdges m T d o :=
        mem_filter.2 ⟨mem_univ _, a, ha, i, rfl, .inl ⟨had, hb, hi⟩⟩
      rw [Out, piecewise_of_mem (.inl ha), (hy _ (mem_union_left _ h1)).1 h1]
      exact hi

/-- The outgoing edges of a vertex outside of `T` that has few outgoing edges are not changed. -/
theorem out_piecewise_iff {z : Profile N} (hz : z ∉ T) (hdeg : outDeg o z ≤ 2 * m) (i : Fin N) :
    Out ((edgesAt T).piecewise y o) z i ↔ Out o z i := by
  by_cases hi : z.flip i ∈ T
  · have h1 : edge z i ∈ keptEdges m T d o := by
      refine mem_filter.2 ⟨mem_univ _, z.flip i, hi, i, by simp, .inr ?_⟩
      rw [Profile.flip_flip]
      exact ⟨hz, hdeg⟩
    rw [Out, Out, piecewise_of_mem (.inr hi), (hy _ (mem_union_left _ h1)).1 h1]
  · rw [Out, Out, piecewise_of_notMem hz hi]

/-- The resampling does not change the set of the designated vertices. -/
theorem designated_piecewise (hdes : ∀ U, U.Nonempty → des U ∈ U) (hT : IsTrap o T) (hTm : #T ≤ m)
    (hdT : des T = d) : designated m des ((edgesAt T).piecewise y o) = designated m des o := by
  have hd : d ∈ T := hdT ▸ hdes T hT.nonempty
  have hm : 1 ≤ m := by have := hT.four_le_card; omega
  have hpne := isPNE_piecewise hy hd
  ext v
  rw [mem_designated, mem_designated]
  constructor
  · rintro ⟨U, hU, hUm, rfl⟩
    by_cases hUT : ∃ x ∈ U, x ∈ T
    · -- the absorbing set `{d}`
      obtain ⟨x, hxU, hxT⟩ := hUT
      have h1 : d ∈ U := (hU.mem_iff hxU).2 (acc_piecewise hy hT hd hxT)
      refine ⟨T, hT.isAbs, hTm, ?_⟩
      rw [hU.eq_singleton h1 hpne, des_singleton hdes, hdT]
    · push Not at hUT
      refine ⟨U, hU.congr fun z hz i ↦ out_piecewise_iff hy (hUT z hz) ?_ i, hUm, rfl⟩
      -- the vertex `z` has less than `m` edges oriented out of `z` that are not incident to `T`
      have h1 : univ.filter (fun i ↦ Out o z i) ⊆
          (univ.filter fun i ↦ Out ((edgesAt T).piecewise y o) z i) ∪ univ.filter fun i ↦ z.flip i ∈ T := by
        intro i hi
        by_cases hiT : z.flip i ∈ T
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ i, hiT⟩)
        · refine mem_union_left _ (mem_filter.2 ⟨mem_univ i, ?_⟩)
          rw [Out, piecewise_of_notMem (hUT z hz) hiT]
          exact (mem_filter.1 hi).2
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      rw [← outDeg_eq, ← outDeg_eq] at h2
      have h3 := hU.outDeg_lt hz
      have h4 := card_flip_mem_le T z
      omega
  · rintro ⟨U, hU, hUm, rfl⟩
    by_cases hUT : ∃ x ∈ U, x ∈ T
    · obtain ⟨x, hxU, hxT⟩ := hUT
      rw [hU.eq_of_mem hT.isAbs hxU hxT, hdT]
      exact ⟨{d}, hpne.isAbs, by simpa using hm, des_singleton hdes d⟩
    · push Not at hUT
      refine ⟨U, hU.congr fun z hz i ↦ (out_piecewise_iff hy (hUT z hz) ?_ i).symm, hUm, rfl⟩
      have := hU.outDeg_lt hz
      omega

end Resample

/-- A lower bound for the probabilities of the three states of an edge. -/
theorem min_le_signLaw (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (s : SignType) :
    min β (1 - 2 * β) ≤ (signLaw β h0 h1).w s := by
  by_cases hs : s = 0
  · simp [signLaw, hs]
  · simp [signLaw, hs]

/-- The probability that the resampled orientations satisfy the conditions. -/
theorem le_pr_resampleCond (h0 : 0 < β) (h1 : β < 1 / 2) {T : Finset (Profile N)} (hTm : #T ≤ m)
    {d : Profile N} (hd : d ∈ T) {o : Orientation N} (hT : IsTrap o T) (ho : Uncrowded m o) :
    min β (1 - 2 * β) ^ (2 * m ^ 2) * (1 - β) ^ N ≤ (signLaw β h0.le h1.le).pr fun y : Orientation N ↦
      ∀ e ∈ keptEdges m T d o ∪ univ.image (edge d), ResampleCond m T d o e (y e) := by
  have hγ0 : 0 < min β (1 - 2 * β) := lt_min h0 (by linarith)
  have hγ1 : min β (1 - 2 * β) ≤ 1 := (min_le_left _ _).trans (by linarith)
  have hq0 : 0 ≤ 1 - β := by linarith
  set K := keptEdges m T d o
  set I := (univ : Finset (Fin N)).image (edge d)
  have hKm : #K ≤ 2 * m ^ 2 := card_keptEdges_le hTm d ho
  have hI : #I = N := by
    rw [card_image_of_injective _ (edge_injective d), card_univ, Fintype.card_fin]
  rw [ProbVec.pr_forall_mem]
  calc min β (1 - 2 * β) ^ (2 * m ^ 2) * (1 - β) ^ N
      ≤ min β (1 - 2 * β) ^ #K * (1 - β) ^ #I := by
        rw [hI]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hγ0.le hγ1 hKm) (by positivity)
    _ = ∏ e ∈ K ∪ I, (if e ∈ K then min β (1 - 2 * β) else 1) * (if e ∈ I then 1 - β else 1) := by
        rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, inter_eq_right.2 subset_union_left,
          inter_eq_right.2 subset_union_right, prod_const, prod_const]
    _ ≤ _ := by
        refine prod_le_prod (fun e _ ↦ ?_) fun e he ↦ ?_
        · split_ifs <;> positivity
        by_cases heK : e ∈ K
        · -- a kept edge
          have h2 : (signLaw β h0.le h1.le).w (o e) ≤
              (signLaw β h0.le h1.le).mass (ResampleCond m T d o e) := by
            rw [← ProbVec.mass_eq]
            refine ProbVec.mass_mono _ fun s hs ↦ ⟨fun _ ↦ hs, fun heI ↦ ?_⟩
            obtain ⟨i, -, rfl⟩ := mem_image.1 heI
            rw [hs]
            exact not_out_of_mem_keptEdges hT hd heK
          rw [if_pos heK]
          refine le_trans ?_ ((min_le_signLaw h0.le h1.le _).trans h2)
          split_ifs
          · exact mul_le_of_le_one_right hγ0.le (by linarith)
          · rw [mul_one]
        · have heI : e ∈ I := (mem_union.1 he).resolve_left heK
          rw [if_neg heK, if_pos heI, one_mul, ← mass_not_out h0.le h1.le (d e.1.2)]
          exact ProbVec.mass_mono _ fun s hs ↦ ⟨fun h ↦ absurd h heK, fun _ ↦ hs⟩

/-- The factor in the comparison of traps and PNEs. It depends only on `β` and `m`. -/
noncomputable def switchConst (β : ℝ) (m : ℕ) : ℝ :=
  ((1 - β) ^ (4 * m))⁻¹ * (min β (1 - 2 * β) ^ (2 * m ^ 2))⁻¹

theorem switchConst_pos (h0 : 0 < β) (h1 : β < 1 / 2) (m : ℕ) : 0 < switchConst β m := by
  have hγ0 : 0 < min β (1 - 2 * β) := lt_min h0 (by linarith)
  have hq0 : 0 < 1 - β := by linarith
  rw [switchConst]
  positivity

/-- If `T` has at least four and at most `m` elements, then the probability that no edge is oriented out of `T`
is at most `(1 - β) ^ (4 (N - m))`. -/
theorem pr_forall_not_out_le (h0 : 0 < β) (h1 : β < 1 / 2) {T : Finset (Profile N)} (hT4 : 4 ≤ #T)
    (hTm : #T ≤ m) :
    (signLaw β h0.le h1.le).pr (fun y : Orientation N ↦ ∀ x ∈ T, ∀ i, x.flip i ∉ T → ¬Out y x i) ≤
      (1 - β) ^ (4 * (N - m)) := by
  have hq0 : 0 < 1 - β := by linarith
  have hq1 : 1 - β ≤ 1 := by linarith
  let J : Finset (Profile N × Fin N) := (T ×ˢ univ).filter fun z ↦ z.1.flip z.2 ∉ T
  have hJ : Set.InjOn (fun z : Profile N × Fin N ↦ edge z.1 z.2) J := by
    rintro ⟨v, i⟩ hv ⟨w, j⟩ hw h
    rw [mem_coe, mem_filter, mem_product] at hv hw
    obtain ⟨rfl, h | h⟩ := edge_eq_iff.1 h
    · simp only at h
      rw [h]
    · exact absurd (h ▸ hw.1.1) hv.2
  have hcard : 4 * (N - m) ≤ #J := by
    have h2 : #J = ∑ v ∈ T, #(univ.filter fun i ↦ v.flip i ∉ T) := by
      rw [card_filter, sum_product]
      simp only [card_filter]
    rw [h2]
    calc 4 * (N - m) ≤ #T * (N - m) := Nat.mul_le_mul_right _ hT4
      _ = ∑ _v ∈ T, (N - m) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun v _ ↦ ?_
        have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun i ↦ v.flip i ∈ T
        rw [card_univ, Fintype.card_fin] at h3
        have h4 := card_flip_mem_le T v
        omega
  refine (ProbVec.pr_mono _ fun y hy z hz ↦ ?_).trans ((ProbVec.pr_forall_le _ J _ hJ
    (fun z s ↦ ¬s = sgn (z.1 z.2)) fun z _ ↦ mass_not_sgn h0.le h1.le z.1 z.2).trans
      (pow_le_pow_of_le_one hq0.le hq1 hcard))
  rw [mem_filter, mem_product] at hz
  exact hy z.1 hz.1.1 z.2 hz.2

theorem switch_arith (h0 : 0 < β) (h1 : β < 1 / 2) (N m : ℕ) : (1 - β) ^ (4 * (N - m)) ≤
    switchConst β m * (1 - β) ^ (3 * N) * (min β (1 - 2 * β) ^ (2 * m ^ 2) * (1 - β) ^ N) := by
  have hq0 : 0 < 1 - β := by linarith
  have hq1 : 1 - β ≤ 1 := by linarith
  have hγ0 : 0 < min β (1 - 2 * β) := lt_min h0 (by linarith)
  calc (1 - β) ^ (4 * (N - m)) ≤ ((1 - β) ^ (4 * m))⁻¹ * (1 - β) ^ (4 * N) := by
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_of_le_one hq0.le hq1 (by omega)
    _ = _ := by
        have h2 : (1 - β) ^ (4 * N) = (1 - β) ^ (3 * N) * (1 - β) ^ N := by
          rw [← pow_add]
          congr 1
          ring
        have h3 : min β (1 - 2 * β) ^ (2 * m ^ 2) ≠ 0 := by positivity
        rw [h2, switchConst]
        generalize min β (1 - 2 * β) ^ (2 * m ^ 2) = g at h3
        field_simp

/-- **The comparison of traps and PNEs.** Let `T` be a set with at least four and at most `m` elements, and let
`𝓕` be an event that depends only on the set of the designated vertices and on the orientations of the edges
that are not incident to `T`. Then the probability that `𝓕` occurs, that `T` is a trap and that `Uncrowded` holds is
at most `C (1 - β) ^ (3 N)` times the probability of `𝓕`. -/
theorem pr_isTrap_le (h0 : 0 < β) (h1 : β < 1 / 2) (hdes : ∀ U, U.Nonempty → des U ∈ U)
    {T : Finset (Profile N)} (hT4 : 4 ≤ #T) (hTm : #T ≤ m) {𝓕 : Orientation N → Prop}
    (h𝓕 : ∀ o o', 𝓕 o → IsTrap o T → (∀ x i, x ∉ T → x.flip i ∉ T → o' (edge x i) = o (edge x i)) →
      designated m des o' = designated m des o → 𝓕 o') :
    (signLaw β h0.le h1.le).pr (fun o ↦ 𝓕 o ∧ IsTrap o T ∧ Uncrowded m o) ≤
      switchConst β m * (1 - β) ^ (3 * N) * (signLaw β h0.le h1.le).pr 𝓕 := by
  have hC : 0 ≤ switchConst β m * (1 - β) ^ (3 * N) :=
    mul_nonneg (switchConst_pos h0 h1 m).le (pow_nonneg (by linarith) _)
  refine ProbVec.pr_le_of_fiber _ (edgesAt T) hC fun o ho ↦ ?_
  obtain ⟨hF, hT, hU⟩ := ho
  have hd : des T ∈ T := hdes T hT.nonempty
  -- the upper bound for the probability that `T` is a trap after the resampling
  have hup : (signLaw β h0.le h1.le).pr (fun y ↦ 𝓕 ((edgesAt T).piecewise y o) ∧
      IsTrap ((edgesAt T).piecewise y o) T ∧ Uncrowded m ((edgesAt T).piecewise y o)) ≤
      (1 - β) ^ (4 * (N - m)) := by
    refine (ProbVec.pr_mono _ fun y hy x hx i hi hout ↦ ?_).trans (pr_forall_not_out_le h0 h1 hT4 hTm)
    refine hi (hy.2.1.isAbs.mem_of_arc hx (arc_flip_iff.2 ?_))
    rwa [Out, piecewise_of_mem (.inl hx)]
  -- the lower bound for the probability of `𝓕` after the resampling
  have hlow : min β (1 - 2 * β) ^ (2 * m ^ 2) * (1 - β) ^ N ≤
      (signLaw β h0.le h1.le).pr fun y ↦ 𝓕 ((edgesAt T).piecewise y o) := by
    refine (le_pr_resampleCond h0 h1 hTm hd hT hU).trans (ProbVec.pr_mono _ fun y hy ↦ ?_)
    exact h𝓕 o _ hF hT (fun x i hx hi ↦ piecewise_of_notMem hx hi)
      (designated_piecewise hy hdes hT hTm rfl)
  exact hup.trans ((switch_arith h0 h1 N m).trans (mul_le_mul_of_nonneg_left hlow hC))

end RandomGames
