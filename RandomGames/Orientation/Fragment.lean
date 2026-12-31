module

public import RandomGames.Orientation.Count
public import RandomGames.Percolation.Coupling

/-! # The lemmas of Section 2

* `expSmall_largestCluster_ne`: Lemma 2.2, the largest component of the percolation `ℬ_N^β` is the set of the
  vertices from which `0` is accessible, with a probability that is exponentially close to one.
* `expSmall_ball_sdiff`: Lemma 2.3, the balls of radius `δ N` contain at most `m_β` vertices outside of the
  sets of the vertices from which `0` is accessible, or that are accessible from `0`.
* `isAbs_fromZero`: the inclusion (2.9).
* `expSmall_isAbs_inter_toZero`: Lemma 2.4, no absorbing set meets the set of the vertices from which `0` is
  accessible.
* `expSmall_isAbs_large`: Lemma 2.5, all absorbing sets have at most `m_β` elements.
-/

@[expose] public section

open Finset Filter
open scoped Classical

namespace RandomGames

variable {N : ℕ} {β : ℝ}

/-- **Lemma 2.2.** With a probability that is exponentially close to one, the set of the vertices from which
`0` is accessible is the only largest component of the percolation `ℬ_N^β`. -/
theorem expSmall_largestCluster_ne (h0 : 0 < β) (h1 : β ≤ 1 / 2) :
    ExpSmall fun N ↦ ((signLaw β h0.le h1).prod (bernoulli β h0.le (by linarith))).pr
      fun z : Edge N → SignType × Bool ↦ ∃ S,
        IsLargestCluster (coupledPercolation (fun e ↦ (z e).1) fun e ↦ (z e).2) S ∧
          S ≠ toZero fun e ↦ (z e).1 := by
  obtain ⟨δ, hδ, h⟩ := expSmall_ball_sdiff_cluster h0 (by linarith) (two_mul_pow_mBeta_lt h0 (by linarith))
  refine (h δ le_rfl).of_le ?_
  filter_upwards [eventually_le_floor hδ 1, eventually_gt_atTop (2 * mBeta β)] with N hN1 hN2
  rw [← pr_coupledPercolation h0.le h1]
  refine ProbVec.pr_mono _ fun z ↦ ?_
  rintro ⟨S, hS, hne⟩
  rw [← cluster_coupledPercolation _ fun e ↦ (z e).2] at hne
  by_contra hcon
  push Not at hcon
  refine hne (eq_cluster_of_isLargest hN2 (fun v ↦ ?_) hS)
  exact (card_le_card (sdiff_subset_sdiff (ball_mono hN1 v) Subset.rfl)).trans (hcon v)

/-- **Lemma 2.3.** There is `δ > 0` such that, with a probability that is exponentially close to one, each ball
of radius `δ N` contains at most `m_β` vertices from which `0` is not accessible, and at most `m_β` vertices
that are not accessible from `0`. -/
theorem expSmall_ball_sdiff (h0 : 0 < β) (h1 : β ≤ 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧
      (ExpSmall fun N ↦ (signLaw β h0.le h1).pr fun o : Orientation N ↦
        ∃ v, mBeta β < #(ball ⌊δ * N⌋₊ v \ toZero o)) ∧
      ExpSmall fun N ↦ (signLaw β h0.le h1).pr fun o : Orientation N ↦
        ∃ v, mBeta β < #(ball ⌊δ * N⌋₊ v \ fromZero o) := by
  have hβ : β < 1 := by linarith
  obtain ⟨δ, hδ, h⟩ := expSmall_ball_sdiff_largestCluster h0 hβ (two_mul_pow_mBeta_lt h0 hβ)
  -- the union bound with Lemma 2.2 for the percolation `ℬ_N^β`
  have h2 : ExpSmall fun N ↦ (signLaw β h0.le h1).pr fun o : Orientation N ↦
      ∃ v, mBeta β < #(ball ⌊δ * N⌋₊ v \ toZero o) := by
    refine (h.add (expSmall_largestCluster_ne h0 h1)).of_le (Eventually.of_forall fun N ↦ ?_)
    rw [← ProbVec.pr_prod_fst (signLaw β h0.le h1) (bernoulli β h0.le (by linarith)),
      ← pr_coupledPercolation h0.le h1]
    refine (ProbVec.pr_mono _ fun z ↦ ?_).trans (ProbVec.pr_or_le _ _ _)
    rintro ⟨v, hv⟩
    obtain ⟨S, hS⟩ := exists_isLargestCluster (coupledPercolation (fun e ↦ (z e).1) fun e ↦ (z e).2)
    by_cases h3 : S = toZero fun e ↦ (z e).1
    · exact .inl ⟨S, hS, v, h3 ▸ hv⟩
    · exact .inr ⟨S, hS, h3⟩
  refine ⟨δ, hδ, h2, h2.of_le (Eventually.of_forall fun N ↦ le_of_eq ?_)⟩
  exact pr_fromZero h0.le h1 fun S ↦ ∃ v, mBeta β < #(ball ⌊δ * N⌋₊ v \ S)

/-- The inclusion (2.9): if an absorbing set meets the set of the vertices from which `0` is accessible, then
the set of the vertices that are accessible from `0` is absorbing. -/
theorem isAbs_fromZero {o : Orientation N} {U : Finset (Profile N)} (hU : IsAbs o U)
    (h : (U ∩ toZero o).Nonempty) : IsAbs o (fromZero o) := by
  obtain ⟨x, hx⟩ := h
  rw [mem_inter, mem_toZero] at hx
  have h2 : Profile.zero ∈ U := (hU.mem_iff hx.1).2 hx.2
  have h3 : fromZero o = U := by
    ext v
    rw [mem_fromZero, hU.mem_iff h2]
  rwa [h3]

/-- If the set of the vertices that are accessible from `0` is absorbing and if `v` is a good PNE, then the
neighbours of `v` from which `v` is accessible do not belong to this set. -/
theorem lt_card_of_isGoodPNE {o : Orientation N} {m : ℕ} {v : Profile N} (hv : IsGoodPNE m o v)
    (h : IsAbs o (fromZero o)) : m < #(ball 1 v \ fromZero o) := by
  refine lt_of_lt_of_le (Nat.lt_of_succ_le hv.2) ?_
  refine card_le_card_of_injOn (fun i ↦ v.flip i) (fun i hi ↦ ?_) fun i _ j _ h ↦ v.flip_injective h
  have hi' : Out o (v.flip i) i := by simpa using hi
  have harc : Arc o (v.flip i) v := by simpa using arc_flip_iff.2 hi'
  rw [mem_coe, Finset.mem_sdiff, mem_ball, hammingDist_comm, hammingDist_flip_self]
  refine ⟨le_rfl, fun hc ↦ ?_⟩
  have h2 : v ∈ fromZero o := h.mem_of_arc hc harc
  rw [h.eq_singleton h2 hv.1, mem_singleton] at hc
  exact v.flip_ne i hc

/-- **Lemma 2.4.** With a probability that is exponentially close to one, no absorbing set contains a vertex
from which `0` is accessible. -/
theorem expSmall_isAbs_inter_toZero (h0 : 0 < β) (h1 : β < 1 / 2) :
    ExpSmall fun N ↦ (signLaw β h0.le h1.le).pr fun o : Orientation N ↦
      ∃ U, IsAbs o U ∧ (U ∩ toZero o).Nonempty := by
  obtain ⟨δ, hδ, -, h3⟩ := expSmall_ball_sdiff h0 h1.le
  refine ((expSmall_no_good_pne h0 h1 (mBeta β)).add h3).of_le ?_
  filter_upwards [eventually_le_floor hδ 1] with N hN
  refine (ProbVec.pr_mono _ fun o ↦ ?_).trans (ProbVec.pr_or_le _ _ _)
  rintro ⟨U, hU, hUn⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨v, hv⟩, h4⟩ := hcon
  have h5 := lt_card_of_isGoodPNE hv (isAbs_fromZero hU hUn)
  have h6 := card_le_card (sdiff_subset_sdiff (ball_mono hN v) (Subset.refl (fromZero o)))
  exact absurd (h4 v) (by omega)

/-- An absorbing set contains at least `min (r + 1) #U` vertices of the ball of radius `r` around each of its
vertices, since it is connected. -/
theorem IsAbs.le_card_ball_inter {o : Orientation N} {U : Finset (Profile N)} (hU : IsAbs o U)
    {v : Profile N} (hv : v ∈ U) (r : ℕ) : min (r + 1) #U ≤ #(ball r v ∩ U) := by
  induction r with
  | zero =>
    refine (min_le_left _ _).trans (card_pos.2 ⟨v, mem_inter.2 ⟨by simp, hv⟩⟩)
  | succ r ih =>
    by_cases hsub : U ⊆ ball r v
    · have : ball (r + 1) v ∩ U = U := inter_eq_right.2 (hsub.trans (ball_mono (by omega) v))
      rw [this]
      exact min_le_right _ _
    · obtain ⟨w, hw, hwr⟩ := not_subset.1 hsub
      -- the oriented path from `v` to `w` leaves the ball
      obtain ⟨a, b, ha, har, hab, hbr⟩ : ∃ a b, a ∈ U ∧ a ∈ ball r v ∧ Arc o a b ∧ b ∉ ball r v := by
        by_contra hcon
        push Not at hcon
        apply hwr
        have hacc := (hU.mem_iff hv).1 hw
        clear hw hwr
        induction hacc with
        | refl => simp
        | @tail b c hb hbc ih' => exact hcon b c ((hU.mem_iff hv).2 hb) ih' hbc
      have hb : b ∈ ball (r + 1) v := by
        rw [mem_ball] at har ⊢
        exact (hab.adj.hammingDist_le v).trans (by omega)
      have h2 : insert b (ball r v ∩ U) ⊆ ball (r + 1) v ∩ U := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_inter.2 ⟨hb, hU.mem_of_arc ha hab⟩
        · exact mem_inter.2 ⟨ball_mono (by omega) v (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩
      have h3 := card_le_card h2
      rw [card_insert_of_notMem fun h ↦ hbr (mem_inter.1 h).1] at h3
      omega

/-- **Lemma 2.5.** With a probability that is exponentially close to one, each absorbing set has at most `m_β`
elements. -/
theorem expSmall_isAbs_large (h0 : 0 < β) (h1 : β < 1 / 2) :
    ExpSmall fun N ↦ (signLaw β h0.le h1.le).pr fun o : Orientation N ↦ ∃ U, IsAbs o U ∧ mBeta β < #U := by
  obtain ⟨δ, hδ, h3, -⟩ := expSmall_ball_sdiff h0 h1.le
  refine ((expSmall_isAbs_inter_toZero h0 h1).add h3).of_le ?_
  filter_upwards [eventually_le_floor hδ (mBeta β)] with N hN
  refine (ProbVec.pr_mono _ fun o ↦ ?_).trans (ProbVec.pr_or_le _ _ _)
  rintro ⟨U, hU, hm⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h4, h5⟩ := hcon
  obtain ⟨v, hv⟩ := hU.nonempty
  have h6 := hU.le_card_ball_inter hv (mBeta β)
  have h7 : ball (mBeta β) v ∩ U ⊆ ball ⌊δ * N⌋₊ v \ toZero o := by
    intro x hx
    rw [mem_inter] at hx
    refine Finset.mem_sdiff.2 ⟨ball_mono hN v hx.1, fun hx' ↦ ?_⟩
    have := h4 U hU
    exact notMem_empty x (this ▸ mem_inter.2 ⟨hx.2, hx'⟩)
  have h8 := card_le_card h7
  have h9 := h5 v
  omega

end RandomGames
