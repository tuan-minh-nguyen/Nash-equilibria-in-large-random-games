module

public import RandomGames.Orientation.Basic

/-! # The number of equilibria

* `expSmall_card_pneSet_le`: with a probability that is exponentially close to one there are more than
  `(1 - ε) (1 + α)^N` pure Nash equilibria, where `1 + α = 2 (1 - β)`. This is a part of Theorem 2 of Amiet,
  Collevecchio, Scarsini and Zhong. The proof is by the second moment method.
* `IsGoodPNE m o v`: the PNE `v` is good, that is, at least `m + 1` edges are oriented towards `v`.
* `expSmall_no_good_pne`: with a probability that is exponentially close to one there is a good PNE. As in the
  proof of Lemma 2.4 we consider the PNEs with an even and with an odd distance from `0` separately.
-/

@[expose] public section

open Finset Filter
open scoped Classical

namespace RandomGames

variable {N : ℕ} {β : ℝ}

/-- The set of the pure Nash equilibria. -/
noncomputable def pneSet (o : Orientation N) : Finset (Profile N) := univ.filter (IsPNE o)

@[simp] theorem mem_pneSet {o : Orientation N} {v : Profile N} : v ∈ pneSet o ↔ IsPNE o v := by
  simp [pneSet]

/-- A vertex is a PNE with probability `(1 - β) ^ N`. -/
theorem pr_isPNE (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (v : Profile N) :
    (signLaw β h0 h1).pr (fun o ↦ IsPNE o v) = (1 - β) ^ N := by
  have h := ProbVec.pr_forall (signLaw β h0 h1) (univ : Finset (Fin N)) (edge v)
    (edge_injective v).injOn fun i s ↦ ¬s = sgn (v i)
  simp only [mem_univ, true_imp_iff, mass_not_out, prod_const, card_univ, Fintype.card_fin] at h
  exact h

/-- The probability that two given vertices are PNEs. -/
theorem pr_isPNE_and (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) {u v : Profile N} (huv : u ≠ v) :
    (signLaw β h0 h1).pr (fun o ↦ IsPNE o u ∧ IsPNE o v) ≤
      if Adj u v then (1 - β) ^ (2 * N - 1) else (1 - β) ^ (2 * N) := by
  let J : Finset (Fin N ⊕ Fin N) := univ.filter fun z ↦ ∀ j, z = .inr j → v ≠ u.flip j
  let φ : Fin N ⊕ Fin N → Edge N := Sum.elim (edge u) (edge v)
  let c : Fin N ⊕ Fin N → SignType → Prop := Sum.elim (fun i s ↦ ¬s = sgn (u i)) fun i s ↦ ¬s = sgn (v i)
  have hinj : Set.InjOn φ J := by
    have key : ∀ i j, Sum.inr j ∈ J → edge u i ≠ edge v j := by
      intro i j hj h
      obtain ⟨rfl, h | h⟩ := edge_eq_iff.1 h
      · exact huv h.symm
      · exact (mem_filter.1 hj).2 i rfl h
    rintro (i | i) hi (j | j) hj h
    · exact congrArg _ (edge_injective u h)
    · exact absurd h (key i j hj)
    · exact absurd h.symm (key j i hi)
    · exact congrArg _ (edge_injective v h)
  have hq0 : 0 ≤ 1 - β := by linarith
  have hq1 : 1 - β ≤ 1 := by linarith
  have h := ProbVec.pr_forall_le (signLaw β h0 h1) J φ hinj c (q := 1 - β) (by
    rintro (i | i) _ <;> exact (mass_not_out h0 h1 _).le)
  refine (ProbVec.pr_mono _ fun o ho z hz ↦ ?_).trans (h.trans ?_)
  · rcases z with i | i
    · exact ho.1 i
    · exact ho.2 i
  · have hcard : #J + #(univ.filter fun j ↦ v = u.flip j) = 2 * N := by
      have h2 : #(univ.filter fun j ↦ v = u.flip j) =
          #(univ.filter fun z : Fin N ⊕ Fin N ↦ ¬∀ j, z = .inr j → v ≠ u.flip j) := by
        refine card_bij (fun j _ ↦ .inr j) (fun j hj ↦ ?_) (fun i _ j _ h ↦ Sum.inr_injective h) fun z hz ↦ ?_
        · have := (mem_filter.1 hj).2
          simp [this]
        · have h3 := (mem_filter.1 hz).2
          push Not at h3
          obtain ⟨j, rfl, hj⟩ := h3
          exact ⟨j, by simp [hj], rfl⟩
      rw [h2, card_filter_add_card_filter_not, card_univ, Fintype.card_sum, Fintype.card_fin]
      ring
    split_ifs with ha
    · obtain ⟨a, ha⟩ := ha
      have h3 : #(univ.filter fun j ↦ v = u.flip j) ≤ 1 := by
        refine card_le_one.2 fun i hi j hj ↦ ?_
        rw [mem_filter] at hi hj
        exact u.flip_injective (hi.2.symm.trans hj.2)
      exact pow_le_pow_of_le_one hq0 hq1 (by omega)
    · have h3 : #(univ.filter fun j ↦ v = u.flip j) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun j _ hj ↦ ha ⟨j, hj⟩
      exact pow_le_pow_of_le_one hq0 hq1 (by omega)

theorem card_pneSet_eq (o : Orientation N) : (#(pneSet o) : ℝ) = ∑ v, ind (IsPNE o v) := by
  rw [pneSet, card_filter]
  push_cast
  rfl

/-- The expected number of PNEs. -/
theorem ex_card_pneSet (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) :
    (signLaw β h0 h1).ex (fun o : Orientation N ↦ (#(pneSet o) : ℝ)) = (2 * (1 - β)) ^ N := by
  simp only [card_pneSet_eq]
  rw [ProbVec.ex_sum]
  have : ∀ v : Profile N, (signLaw β h0 h1).ex (fun o ↦ ind (IsPNE o v)) = (1 - β) ^ N := pr_isPNE h0 h1
  simp only [this, sum_const, card_univ, card_profile, nsmul_eq_mul, mul_pow]
  push_cast
  ring

/-- The second moment of the number of PNEs. -/
theorem ex_card_pneSet_sq_le (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) :
    (signLaw β h0 h1).ex (fun o : Orientation N ↦ (#(pneSet o) : ℝ) ^ 2) ≤
      (2 * (1 - β)) ^ N + 2 ^ N * N * (1 - β) ^ (2 * N - 1) + ((2 * (1 - β)) ^ N) ^ 2 := by
  have hq0 : 0 ≤ 1 - β := by linarith
  have h2 : ∀ o : Orientation N, (#(pneSet o) : ℝ) ^ 2 = ∑ u, ∑ v, ind (IsPNE o u ∧ IsPNE o v) := by
    intro o
    rw [card_pneSet_eq, sq, sum_mul_sum]
    simp only [ind_and]
  simp only [h2]
  rw [ProbVec.ex_sum]
  have h3 : ∀ u : Profile N, (signLaw β h0 h1).ex (fun o ↦ ∑ v, ind (IsPNE o u ∧ IsPNE o v)) ≤
      (1 - β) ^ N + N * (1 - β) ^ (2 * N - 1) + 2 ^ N * (1 - β) ^ (2 * N) := by
    intro u
    rw [ProbVec.ex_sum]
    calc ∑ v, (signLaw β h0 h1).ex (fun o ↦ ind (IsPNE o u ∧ IsPNE o v))
        ≤ ∑ v, ((if v = u then (1 - β) ^ N else 0) + (if Adj u v then (1 - β) ^ (2 * N - 1) else 0) +
            (1 - β) ^ (2 * N)) := by
          refine sum_le_sum fun v _ ↦ ?_
          have hp : 0 ≤ (1 - β) ^ (2 * N) := by positivity
          by_cases huv : v = u
          · subst huv
            have h4 : (signLaw β h0 h1).ex (fun o ↦ ind (IsPNE o v ∧ IsPNE o v)) = (1 - β) ^ N := by
              simp only [and_self]
              exact pr_isPNE h0 h1 v
            rw [h4, if_pos rfl]
            have : 0 ≤ (if Adj v v then (1 - β) ^ (2 * N - 1) else 0) := by split_ifs <;> positivity
            linarith
          · refine (pr_isPNE_and h0 h1 (Ne.symm huv)).trans ?_
            rw [if_neg huv, zero_add]
            split_ifs
            · linarith
            · linarith
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ u, if_pos (mem_univ u), ← sum_filter,
            sum_const, sum_const, card_univ, card_profile]
          have h5 : #(univ.filter fun v ↦ Adj u v) = N := by
            have : univ.filter (fun v ↦ Adj u v) = univ.image fun i ↦ u.flip i := by
              ext v
              rw [mem_filter, mem_image]
              exact ⟨fun ⟨_, i, hi⟩ ↦ ⟨i, mem_univ i, hi.symm⟩, fun ⟨i, _, hi⟩ ↦ ⟨mem_univ v, i, hi.symm⟩⟩
            rw [this, card_image_of_injective _ u.flip_injective, card_univ, Fintype.card_fin]
          rw [h5]
          simp only [nsmul_eq_mul]
          push_cast
          ring
  refine (sum_le_sum fun u _ ↦ h3 u).trans_eq ?_
  rw [sum_const, card_univ, card_profile, nsmul_eq_mul]
  push_cast
  rw [mul_pow]
  ring

/-- There are more than `(1 - ε) (1 + α)^N` PNEs, with a probability that is exponentially close to one. -/
theorem expSmall_card_pneSet_le (h0 : 0 < β) (h1 : β < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ExpSmall fun N ↦ (signLaw β h0.le h1.le).pr
      fun o : Orientation N ↦ (#(pneSet o) : ℝ) ≤ (1 - ε) * (2 * (1 - β)) ^ N := by
  have hq : 1 < 2 * (1 - β) := by linarith
  have hq0 : 0 < 1 - β := by linarith
  have e1 : ExpSmall fun N ↦ (ε ^ 2)⁻¹ * (2 * (1 - β))⁻¹ ^ N :=
    (expSmall_pow (by positivity) (inv_lt_one_of_one_lt₀ hq)).const_mul (by positivity)
  have e2 : ExpSmall fun N ↦ (ε ^ 2)⁻¹ * (1 - β)⁻¹ * (((N : ℝ) + 1) ^ 1 * (1 / 2) ^ N) :=
    ((expSmall_pow (by norm_num) (by norm_num)).pow_mul 1).const_mul (by positivity)
  refine (e1.add e2).of_le ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  set M := (2 * (1 - β)) ^ N with hM
  have hM0 : 0 < M := by positivity
  have h2 : (signLaw β h0.le h1.le).pr (fun o : Orientation N ↦ (#(pneSet o) : ℝ) ≤ (1 - ε) * M) ≤
      (signLaw β h0.le h1.le).ex fun o : Orientation N ↦ ((ε * M) ^ 2)⁻¹ * ((#(pneSet o) : ℝ) - M) ^ 2 := by
    refine ProbVec.pr_le_ex _ (fun o ↦ by positivity) fun o ho ↦ ?_
    rw [← div_eq_inv_mul, one_le_div (by positivity)]
    have : 0 < ε * M := by positivity
    nlinarith
  have h3 : (signLaw β h0.le h1.le).ex (fun o : Orientation N ↦ ((#(pneSet o) : ℝ) - M) ^ 2) ≤
      M + 2 ^ N * N * (1 - β) ^ (2 * N - 1) := by
    have h4 : ∀ o : Orientation N, ((#(pneSet o) : ℝ) - M) ^ 2 =
        (#(pneSet o) : ℝ) ^ 2 - (2 * M * #(pneSet o) - M ^ 2) := fun o ↦ by ring
    simp only [h4]
    rw [ProbVec.ex_sub, ProbVec.ex_sub, ProbVec.ex_const_mul, ProbVec.ex_const, ex_card_pneSet]
    have := ex_card_pneSet_sq_le (N := N) h0.le h1.le
    rw [← hM] at this ⊢
    linarith [sq M]
  rw [ProbVec.ex_const_mul] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
  have h5 : (1 - β) ^ (2 * N - 1) = (1 - β) ^ N * (1 - β) ^ N * (1 - β)⁻¹ := by
    rw [← pow_add, ← two_mul]
    obtain ⟨k, hk⟩ : ∃ k, 2 * N = k + 1 := ⟨2 * N - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    field_simp
  have h6 : ((ε * M) ^ 2)⁻¹ * (M + 2 ^ N * N * (1 - β) ^ (2 * N - 1)) =
      (ε ^ 2)⁻¹ * (2 * (1 - β))⁻¹ ^ N + (ε ^ 2)⁻¹ * (1 - β)⁻¹ * (N * (1 / 2) ^ N) := by
    rw [h5, inv_pow, ← hM, one_div, inv_pow]
    have hM' : M = 2 ^ N * (1 - β) ^ N := by rw [hM, mul_pow]
    rw [hM']
    field_simp
  rw [h6, pow_one]
  gcongr
  linarith

/-! ### Good equilibria -/

/-- A PNE is good if at least `m + 1` edges are oriented towards it. -/
def IsGoodPNE (m : ℕ) (o : Orientation N) (v : Profile N) : Prop :=
  IsPNE o v ∧ m + 1 ≤ #(univ.filter fun i ↦ Out o (v.flip i) i)

theorem onlyOn_isPNE (v : Profile N) : ProbVec.OnlyOn (univ.image (edge v)) fun o : Orientation N ↦ IsPNE o v := by
  intro o o' h
  refine propext (forall_congr' fun i ↦ ?_)
  rw [Out, Out, h _ (mem_image_of_mem _ (mem_univ i))]

theorem onlyOn_isGoodPNE (m : ℕ) (v : Profile N) :
    ProbVec.OnlyOn (univ.image (edge v)) fun o : Orientation N ↦ IsGoodPNE m o v := by
  intro o o' h
  have h1 : (univ.filter fun i ↦ Out o (v.flip i) i) = univ.filter fun i ↦ Out o' (v.flip i) i := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [Out, Out, edge_flip, h _ (mem_image_of_mem _ (mem_univ i))]
  have h2 : IsPNE o v = IsPNE o' v := onlyOn_isPNE v o o' h
  simp only [IsGoodPNE, h1, h2]

/-- The probability that `v` is a PNE that is not good. Up to at most `m` exceptions no edge at `v` is
oriented. -/
theorem pr_isPNE_not_good_le (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (m : ℕ) (v : Profile N) :
    (signLaw β h0 h1).pr (fun o ↦ IsPNE o v ∧ ¬IsGoodPNE m o v) ≤
      ((N : ℝ) + 1) ^ m * (1 - 2 * β) ^ (N - m) := by
  have hα0 : 0 ≤ 1 - 2 * β := by linarith
  have hα1 : 1 - 2 * β ≤ 1 := by linarith
  have h2 : ∀ o : Orientation N, IsPNE o v ∧ ¬IsGoodPNE m o v →
      ∃ F ∈ smallSets N m, ∀ i ∈ Fᶜ, o (edge v i) = 0 := by
    rintro o ⟨hp, hg⟩
    refine ⟨univ.filter fun i ↦ Out o (v.flip i) i, ?_, fun i hi ↦ ?_⟩
    · rw [mem_smallSets]
      by_contra h
      exact hg ⟨hp, by omega⟩
    · rw [Finset.mem_compl, mem_filter, not_and] at hi
      have h3 := hi (mem_univ i)
      have h4 := hp i
      rw [out_flip_iff] at h3
      rw [Out] at h4
      revert h3 h4
      generalize o (edge v i) = s
      cases v i <;> cases s <;> simp [sgn]
  have hmass : (signLaw β h0 h1).mass (fun s ↦ s = 0) = 1 - 2 * β := by
    rw [ProbVec.mass_eq]; simp [signLaw]
  refine (ProbVec.pr_mono _ h2).trans ((ProbVec.pr_exists_le_card_mul (c := (1 - 2 * β) ^ (N - m)) _ _ _
    fun F hF ↦ ?_).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · rw [ProbVec.pr_forall _ Fᶜ (edge v) (edge_injective v).injOn fun _ s ↦ s = 0, hmass, prod_const,
      card_compl, Fintype.card_fin]
    have := mem_smallSets.1 hF
    exact pow_le_pow_of_le_one hα0 hα1 (by omega)
  · exact_mod_cast card_smallSets_le N m

/-- The vertices whose distance from `0` has the parity `r`. -/
def parityClass (N : ℕ) (r : Bool) : Finset (Profile N) :=
  univ.filter fun v ↦ decide (hammingDist v Profile.zero % 2 = 0) = r

theorem parity_flip_ne (v : Profile N) (i : Fin N) :
    hammingDist (v.flip i) Profile.zero % 2 ≠ hammingDist v Profile.zero % 2 := by
  by_cases h : v i = (Profile.zero : Profile N) i
  · have := hammingDist_flip_of_eq h; omega
  · have := hammingDist_flip_of_ne h; omega

/-- Two different vertices with the same parity are not incident to a common edge. -/
theorem pairwiseDisjoint_parityClass (r : Bool) :
    ((parityClass N r : Finset (Profile N)) : Set (Profile N)).PairwiseDisjoint fun v ↦ univ.image (edge v) := by
  intro u hu v hv huv
  rw [Function.onFun, disjoint_left]
  intro e he he'
  obtain ⟨i, -, rfl⟩ := mem_image.1 he
  obtain ⟨j, -, h⟩ := mem_image.1 he'
  obtain ⟨rfl, h | h⟩ := edge_eq_iff.1 h
  · exact huv h
  · simp only [parityClass, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    have h1 := parity_flip_ne v j
    rw [← h] at h1
    rw [← hv, decide_eq_decide] at hu
    omega

/-- The estimate (2.13): the probability that there are at least `k` PNEs in a set of vertices without
common edges and that none of them is good. -/
theorem pr_no_good_le (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) {m k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ (1 - β) ^ N)
    (hp : ∀ v : Profile N, (signLaw β h0 h1).pr (fun o ↦ IsPNE o v ∧ ¬IsGoodPNE m o v) ≤ p) (r : Bool) :
    (signLaw β h0 h1).pr (fun o : Orientation N ↦ (∀ v ∈ parityClass N r, ¬IsGoodPNE m o v) ∧
      k ≤ #((parityClass N r).filter (IsPNE o))) ≤ (p / (1 - β) ^ N) ^ k := by
  have hq0 : 0 ≤ (1 - β) ^ N := by have : 0 ≤ 1 - β := by linarith
                                   positivity
  have hq : 0 < (1 - β) ^ N := hp0.trans_le hp1
  set L := (1 - β) ^ N / p with hL
  have hL1 : 1 ≤ L := by rwa [hL, one_le_div hp0]
  -- the weight of a vertex: `1` if it is not a PNE, `0` if it is a good PNE, and `L` otherwise
  let w : Profile N → Orientation N → ℝ := fun v o ↦
    ind (¬IsPNE o v) + L * ind (IsPNE o v ∧ ¬IsGoodPNE m o v)
  have hw0 : ∀ v o, 0 ≤ w v o := fun v o ↦
    add_nonneg (ind_nonneg _) (mul_nonneg (by linarith) (ind_nonneg _))
  have hw : ∀ v, (signLaw β h0 h1).ex (w v) ≤ 1 := by
    intro v
    have h2 : (signLaw β h0 h1).ex (w v) = (1 - (1 - β) ^ N) +
        L * (signLaw β h0 h1).pr fun o ↦ IsPNE o v ∧ ¬IsGoodPNE m o v := by
      rw [ProbVec.ex_add, ProbVec.ex_const_mul]
      congr 1
      rw [← pr_isPNE h0 h1 v, ← ProbVec.pr_not]
      rfl
    rw [h2]
    have h3 : L * (signLaw β h0 h1).pr (fun o ↦ IsPNE o v ∧ ¬IsGoodPNE m o v) ≤ L * p :=
      mul_le_mul_of_nonneg_left (hp v) (by linarith)
    have h4 : L * p = (1 - β) ^ N := by rw [hL]; field_simp
    linarith
  have hprod : (signLaw β h0 h1).ex (fun o ↦ ∏ v ∈ parityClass N r, w v o) ≤ 1 := by
    rw [ProbVec.ex_prod_disjoint _ _ (fun v ↦ univ.image (edge v)) (pairwiseDisjoint_parityClass r)]
    · exact prod_le_one (fun v _ ↦ ProbVec.ex_nonneg _ (hw0 v)) fun v _ ↦ hw v
    · intro v _ o o' h
      simp only [w, onlyOn_isPNE v o o' h, onlyOn_isGoodPNE m v o o' h]
  calc _ ≤ (signLaw β h0 h1).ex fun o ↦ (L ^ k)⁻¹ * ∏ v ∈ parityClass N r, w v o := by
        refine ProbVec.pr_le_ex _ (fun o ↦ mul_nonneg (by positivity) (prod_nonneg fun v _ ↦ hw0 v o)) ?_
        rintro o ⟨h2, h3⟩
        have h4 : ∏ v ∈ parityClass N r, w v o = L ^ #((parityClass N r).filter (IsPNE o)) := by
          rw [← prod_const, prod_filter]
          refine prod_congr rfl fun v hv ↦ ?_
          by_cases hpv : IsPNE o v
          · simp [w, hpv, h2 v hv, ind]
          · simp [w, hpv, ind]
        rw [h4, ← div_eq_inv_mul, one_le_div (by positivity)]
        exact pow_le_pow_right₀ hL1 h3
    _ ≤ (L ^ k)⁻¹ * 1 := by
        rw [ProbVec.ex_const_mul]
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (p / (1 - β) ^ N) ^ k := by rw [mul_one, ← inv_pow, hL, inv_div]

/-- With a probability that is exponentially close to one there is a good PNE. -/
theorem expSmall_no_good_pne (h0 : 0 < β) (h1 : β < 1 / 2) (m : ℕ) :
    ExpSmall fun N ↦ (signLaw β h0.le h1.le).pr fun o : Orientation N ↦ ∀ v, ¬IsGoodPNE m o v := by
  have hq0 : 0 < 1 - β := by linarith
  have hα0 : 0 < 1 - 2 * β := by linarith
  have hq : 1 < 2 * (1 - β) := by linarith
  have e1 := expSmall_card_pneSet_le h0 h1 (ε := 1 / 2) (by norm_num)
  have e2 : ExpSmall fun N ↦ 2 * (1 / 2 : ℝ) ^ N :=
    (expSmall_pow (by norm_num) (by norm_num)).const_mul zero_le_two
  refine (e1.add e2).of_le ?_
  -- the bound for the conditional probability that a PNE is not good
  have e3 : ExpSmall fun N ↦ ((1 - 2 * β) ^ m)⁻¹ * (((N : ℝ) + 1) ^ m * ((1 - 2 * β) / (1 - β)) ^ N) :=
    ((expSmall_pow (by positivity) (by rw [div_lt_one hq0]; linarith)).pow_mul m).const_mul (by positivity)
  have e3' := e3.tendsto_zero fun N ↦ by positivity
  have e4 := ((subExp_const 4).mul (subExp_add_one_pow 1) fun N ↦ by positivity) _ hq
  filter_upwards [eventually_ge_atTop m, e3'.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), e4]
    with N hN h2 h3
  set p := ((N : ℝ) + 1) ^ m * (1 - 2 * β) ^ (N - m) with hp
  have hp0 : 0 < p := by positivity
  have hqN : 0 < (1 - β) ^ N := by positivity
  have hpq : p / (1 - β) ^ N ≤ 1 / 2 := by
    refine le_trans (le_of_eq ?_) h2
    rw [hp, pow_sub₀ _ hα0.ne' hN, div_pow]
    field_simp
  have hp1 : p ≤ (1 - β) ^ N := by
    rw [div_le_iff₀ hqN] at hpq
    linarith
  have h4 : ∀ r, (signLaw β h0.le h1.le).pr (fun o : Orientation N ↦
      (∀ v ∈ parityClass N r, ¬IsGoodPNE m o v) ∧ N ≤ #((parityClass N r).filter (IsPNE o))) ≤ (1 / 2) ^ N :=
    fun r ↦ (pr_no_good_le h0.le h1.le hp0 hp1 (pr_isPNE_not_good_le h0.le h1.le m) r).trans
      (pow_le_pow_left₀ (by positivity) hpq N)
  have h5 : ∀ o : Orientation N, (∀ v, ¬IsGoodPNE m o v) →
      (#(pneSet o) : ℝ) ≤ (1 - 1 / 2) * (2 * (1 - β)) ^ N ∨
      (((∀ v ∈ parityClass N true, ¬IsGoodPNE m o v) ∧ N ≤ #((parityClass N true).filter (IsPNE o))) ∨
      ((∀ v ∈ parityClass N false, ¬IsGoodPNE m o v) ∧ N ≤ #((parityClass N false).filter (IsPNE o)))) := by
    intro o ho
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2, c3⟩ := hcon
    have c2' := c2 fun v _ ↦ ho v
    have c3' := c3 fun v _ ↦ ho v
    have c4 : #(pneSet o) ≤ #((parityClass N true).filter (IsPNE o)) +
        #((parityClass N false).filter (IsPNE o)) := by
      refine (card_le_card fun v hv ↦ ?_).trans (card_union_le _ _)
      rw [mem_pneSet] at hv
      by_cases hr : hammingDist v Profile.zero % 2 = 0
      · simp [parityClass, hr, hv]
      · simp only [parityClass, mem_union, mem_filter, mem_univ, true_and, decide_eq_true_iff,
          decide_eq_false_iff_not, hr, hv, not_false_iff, and_true, or_true]
    have c5 : (#(pneSet o) : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : #(pneSet o) ≤ 2 * N)
    rw [pow_one] at h3
    linarith
  calc _ ≤ _ := ProbVec.pr_mono _ h5
    _ ≤ _ := ProbVec.pr_or_le _ _ _
    _ ≤ _ := add_le_add_right (ProbVec.pr_or_le _ _ _) _
    _ ≤ _ := by linarith [h4 true, h4 false]

end RandomGames
