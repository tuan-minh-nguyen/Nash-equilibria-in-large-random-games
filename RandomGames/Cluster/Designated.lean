module

public import RandomGames.Cluster.Basic
public import RandomGames.Orientation.Fragment

/-! # Designated vertices

In each absorbing set with at most `m = m_β` elements one designated vertex is chosen. The proofs hold for
every choice `des` with `des U ∈ U`; the choice of the paper is `minClock η`.

* `minClock η U`: the vertex of `U` with the smallest value of `η`; if there are several, the first one in the
  lexicographic order.
* `designated m des o`: the set `𝒟` of the designated vertices.
* `expSmall_not_sparse`: with a probability that is exponentially close to one, each ball of radius `4 m_β ^ 2`
  contains at most `m_β` designated vertices; this gives the estimate (3.5).
* `expSmall_zero_mem_nearSet`: with a probability that is exponentially close to one, `0 ∉ Π_N`.
* `Uncrowded m o`: each vertex has at most `m` neighbours with at most `2 m` outgoing edges;
  `expSmall_not_uncrowded`: this holds with a probability that is exponentially close to one.
-/

@[expose] public section

open Finset Filter
open scoped Classical

namespace RandomGames

variable {N : ℕ} {β : ℝ}

/-- The vertex of `U` with the smallest value of `η`. If there are several, then it is the first one in the
lexicographic order. -/
noncomputable def minClock (η : Profile N → ℝ) (U : Finset (Profile N)) : Profile N :=
  if h : U.Nonempty then
    (exists_min_image U (fun v ↦ (toLex (η v, toLex v) : ℝ ×ₗ Lex (Fin N → Bool))) h).choose
  else Profile.zero

theorem minClock_mem (η : Profile N → ℝ) {U : Finset (Profile N)} (h : U.Nonempty) : minClock η U ∈ U := by
  rw [minClock, dif_pos h]
  exact (exists_min_image U (fun v ↦ (toLex (η v, toLex v) : ℝ ×ₗ Lex (Fin N → Bool))) h).choose_spec.1

/-- The set `𝒟` of the designated vertices of the absorbing sets with at most `m` elements. -/
noncomputable def designated (m : ℕ) (des : Finset (Profile N) → Profile N) (o : Orientation N) :
    Finset (Profile N) := (univ.filter fun U ↦ IsAbs o U ∧ #U ≤ m).image des

theorem mem_designated {m : ℕ} {des : Finset (Profile N) → Profile N} {o : Orientation N} {d : Profile N} :
    d ∈ designated m des o ↔ ∃ U, IsAbs o U ∧ #U ≤ m ∧ des U = d := by
  simp only [designated, mem_image, mem_filter, mem_univ, true_and, and_assoc]

variable {m : ℕ} {des : Finset (Profile N) → Profile N}

theorem des_singleton (hdes : ∀ U, U.Nonempty → des U ∈ U) (v : Profile N) : des {v} = v :=
  mem_singleton.1 (hdes {v} (singleton_nonempty v))

/-- Each PNE is a designated vertex. -/
theorem IsPNE.mem_designated (hdes : ∀ U, U.Nonempty → des U ∈ U) (hm : 1 ≤ m) {o : Orientation N}
    {v : Profile N} (h : IsPNE o v) : v ∈ designated m des o :=
  RandomGames.mem_designated.2 ⟨{v}, h.isAbs, by simpa using hm, des_singleton hdes v⟩

/-- A designated vertex that is not a PNE is the designated vertex of a trap with at most `m` elements. -/
theorem exists_isTrap_of_mem_designated (hdes : ∀ U, U.Nonempty → des U ∈ U) {o : Orientation N}
    {d : Profile N} (hd : d ∈ designated m des o) (h : ¬IsPNE o d) :
    ∃ T, IsTrap o T ∧ #T ≤ m ∧ des T = d ∧ d ∈ T := by
  obtain ⟨U, hU, hUm, rfl⟩ := mem_designated.1 hd
  have hmem := hdes U hU.nonempty
  rcases hU with ⟨v, hv, rfl⟩ | hT
  · rw [des_singleton hdes] at h
    exact absurd hv h
  · exact ⟨U, hT, hUm, rfl, hmem⟩

theorem outDeg_lt_of_mem_designated (hdes : ∀ U, U.Nonempty → des U ∈ U) {o : Orientation N}
    {d : Profile N} (hd : d ∈ designated m des o) : outDeg o d < m := by
  obtain ⟨U, hU, hUm, rfl⟩ := mem_designated.1 hd
  exact (hU.outDeg_lt (hdes U hU.nonempty)).trans_le hUm

/-- Each ball of radius `4 m ^ 2` contains at most `m` elements of `D`. -/
def Sparse (m : ℕ) (D : Finset (Profile N)) : Prop := ∀ u, #(ball (4 * m ^ 2) u ∩ D) ≤ m

/-- The main step of (3.5): with a probability that is exponentially close to one, each ball of radius `4 m_β ^ 2`
contains at most `m_β` designated vertices, for every choice of the designated vertices. -/
theorem expSmall_not_sparse (h0 : 0 < β) (h1 : β < 1 / 2) :
    ExpSmall fun N ↦ (signLaw β h0.le h1.le).pr fun o : Orientation N ↦
      ∃ des : Finset (Profile N) → Profile N, (∀ U, U.Nonempty → des U ∈ U) ∧
        ¬Sparse (mBeta β) (designated (mBeta β) des o) := by
  obtain ⟨δ, hδ, h3, -⟩ := expSmall_ball_sdiff h0 h1.le
  refine ((expSmall_isAbs_inter_toZero h0 h1).add h3).of_le ?_
  filter_upwards [eventually_le_floor hδ (4 * mBeta β ^ 2)] with N hN
  refine (ProbVec.pr_mono _ fun o ↦ ?_).trans (ProbVec.pr_or_le _ _ _)
  rintro ⟨des, hdes, hs⟩
  by_contra hcon
  push Not at hcon
  refine hs fun u ↦ (card_le_card fun x hx ↦ ?_).trans (hcon.2 u)
  rw [mem_inter] at hx
  obtain ⟨U, hU, -, rfl⟩ := mem_designated.1 hx.2
  refine Finset.mem_sdiff.2 ⟨ball_mono hN u hx.1, fun hx' ↦ ?_⟩
  have := hcon.1 U hU
  exact notMem_empty _ (this ▸ mem_inter.2 ⟨hdes U hU.nonempty, hx'⟩)

theorem mass_not_sgn (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) (v : Profile N) (i : Fin N) :
    (signLaw β h0 h1).mass (fun s ↦ ¬s = sgn (v i)) ≤ 1 - β := (mass_not_out h0 h1 _).le

theorem expSmall_pow_sub {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (a : ℕ) : ExpSmall fun N ↦ q ^ (N - a) := by
  refine ((expSmall_pow h0 h1).const_mul (c := (q ^ a)⁻¹) (by positivity)).of_le ?_
  filter_upwards [eventually_ge_atTop a] with N hN
  rw [pow_sub₀ _ h0.ne' hN, mul_comm]

/-- With a probability that is exponentially close to one, the distance of `0` from the designated vertices is
at least `m`. -/
theorem expSmall_zero_mem_nearSet (h0 : 0 < β) (h1 : β < 1 / 2) (m : ℕ) :
    ExpSmall fun N ↦ (signLaw β h0.le h1.le).pr fun o : Orientation N ↦
      ∃ des : Finset (Profile N) → Profile N, (∀ U, U.Nonempty → des U ∈ U) ∧
        Profile.zero ∈ nearSet m (designated m des o) := by
  have hq0 : 0 < 1 - β := by linarith
  have e1 := ((expSmall_pow_sub hq0 (by linarith) (m + 1)).pow_mul m).pow_mul m
  refine e1.of_le (Eventually.of_forall fun N ↦ ?_)
  have h2 : ∀ o : Orientation N, (∃ des : Finset (Profile N) → Profile N, (∀ U, U.Nonempty → des U ∈ U) ∧
      Profile.zero ∈ nearSet m (designated m des o)) → ∃ d ∈ ball m Profile.zero, ∀ v ∈ ({d} : Finset (Profile N)),
        deg (fun u i s ↦ s = sgn (u i)) o v ≤ m := by
    rintro o ⟨des, hdes, h⟩
    obtain ⟨d, hd, hd0⟩ := mem_nearSet.1 h
    refine ⟨d, by rw [mem_ball, hammingDist_comm]; omega, fun v hv ↦ ?_⟩
    rw [mem_singleton.1 hv]
    exact (outDeg_lt_of_mem_designated hdes hd).le
  refine (ProbVec.pr_mono _ h2).trans ((ProbVec.pr_exists_le_card_mul
    (c := ((N : ℝ) + 1) ^ m * (1 - β) ^ (N - (m + 1))) _ _ _ fun d _ ↦ ?_).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · refine (pr_forall_deg_le _ _ hq0.le (by linarith) (mass_not_sgn h0.le h1.le) {d} m).trans ?_
    rw [card_singleton, pow_one, one_mul, Nat.sub_sub]
    gcongr
    exact_mod_cast card_smallSets_le N m
  · rw [card_ball]
    exact_mod_cast card_smallSets_le N m

/-- Each vertex has at most `m` neighbours with at most `2 m` outgoing edges. -/
def Uncrowded (m : ℕ) (o : Orientation N) : Prop :=
  ∀ x : Profile N, #(univ.filter fun i ↦ outDeg o (x.flip i) ≤ 2 * m) ≤ m

theorem expSmall_not_uncrowded (h0 : 0 < β) (h1 : β < 1 / 2) :
    ExpSmall fun N ↦ (signLaw β h0.le h1.le).pr fun o : Orientation N ↦ ¬Uncrowded (mBeta β) o := by
  have hq0 : 0 < 1 - β := by linarith
  obtain ⟨δ, hδ, h⟩ := exists_expSmall_ball zero_lt_two hq0 (by linarith)
    (two_mul_pow_mBeta_lt h0 (by linarith))
  refine (h δ hδ le_rfl).of_le ?_
  filter_upwards [eventually_le_floor hδ 1, eventually_le_floor hδ (2 * mBeta β)] with N hN1 hN2
  refine le_trans (ProbVec.pr_mono _ fun o ho ↦ ?_) (pr_exists_ball_le (signLaw β h0.le h1.le)
    (fun u i s ↦ s = sgn (u i)) hq0.le (by linarith) (mass_not_sgn h0.le h1.le) ⌊δ * N⌋₊ ⌊δ * N⌋₊ (mBeta β))
  rw [Uncrowded] at ho
  push Not at ho
  obtain ⟨x, hx⟩ := ho
  refine ⟨x, hx.trans_le (card_le_card_of_injOn (fun i ↦ x.flip i) (fun i hi ↦ ?_)
    fun i _ j _ h ↦ x.flip_injective h)⟩
  rw [mem_coe, mem_filter] at hi
  refine mem_coe.2 (mem_filter.2 ⟨?_, hi.2.trans hN2⟩)
  rw [mem_ball, hammingDist_comm, hammingDist_flip_self]
  exact hN1

end RandomGames
