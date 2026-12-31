module

public import RandomGames.Cluster.Switching

/-! # The designated vertices of a cluster are equilibria: the corrected version of Lemma 3.4

Let `𝔡` be a set of at most `m` vertices, and let `𝓕` be an event on which the elements of `𝔡` are designated vertices.
Suppose that `𝓕` does not depend on the orientations of the edges that are incident to a trap whose designated vertex
belongs to `𝔡`, if the set `𝒟` is kept. Then, given `𝓕`, all elements of `𝔡` are PNEs with a probability that is
exponentially close to one. The estimate holds on the event `Uncrowded`.

* `trapSets m d`: the sets that can be the vertex sets of traps with at most `m` elements that contain `d`.
* `comparisonConst`: the factor in the estimate; `expSmall_comparisonConst`: it is exponentially small.
* `pr_not_isPNE_le`: the corrected version of Lemma 3.4.
-/

@[expose] public section

open Finset
open scoped Classical

namespace RandomGames

variable {N : ℕ} {β : ℝ} {m : ℕ}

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

/-- The factor in the comparison of the traps and the PNEs in a cluster. -/
noncomputable def comparisonConst (β : ℝ) (m N : ℕ) : ℝ :=
  m * ((N : ℝ) + 1) ^ ((m + 1) * m) * (switchConst β m * (1 - β) ^ (3 * N))

theorem comparisonConst_nonneg (h0 : 0 < β) (h1 : β < 1 / 2) (m N : ℕ) : 0 ≤ comparisonConst β m N :=
  mul_nonneg (by positivity) (mul_nonneg (switchConst_pos h0 h1 m).le (pow_nonneg (by linarith) _))

theorem expSmall_comparisonConst (h0 : 0 < β) (h1 : β < 1 / 2) (m : ℕ) : ExpSmall fun N ↦ comparisonConst β m N := by
  have hq0 : 0 < 1 - β := by linarith
  refine (((expSmall_pow (θ := (1 - β) ^ 3) (by positivity) (pow_lt_one₀ hq0.le (by linarith) (by norm_num))).pow_mul
    ((m + 1) * m)).const_mul (c := m * switchConst β m)
      (mul_nonneg (Nat.cast_nonneg m) (switchConst_pos h0 h1 m).le)).of_le (Filter.Eventually.of_forall fun N ↦ ?_)
  have h2 : (1 - β) ^ (3 * N) = ((1 - β) ^ 3) ^ N := pow_mul _ _ _
  rw [comparisonConst, h2]
  exact le_of_eq (by ring)

variable {des : Finset (Profile N) → Profile N}

/-- **Lemma 3.4, corrected.** Let `𝔡` be a set of at most `m` vertices, and let `𝓕` be an event on which the elements of
`𝔡` are designated vertices. Suppose that the following holds if `𝓕` occurs and if `T` is a trap with at most `m` vertices
whose designated vertex belongs to `𝔡`: if the orientations of the edges that are incident to `T` are changed in such a way
that the set `𝒟` does not change, then `𝓕` still occurs. Then the probability that `𝓕` occurs and that an element of `𝔡`
is not a PNE is at most `comparisonConst β m N` times the probability of `𝓕`, up to the event that `Uncrowded` fails. -/
theorem pr_not_isPNE_le (h0 : 0 < β) (h1 : β < 1 / 2) (hN : 1 ≤ N) (hdes : ∀ U, U.Nonempty → des U ∈ U)
    {𝔡 : Finset (Profile N)} (h𝔡 : #𝔡 ≤ m) {𝓕 : Orientation N → Prop}
    (hsub : ∀ o, 𝓕 o → 𝔡 ⊆ designated m des o)
    (h𝓕 : ∀ T, #T ≤ m → des T ∈ 𝔡 → ∀ o o', 𝓕 o → IsTrap o T →
      (∀ x i, x ∉ T → x.flip i ∉ T → o' (edge x i) = o (edge x i)) →
      designated m des o' = designated m des o → 𝓕 o') :
    (signLaw β h0.le h1.le).pr (fun o ↦ 𝓕 o ∧ (∃ d ∈ 𝔡, ¬IsPNE o d) ∧ Uncrowded m o) ≤
      comparisonConst β m N * (signLaw β h0.le h1.le).pr 𝓕 := by
  have hC : 0 ≤ switchConst β m * (1 - β) ^ (3 * N) :=
    mul_nonneg (switchConst_pos h0 h1 m).le (pow_nonneg (by linarith) _)
  let 𝒯 : Finset (Finset (Profile N)) := (𝔡.biUnion (trapSets m)).filter fun T ↦ des T ∈ 𝔡
  -- the designated vertex `d` belongs to a trap
  have h2 : ∀ o, 𝓕 o ∧ (∃ d ∈ 𝔡, ¬IsPNE o d) ∧ Uncrowded m o → ∃ T ∈ 𝒯, 𝓕 o ∧ IsTrap o T ∧ Uncrowded m o := by
    rintro o ⟨ho, ⟨d, hd, hdp⟩, hU⟩
    obtain ⟨T, hT, hTm, rfl, hdT⟩ := exists_isTrap_of_mem_designated hdes (hsub o ho hd) hdp
    refine ⟨T, mem_filter.2 ⟨mem_biUnion.2 ⟨des T, hd, ?_⟩, hd⟩, ho, hT, hU⟩
    refine mem_filter.2 ⟨mem_powerset.2 fun v hv ↦ mem_ball.2 ?_, hTm⟩
    have := hT.hammingDist_add_two_le hv hdT
    omega
  -- the comparison for a given set `T`
  have h3 : ∀ T ∈ 𝒯, (signLaw β h0.le h1.le).pr (fun o ↦ 𝓕 o ∧ IsTrap o T ∧ Uncrowded m o) ≤
      switchConst β m * (1 - β) ^ (3 * N) * (signLaw β h0.le h1.le).pr 𝓕 := fun T hT ↦ by
    obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
    obtain ⟨d, -, hT3⟩ := mem_biUnion.1 hT1
    have hTm : #T ≤ m := (mem_filter.1 hT3).2
    by_cases hT4 : 4 ≤ #T
    · exact pr_isTrap_le h0 h1 hdes hT4 hTm (h𝓕 T hTm hT2)
    · refine le_trans (le_of_eq ?_) (mul_nonneg hC (ProbVec.pr_nonneg _ _))
      exact (ProbVec.pr_congr _ fun o ↦ ⟨fun h ↦ hT4 h.2.1.four_le_card, False.elim⟩).trans
        (ProbVec.pr_false _)
  have h4 : (#𝒯 : ℝ) ≤ m * ((N : ℝ) + 1) ^ ((m + 1) * m) := by
    have h5 : #𝒯 ≤ m * (N + 1) ^ ((m + 1) * m) := (card_filter_le _ _).trans
      ((card_biUnion_le_card_mul _ _ _ fun d _ ↦ card_trapSets_le hN m d).trans (Nat.mul_le_mul_right _ h𝔡))
    exact_mod_cast h5
  refine (ProbVec.pr_mono _ h2).trans (((signLaw β h0.le h1.le).pr_exists_le_card_mul 𝒯
    (fun T o ↦ 𝓕 o ∧ IsTrap o T ∧ Uncrowded m o) h3).trans ?_)
  refine (mul_le_mul_of_nonneg_right h4 (mul_nonneg hC ((signLaw β h0.le h1.le).pr_nonneg 𝓕))).trans_eq ?_
  rw [comparisonConst]
  ring

end RandomGames
