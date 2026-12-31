module

public import RandomGames.Main.Canonical
public import StatementCheck.Percolation

/-! # The designated vertices, the clusters and the discovery times

* `designatedSet_edgeSet`: the set `𝒟` is the one of the library for the selection `minClock η`.
* `neighbourhood_coe`, `componentOf_coe`, `nearDesignated_coe`, `cluster_coe`, `isGoodCluster_coe`: the sets `Π_N`, `V(u)`,
  `𝒟^(u)`, `𝒞(u)` and the good clusters.
* `AreDiscoveryTimes.disc`, `AreDiscoveryTimes.discovers_iff`: the times `S_k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace StatementCheck

variable {N : ℕ} {β : ℝ}

/-! ### Designated vertices -/

theorem precedes_iff {u v : Vertex N} : Precedes u v ↔ toLex u < toLex v := RandomGames.lexLt_iff

theorem isDesignated_minClock (η : Vertex N → ℝ) {U : Finset (Vertex N)} (hU : U.Nonempty) :
    IsDesignated η U (RandomGames.minClock η U) := by
  have h := (Finset.exists_min_image U (fun v ↦ (toLex (η v, toLex v) : ℝ ×ₗ Lex (Fin N → Bool))) hU).choose_spec
  have h1 : RandomGames.minClock η U =
      (Finset.exists_min_image U (fun v ↦ (toLex (η v, toLex v) : ℝ ×ₗ Lex (Fin N → Bool))) hU).choose := by
    rw [RandomGames.minClock, dif_pos hU]
  rw [← h1] at h
  have h2 : ∀ w ∈ U, η (RandomGames.minClock η U) < η w ∨ η (RandomGames.minClock η U) = η w ∧
      toLex (RandomGames.minClock η U) ≤ toLex w := fun w hw ↦ Prod.Lex.toLex_le_toLex.1 (h.2 w hw)
  refine ⟨h.1, fun w hw ↦ ?_, fun w hw hηw hne ↦ ?_⟩
  · exact (h2 w hw).elim le_of_lt fun h ↦ h.1.le
  · rcases h2 w hw with h3 | ⟨-, h3⟩
    · exact absurd hηw h3.ne'
    · exact precedes_iff.2 (lt_of_le_of_ne h3 fun h4 ↦ hne (toLex.injective h4).symm)

theorem IsDesignated.unique {η : Vertex N → ℝ} {U : Finset (Vertex N)} {v w : Vertex N} (hv : IsDesignated η U v)
    (hw : IsDesignated η U w) : v = w := by
  by_contra hne
  have h1 := le_antisymm (hv.le w hw.mem) (hw.le v hv.mem)
  have h2 := precedes_iff.1 (hv.precedes w hw.mem h1.symm (Ne.symm hne))
  have h3 := precedes_iff.1 (hw.precedes v hv.mem h1 hne)
  exact lt_asymm h2 h3

theorem isDesignated_iff {η : Vertex N → ℝ} {U : Finset (Vertex N)} (hU : U.Nonempty) {v : Vertex N} :
    IsDesignated η U v ↔ RandomGames.minClock η U = v :=
  ⟨fun h ↦ (isDesignated_minClock η hU).unique h, fun h ↦ h ▸ isDesignated_minClock η hU⟩

/-- The set `𝒟` for the values `η` of the clocks. -/
theorem designatedSet_edgeSet (β : ℝ) (o : RandomGames.Orientation N) (η : Vertex N → ℝ) :
    designatedSet β (edgeSet o) η = RandomGames.designated (mBeta β) (RandomGames.minClock η) o := by
  ext v
  rw [Finset.mem_coe, RandomGames.mem_designated]
  constructor
  · rintro ⟨U, ⟨hU, hm⟩, hv⟩
    rw [mem_absorbingSets_iff] at hU
    exact ⟨U, hU, hm, (isDesignated_iff hU.nonempty).1 hv⟩
  · rintro ⟨U, hU, hm, hv⟩
    exact ⟨U, ⟨mem_absorbingSets_iff.2 hU, hm⟩, (isDesignated_iff hU.nonempty).2 hv⟩

/-! ### Clusters -/

variable {D : Finset (Vertex N)}

theorem neighbourhood_coe : neighbourhood β (D : Set (Vertex N)) = RandomGames.nearSet (mBeta β) D := by
  ext u
  rw [Finset.mem_coe, RandomGames.mem_nearSet]
  rfl

theorem componentOf_coe (u : Vertex N) :
    componentOf β (D : Set (Vertex N)) u = RandomGames.comp (mBeta β) D u := by
  ext v
  rw [Finset.mem_coe, RandomGames.mem_comp]
  simp only [componentOf, neighbourhood_coe, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨k, x, rfl, rfl, hmem, hadj⟩
    refine ⟨hmem k le_rfl, ?_⟩
    have key : ∀ j ≤ k, RandomGames.NearConn (mBeta β) D (x 0) (x j) := fun j ↦ by
      induction j with
      | zero => exact fun _ ↦ .refl
      | succ j ih =>
        exact fun hj ↦ (ih (by omega)).tail ⟨adj_iff.1 (hadj j (by omega)), hmem j (by omega), hmem (j + 1) hj⟩
    exact key k le_rfl
  · rintro ⟨hv, h⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, fun _ ↦ v, rfl, rfl, fun _ _ ↦ hv, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    | @head a b hab _ ih =>
      obtain ⟨k, x, h0, hk, hmem, hadj⟩ := ih
      refine ⟨k + 1, fun i ↦ if i = 0 then a else x (i - 1), rfl, by simpa using hk, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rcases i with _ | i
        · simpa using hab.2.1
        · simpa using hmem i (by omega)
      · rcases i with _ | i
        · simpa [h0] using adj_iff.2 hab.1
        · simpa using hadj i (by omega)

theorem closer_iff {u x y : Vertex N} : Closer u x y ↔ RandomGames.Closer u x y := Iff.rfl

theorem nearDesignated_coe (u : Vertex N) :
    nearDesignated β (D : Set (Vertex N)) u = RandomGames.designatedOf (mBeta β) D u := by
  ext d
  rw [Finset.mem_coe, RandomGames.designatedOf, Finset.mem_filter, nearDesignated, Set.mem_ofPred_eq, componentOf_coe,
    ← Finset.coe_inter, Finset.mem_coe]
  refine and_congr_right fun _ ↦ ?_
  have h : {d' ∈ ((D ∩ RandomGames.comp (mBeta β) D u : Finset (Vertex N)) : Set (Vertex N)) | Closer u d' d} =
      ((D ∩ RandomGames.comp (mBeta β) D u).filter fun d' ↦ RandomGames.Closer u d' d : Finset (Vertex N)) := by
    ext d'
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, closer_iff]
  rw [h, Set.ncard_coe_finset]

theorem cluster_coe (u : Vertex N) :
    cluster β (D : Set (Vertex N)) u = RandomGames.clusterOf (mBeta β) D u := by
  ext v
  rw [Finset.mem_coe, RandomGames.mem_clusterOf, cluster, nearDesignated_coe]
  rfl

theorem isGoodCluster_coe (u : Vertex N) :
    IsGoodCluster β (D : Set (Vertex N)) u ↔ RandomGames.IsGood (mBeta β) D u := by
  rw [IsGoodCluster, nearDesignated_coe, ← Finset.coe_sdiff]
  rfl

theorem isUncrowded_edgeSet {o : RandomGames.Orientation N} :
    IsUncrowded β (edgeSet o) ↔ RandomGames.Uncrowded (mBeta β) o := by
  have h1 : ∀ y : Vertex N, {z | (y, z) ∈ edgeSet o}.ncard = RandomGames.outDeg o y := fun y ↦ by
    have h2 : {z | (y, z) ∈ edgeSet o} =
        ((Finset.univ.filter fun i ↦ RandomGames.Out o y i).image fun i ↦ RandomGames.Profile.flip y i :
          Finset (Vertex N)) := by
      ext z
      rw [Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨i, hz, hi⟩
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, Eq.symm hz⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, rfl, (Finset.mem_filter.1 hi).2⟩
    rw [h2, Set.ncard_coe_finset, Finset.card_image_of_injective _ (RandomGames.Profile.flip_injective y),
      RandomGames.outDeg_eq]
  refine forall_congr' fun x ↦ ?_
  have h2 : {y | Adj x y ∧ {z | (y, z) ∈ edgeSet o}.ncard ≤ 2 * mBeta β} =
      ((Finset.univ.filter fun i ↦ RandomGames.outDeg o (RandomGames.Profile.flip x i) ≤ 2 * mBeta β).image
        fun i ↦ RandomGames.Profile.flip x i : Finset (Vertex N)) := by
    ext y
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨hy, h⟩
      obtain ⟨i, rfl⟩ := adj_iff.1 hy
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, h1 _ ▸ h⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨adj_iff.2 (RandomGames.adj_flip x i), (h1 _).trans_le (Finset.mem_filter.1 hi).2⟩
  rw [h2, Set.ncard_coe_finset, Finset.card_image_of_injective _ (RandomGames.Profile.flip_injective x)]

/-! ### The discovery times -/

section Times

variable {x : ℕ → Vertex N} {S : ℕ → ℕ∞} {Q : ℕ → Prop}

/-- The value of an infimum of natural numbers. -/
theorem iInf_nat_eq_iff {p : ℕ → Prop} {t : ℕ} :
    (⨅ (s : ℕ) (_ : p s), (s : ℕ∞)) = t ↔ p t ∧ ∀ s < t, ¬p s := by
  constructor
  · intro h
    have h1 : ∃ s, p s := by
      by_contra hcon
      push Not at hcon
      have h2 : (⨅ (s : ℕ) (_ : p s), (s : ℕ∞)) = ⊤ := iInf₂_eq_top.2 fun s hs ↦ absurd hs (hcon s)
      rw [h2] at h
      exact ENat.top_ne_natCast t h
    have h2 := Nat.find_spec h1
    have h3 : (⨅ (s : ℕ) (_ : p s), (s : ℕ∞)) = Nat.find h1 := le_antisymm (iInf₂_le _ h2)
      (le_iInf₂ fun s hs ↦ by exact_mod_cast Nat.find_min' h1 hs)
    have h4 : t = Nat.find h1 := by exact_mod_cast h.symm.trans h3
    rw [h4]
    exact ⟨h2, fun s hs ↦ Nat.find_min h1 hs⟩
  · rintro ⟨h1, h2⟩
    refine le_antisymm (iInf₂_le t h1) (le_iInf₂ fun s hs ↦ ?_)
    by_contra hst
    exact h2 s (by exact_mod_cast not_le.1 hst) hs

/-- The times `S_k` are the discovery times of the library. -/
theorem AreDiscoveryTimes.disc (hS : AreDiscoveryTimes β (D : Set (Vertex N)) x S) {k t : ℕ}
    {W : Finset (Vertex N)} (h : RandomGames.Disc (mBeta β) D x Q k t W) :
    S k = t ∧ (∀ i, 1 ≤ i → i ≤ k → S i < ⊤ ∧ Q (S i).toNat) ∧
      ∀ v, v ∈ W ↔ ∃ j, 1 ≤ j ∧ j ≤ k ∧ v ∈ cluster β (D : Set (Vertex N)) (x (S j).toNat) := by
  induction h with
  | zero =>
    refine ⟨hS.zero, fun i h1 h2 ↦ by omega, fun v ↦ ?_⟩
    simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    exact fun j h1 h2 ↦ by omega
  | @succ k s t W h ht hQ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h4 : S (k + 1) = t := by
      rw [hS.succ, iInf_nat_eq_iff, neighbourhood_coe, h1]
      refine ⟨⟨by exact_mod_cast ht.lt, ht.mem, fun j hj hjk hmem ↦ ht.notMem ((h3 _).2 ⟨j, hj, hjk, hmem⟩)⟩, ?_⟩
      rintro r hr ⟨h5, h6, h7⟩
      obtain ⟨j, hj, hjk, hmem⟩ := (h3 _).1 (ht.min r (by exact_mod_cast h5) hr h6)
      exact h7 j hj hjk hmem
    have h5 : (S (k + 1)).toNat = t := by rw [h4, ENat.toNat_natCast]
    refine ⟨h4, fun i hi hik ↦ ?_, fun v ↦ ?_⟩
    · rcases Nat.le_succ_iff.1 hik with hik | rfl
      · exact h2 i hi hik
      · exact ⟨h4 ▸ ENat.natCast_lt_top t, h5 ▸ hQ⟩
    · rw [Finset.mem_union, h3]
      constructor
      · rintro (⟨j, hj, hjk, hv⟩ | hv)
        · exact ⟨j, hj, by omega, hv⟩
        · exact ⟨k + 1, by omega, le_rfl, by rwa [h5, cluster_coe, Finset.mem_coe]⟩
      · rintro ⟨j, hj, hjk, hv⟩
        rcases Nat.le_succ_iff.1 hjk with hjk | rfl
        · exact .inl ⟨j, hj, hjk, hv⟩
        · rw [h5, cluster_coe, Finset.mem_coe] at hv
          exact .inr hv

/-- The first `k` clusters are discovered and the condition `Q` holds at their discovery times if and only if `S_i < ∞` and
`Q (S_i)` holds for `1 ≤ i ≤ k`. -/
theorem AreDiscoveryTimes.discovers_iff (hS : AreDiscoveryTimes β (D : Set (Vertex N)) x S) (k : ℕ) :
    RandomGames.Discovers (mBeta β) D x Q k ↔ ∀ i, 1 ≤ i → i ≤ k → S i < ⊤ ∧ Q (S i).toNat := by
  constructor
  · rintro ⟨t, W, h⟩
    exact (hS.disc h).2.1
  · induction k with
    | zero => exact fun _ ↦ ⟨0, ∅, .zero⟩
    | succ k ih =>
      intro h
      obtain ⟨s, W, h1⟩ := ih fun i hi hik ↦ h i hi (by omega)
      obtain ⟨h2, -, h3⟩ := hS.disc h1
      obtain ⟨h4, h5⟩ := h (k + 1) (by omega) le_rfl
      obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 h4.ne
      have h6 : (S (k + 1)).toNat = t := by rw [← ht, ENat.toNat_natCast]
      have h7 := ht.symm
      rw [hS.succ, iInf_nat_eq_iff, neighbourhood_coe, h2] at h7
      obtain ⟨⟨h8, h9, h10⟩, h11⟩ := h7
      have h12 : RandomGames.IsNext (mBeta β) D x s W t := by
        refine ⟨by exact_mod_cast h8, h9, fun hW ↦ ?_, fun r h13 h14 h15 ↦ ?_⟩
        · obtain ⟨j, hj, hjk, hmem⟩ := (h3 _).1 hW
          exact h10 j hj hjk hmem
        · by_contra hW
          exact h11 r h14 ⟨by exact_mod_cast h13, h15, fun j hj hjk hmem ↦ hW ((h3 _).2 ⟨j, hj, hjk, hmem⟩)⟩
      exact ⟨t, _, h1.succ h12 (h6 ▸ h5)⟩

end Times

end StatementCheck
