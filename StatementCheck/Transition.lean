module

public import StatementCheck.Hypercube

/-! # Auxiliary lemmas on the oriented edges of a game

The neighbours of a vertex, and the numbers of the outward and the inward directed edges. They are used in the proofs that
the examples satisfy Assumption 1.2. -/

@[expose] public section

open scoped Classical

namespace StatementCheck

variable {N : ℕ}

theorem adj_of_mem_orientedEdges {g : Fin N → Vertex N → ℝ} {x y : Vertex N} (h : (x, y) ∈ orientedEdges g) :
    Adj x y := by
  rw [orientedEdges_eq] at h
  exact adj_iff.2 (RandomGames.Arc.adj h)

theorem adj_symm {x y : Vertex N} (h : Adj x y) : Adj y x := by rwa [Adj, hammingDist_comm]

theorem card_adj (x : Vertex N) : (Finset.univ.filter fun y ↦ Adj x y).card = N := by
  have h1 : (Finset.univ.filter fun y ↦ Adj x y) = Finset.univ.image fun i ↦ RandomGames.Profile.flip x i := by
    ext y
    rw [Finset.mem_filter, Finset.mem_image, adj_iff]
    exact ⟨fun ⟨_, i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi.symm⟩, fun ⟨i, _, hi⟩ ↦ ⟨Finset.mem_univ y, i, hi.symm⟩⟩
  rw [h1, Finset.card_image_of_injective _ (RandomGames.Profile.flip_injective x), Finset.card_univ, Fintype.card_fin]

theorem pneSet_congr {g g' : Fin N → Vertex N → ℝ} {x : Vertex N}
    (h : ∀ y, Adj x y → ((x, y) ∈ orientedEdges g ↔ (x, y) ∈ orientedEdges g') ∧
      ((y, x) ∈ orientedEdges g ↔ (y, x) ∈ orientedEdges g')) :
    x ∈ pneSet (orientedEdges g) ↔ x ∈ pneSet (orientedEdges g') := by
  refine forall_congr' fun y ↦ ?_
  by_cases hy : Adj x y
  · exact not_congr (h y hy).1
  · exact iff_of_true (fun h ↦ hy (adj_of_mem_orientedEdges h)) fun h ↦ hy (adj_of_mem_orientedEdges h)

theorem outDegree_eq (g : Fin N → Vertex N → ℝ) (x : Vertex N) :
    ({z | (x, z) ∈ orientedEdges g}.ncard : ℝ) = ∑ y, if (x, y) ∈ orientedEdges g then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, ← Set.ncard_coe_finset]
  simp

theorem inDegree_eq (g : Fin N → Vertex N → ℝ) (x : Vertex N) :
    ({z | (z, x) ∈ orientedEdges g}.ncard : ℝ) = ∑ y, if (y, x) ∈ orientedEdges g then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, ← Set.ncard_coe_finset]
  simp

/-- An edge has at most one orientation. -/
theorem not_mem_of_mem_orientedEdges {g : Fin N → Vertex N → ℝ} {x y : Vertex N} (h : (x, y) ∈ orientedEdges g) :
    (y, x) ∉ orientedEdges g := by
  rw [orientedEdges_eq] at h ⊢
  exact RandomGames.Arc.asymm h

/-- The simple random walk on the hypercube, stopped at the PNEs, for an arbitrary set of oriented edges. -/
theorem isAdmissible_simpleWalk (hN : 1 ≤ N) (H : Set (Vertex N × Vertex N)) : IsAdmissible 1 1 H (simpleWalk H) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hxy _ ↦ ?_⟩
  · rw [simpleWalk]
    split_ifs <;> positivity
  · by_cases hx : x ∈ pneSet H
    · simp [simpleWalk, hx]
    · simp only [simpleWalk, hx, if_false]
      rw [← Finset.sum_filter, Finset.sum_const, card_adj, nsmul_eq_mul]
      field_simp
  · simp [simpleWalk, hx]
  · by_contra hcon
    exact hy (by simp [simpleWalk, hx, hcon])
  · simp only [simpleWalk, hx, if_false, hxy, if_true]
    rw [one_mul, Real.rpow_neg_one]

end StatementCheck
