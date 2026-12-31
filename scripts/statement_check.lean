import Lean
import RandomGames
import StatementCheck

/-! Checks of the restatements in `StatementCheck/`, run by `scripts/check_statements.sh`.

The definitions in `StatementCheck/Definitions.lean` are written in terms of Mathlib: every constant that
occurs in them is declared in this file, in Mathlib or in the core library of Lean.

For each restatement of a theorem, lemma or example of the paper:

* every constant that occurs in the statement is declared in `StatementCheck/Definitions.lean`, in Mathlib
  or in the core library of Lean; in particular no definition of the library `RandomGames` occurs in it;
* the corresponding theorem of the library occurs in its proof, or in the proof of an auxiliary lemma
  of `StatementCheck/` that is used in it;
* the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

For each result of the paper, the list `structureOfProofs` contains the results that its proof in the paper
uses. The script checks that the Lean proof uses the corresponding theorems of the library.

That the statement says the same as the paper is not checked here, see `docs/STATEMENT.md`. -/

open Lean Elab Command

/-- The restatements and the theorems of the library from which they are obtained. -/
def restatements : List (Name × List Name) :=
  [(`StatementCheck.theorem_1_3, [`RandomGames.summable_not_hitsPNEFirst,
      `RandomGames.ae_eventually_hitsPNEFirst]),
   (`StatementCheck.assumption_formulations, []),
   (`StatementCheck.theorem_1_3_conditional, [`StatementCheck.theorem_1_3]),
   (`StatementCheck.coupling, [`RandomGames.pr_coupled_eq, `RandomGames.cluster_coupledPercolation]),
   (`StatementCheck.lemma_2_2, [`RandomGames.expSmall_largestCluster_ne]),
   (`StatementCheck.lemma_2_3, [`RandomGames.expSmall_ball_sdiff]),
   (`StatementCheck.lemma_2_4, [`RandomGames.expSmall_isAbs_inter_toZero]),
   (`StatementCheck.lemma_2_5, [`RandomGames.expSmall_isAbs_large]),
   (`StatementCheck.lemma_3_3, [`RandomGames.expSmall_not_discovers]),
   (`StatementCheck.lemma_3_4_corrected, [`RandomGames.pr_not_isPNE_le,
      `RandomGames.expSmall_comparisonConst, `RandomGames.expSmall_not_uncrowded]),
   (`StatementCheck.lemma_3_5, [`RandomGames.expSmall_not_only_equilibria]),
   (`StatementCheck.lemma_3_6, [`RandomGames.mul_annealed_arrivesGood_le,
      `RandomGames.expSmall_zero_mem_nearSet]),
   (`StatementCheck.lemma_3_7, [`RandomGames.slice_inter_ae_eq, `RandomGames.le_cond_of_slice_le]),
   (`StatementCheck.simpleWalk_isAdmissible, []),
   (`StatementCheck.biasedWalk_isAdmissible, []),
   (`StatementCheck.exists_alpha_eq, []),
   (`StatementCheck.exists_percolation, []),
   (`StatementCheck.exists_process, [`RandomGames.clocksLaw_cylinder_succ]),
   (`StatementCheck.exists_construction, [`RandomGames.clocksLaw_cylinder_walk])]

/-- The results of the paper, and the theorems of the library for the results on which their proofs depend. -/
def structureOfProofs : List (Name × List Name) :=
  [-- Lemma 2.3 uses the percolation and Lemma 2.2
   (`RandomGames.expSmall_ball_sdiff, [`RandomGames.expSmall_ball_sdiff_largestCluster,
      `RandomGames.expSmall_largestCluster_ne, `RandomGames.cluster_coupledPercolation]),
   -- Lemma 2.4 uses Lemma 2.3, (2.9), (2.11) and (2.13)
   (`RandomGames.expSmall_isAbs_inter_toZero, [`RandomGames.expSmall_ball_sdiff, `RandomGames.isAbs_fromZero,
      `RandomGames.expSmall_card_pneSet_le, `RandomGames.pr_no_good_le]),
   -- Lemma 2.5 uses Lemmas 2.3 and 2.4
   (`RandomGames.expSmall_isAbs_large, [`RandomGames.expSmall_ball_sdiff,
      `RandomGames.expSmall_isAbs_inter_toZero]),
   -- Lemma 3.3 uses Lemmas 2.3, 2.4 and 2.5 and the number of the PNEs
   (`RandomGames.expSmall_not_discovers, [`RandomGames.expSmall_ball_sdiff,
      `RandomGames.expSmall_isAbs_inter_toZero, `RandomGames.expSmall_isAbs_large,
      `RandomGames.expSmall_card_pneSet_le]),
   -- Lemma 3.5 uses Lemma 3.3 and the corrected version of Lemma 3.4
   (`RandomGames.expSmall_not_only_equilibria, [`RandomGames.expSmall_not_discovers,
      `RandomGames.pr_not_isPNE_le]),
   -- Lemma 3.6 uses (3.19), (3.20) and Lemma 3.7(ii) for a product space
   (`RandomGames.mul_annealed_arrivesGood_le, [`RandomGames.arrivesGood_reorient,
      `RandomGames.ProbVec.pr_mul_pr_le, `RandomGames.mul_annealed_arrivesAt_le]),
   -- Theorem 1.3 uses Lemmas 2.5, 3.5 and 3.6
   (`StatementCheck.theorem_1_3, [`RandomGames.expSmall_isAbs_large,
      `RandomGames.expSmall_not_only_equilibria, `RandomGames.mul_annealed_arrivesGood_le])]

/-- The module in which the constant is declared. -/
def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- The constants in the proof of `r`, and those in the proofs of the auxiliary lemmas of the libraries in the
list `roots`. -/
partial def usedConstants (env : Environment) (roots : List Name) (r : Name) (seen : NameSet := {}) : NameSet :=
  match env.find? r with
  | some (.thmInfo info) => info.value.getUsedConstants.foldl (init := seen) fun seen c ↦
      if seen.contains c then seen
      else if roots.contains (moduleOf env c).getRoot then usedConstants env roots c (seen.insert c)
      else seen.insert c
  | _ => seen

/-- The constant is declared in Mathlib, in Lean or in the file with the definitions. -/
def isAllowed (env : Environment) (c : Name) : Bool :=
  moduleOf env c == `StatementCheck.Definitions ||
    [`Init, `Std, `Mathlib].contains (moduleOf env c).getRoot

run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut failures : Array MessageData := #[]
  -- the definitions
  let some i := env.header.moduleNames.idxOf? `StatementCheck.Definitions
    | throwError "there is no module StatementCheck.Definitions"
  let mut definitions := 0
  for c in env.header.moduleData[i]!.constNames do
    let some info := env.find? c | continue
    definitions := definitions + 1
    for d in info.getUsedConstantsAsSet do
      unless isAllowed env d do
        failures := failures.push m!"the definition {c} contains {d}, which is declared neither in \
          Lean nor in Mathlib"
  if definitions == 0 then throwError "there are no definitions"
  -- the restatements
  for (r, ts) in restatements do
    match env.find? r with
    | some (.thmInfo info) =>
      for c in info.type.getUsedConstants do
        unless isAllowed env c do
          failures := failures.push m!"{r}: the statement contains {c}, which is declared neither in \
            Lean, nor in Mathlib, nor in StatementCheck/Definitions.lean"
      let used := usedConstants env [`StatementCheck] r
      for t in ts do
        -- the theorem can also be used in the proof of another theorem of the library
        unless used.contains t || (usedConstants env [`StatementCheck, `RandomGames] r).contains t do
          failures := failures.push m!"{r}: the proof does not use {t}"
      for a in ← liftCoreM (collectAxioms r) do
        unless standard.contains a do failures := failures.push m!"{r}: uses the axiom {a}"
    | _ => failures := failures.push m!"{r}: no such theorem"
  -- the structure of the proofs
  for (r, ts) in structureOfProofs do
    let used := usedConstants env [`StatementCheck, `RandomGames] r
    for t in ts do
      unless used.contains t do failures := failures.push m!"the proof of {r} does not use {t}"
  if failures.isEmpty then
    logInfo m!"RESTATEMENTS OK ({restatements.length} statements in terms of Mathlib and \
      StatementCheck/Definitions.lean, proved from the library, standard axioms)"
    logInfo m!"STRUCTURE OK (the proofs of {structureOfProofs.length} results use the results on which \
      they depend in the paper)"
  else
    throwError MessageData.joinSep failures.toList "\n"
