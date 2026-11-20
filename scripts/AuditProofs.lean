import FBLOverLattice
import Lean

/-! Strict Phase II audit, including private and compiler-generated declarations.
The diagnostic references to forbidden axioms in this file are not proof terms. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut unfinished : Array Name := #[]
  for (name, info) in env.constants.toList do
    if (`FBLOverLattice).isPrefixOf name ||
        name.toString.startsWith "_private.FBLOverLattice" then
      checked := checked + 1
      if let .axiomInfo _ := info then
        throwError "Project axiom: {name}"
      for ex in #[info.type] ++ (info.value? true).toArray do
        if ex.hasSyntheticSorry then
          throwError "Synthetic error-recovery term in {name}"
      let axioms ← Lean.collectAxioms name
      if axioms.contains ``sorryAx then
        unfinished := unfinished.push name
      for axiomName in axioms do
        unless #[``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains axiomName do
          throwError "Unexpected axiom {axiomName} in {name}"
  if unfinished.isEmpty then
    logInfo m!"Phase II audit passed: {checked} declarations, no proof placeholders or custom axioms."
  else
    logInfo m!"Declarations with unfinished transitive dependencies: {unfinished}"
    throwError "Phase II audit failed: {unfinished.size} of {checked} declarations depend on an unfinished proof."

#print axioms FBLOverLattice.exists_unique_lift
#print axioms FBLOverLattice.unique_free
#print axioms FBLOverLattice.norm_equiv_freeNorm
#print axioms FBLOverLattice.exists_functionModel_isomorphism
#print axioms FBLOverLattice.exists_AM_representation
#print axioms FBLOverLattice.strongNakano_iff_endpoints
#print axioms FBLOverLattice.density_FBL
#print axioms FBLOverLattice.countablyOrderBounded_of_orderDense_FVL
#print axioms FBLOverLattice.projectionBand_trivial
#print axioms FBLOverLattice.quasiInteriorPoint_iff
#print axioms FBLOverLattice.induced_surjective
#print axioms FBLOverLattice.exists_opposite_isometry
