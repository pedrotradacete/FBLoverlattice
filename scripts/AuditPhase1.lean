import FBLOverLattice
import Lean

/-! Check the elaborated Phase I declarations: placeholders must be proof-typed,
not missing mathematical data or elaborator error-recovery terms. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut withPlaceholders : Nat := 0
  for (name, info) in env.constants.toList do
    if (`FBLOverLattice).isPrefixOf name then
      checked := checked + 1
      if let .axiomInfo _ := info then
        throwError "Project axiom: {name}"
      let expressions := #[info.type] ++ (info.value? true).toArray
      let mut hasPlaceholder := false
      for e in expressions do
        if e.hasSyntheticSorry then
          throwError "Synthetic error-recovery placeholder in {name}"
        if (e.find? fun term => match term with
            | .const ``sorryAx levels => levels != [Level.zero]
            | _ => false).isSome then
          throwError "Non-proof placeholder in {name}"
        hasPlaceholder := hasPlaceholder || e.hasSorry
      if hasPlaceholder then
        withPlaceholders := withPlaceholders + 1
  logInfo <| m!"Phase I integrity audit passed: {checked} elaborated declarations checked; " ++
    m!"{withPlaceholders} directly contain proof placeholders; no project axioms, " ++
    m!"non-proof placeholders, or synthetic placeholders."
