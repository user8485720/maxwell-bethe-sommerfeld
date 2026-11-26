import MaxwellND
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Run `lake env lean CheckAllDimensions.lean` from the project root to require a
checked theorem with the exact unconditional target type. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let moduleIndices := env.const2ModIdx
  let target := mkConst ``MaxwellND.AllDimensionsCounterexample
  let proofs := env.constants.fold (init := #[]) fun found name info =>
    let moduleName := moduleIndices[name]?.bind fun i => moduleNames[i.toNat]?
    match info with
    | .thmInfo info =>
      if info.type.consumeMData == target && moduleName.any ((`MaxwellND).isPrefixOf ·) then
        found.push name
      else found
    | _ => found
  if proofs.isEmpty then
    throwError "No checked unconditional theorem has type MaxwellND.AllDimensionsCounterexample"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for proof in proofs do
    let axioms ← collectAxioms proof
    let unexpected := axioms.filter fun name => !allowed.contains name
    unless unexpected.isEmpty do
      throwError m!"Unconditional theorem {proof} uses unapproved axioms: {unexpected}"
    logInfo m!"Checked unconditional theorem: {proof}. Axioms: {axioms}"
