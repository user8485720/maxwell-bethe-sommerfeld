import Maxwell
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-! Run `lake env lean Audit.lean` from the project root to audit the library.
Every Lean source under `Maxwell/` must be reachable from the umbrella import.
`CheckTarget.lean` separately checks the unconditional target. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let moduleIndices := env.const2ModIdx
  let projectModules := moduleNames.filter ((`Maxwell).isPrefixOf ·)

  let moduleDir : System.FilePath := "Maxwell"
  unless (← liftIO moduleDir.isDir) do
    throwError "Run Audit.lean from the project root containing the Maxwell source directory"
  let sourcePaths ← liftIO moduleDir.walkDir
  let mut missing := #[]
  for path in sourcePaths do
    if path.extension == some "lean" && !(← liftIO path.isDir) then
      let moduleName ← liftIO (moduleNameOfFileName path none)
      unless projectModules.contains moduleName do
        missing := missing.push s!"{moduleName} ({path})"
  unless missing.isEmpty do
    throwError m!"Maxwell audit cannot cover sources missing from the umbrella import: {missing}"

  let declarations := env.constants.fold (init := #[]) fun found name info =>
    let moduleName := moduleIndices[name]?.bind fun i => moduleNames[i.toNat]?
    if moduleName.any ((`Maxwell).isPrefixOf ·) then found.push info else found
  if declarations.isEmpty then
    throwError "Maxwell audit found no project declarations"

  -- Walk the declaration closure once. Module ownership includes private and
  -- generated declarations whose names are outside the Maxwell namespace.
  let visit : CollectAxioms.M Unit := declarations.forM fun info => CollectAxioms.collect info.name
  let (_, state) := (visit.run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let unexpected := state.axioms.filter fun name => !allowed.contains name
  unless unexpected.isEmpty do
    throwError m!"Maxwell axiom audit failed. Unapproved axioms: {unexpected}"
  logInfo m!"Audited {declarations.size} declarations across {projectModules.size} Maxwell modules. Axioms: {state.axioms}"
