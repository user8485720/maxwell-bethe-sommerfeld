import Maxwell
import Lean.Replay
import Lean.Elab.Command

/-! Run `lake env lean Replay.lean` to recheck the compiled declarations.
Start with the pinned Mathlib, then replay the project's safe kernel declarations in import
order. Each subsequent module sees only declarations already checked.
Module boundaries keep equally named private helpers in different files
distinct in the elaborator's lookup table. -/

open Lean Elab Command

run_cmd do
  let source ← getEnv
  let modules := source.header.moduleNames
  let owners := source.const2ModIdx
  let groups := source.constants.fold
      (init := ({} : Std.HashMap Name (Std.HashMap Name ConstantInfo))) fun found name info =>
    match owners[name]?.bind (fun i => modules[i.toNat]?) with
    | some owner =>
      if (`Maxwell).isPrefixOf owner then
        found.insert owner ((found[owner]?.getD {}).insert name info)
      else found
    | none => found
  let mut checked ← liftIO <| importModules #[{ module := `Mathlib }] {}
  let mut count := 0
  let mut omitted : Array Name := #[]
  for moduleName in modules do
    if let some declarations := groups[moduleName]? then
      let fresh := Environment.ofKernelEnv checked.toKernelEnv
      let next ← liftIO <| fresh.replay declarations
      for (name, info) in declarations.toList do
        if info.isUnsafe || info.isPartial then
          -- Lean.Replay excludes executable implementations outside the safe kernel.
          omitted := omitted.push name
        else
          unless (fresh.toKernelEnv.find? name).isNone && (next.toKernelEnv.find? name).isSome do
            throwError m!"Replay did not freshly check {name} in {moduleName}"
          count := count + 1
      checked := next
  unless count > 0 && (checked.toKernelEnv.find? ``Maxwell.continuousDielectricCounterexample).isSome do
    throwError "Replay did not reach the unconditional counterexample theorem"
  logInfo m!"Rechecked {count} safe Maxwell declarations in a fresh Mathlib environment. Compiler-only unsafe or partial declarations omitted by Lean.Replay: {omitted}"
