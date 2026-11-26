import MaxwellND
import Lean.Replay
import Lean.Elab.Command

/-! Run `lake env lean Replay.lean` to recheck the compiled declarations.
Start with the pinned Mathlib and three-dimensional Maxwell library, then replay the project's safe kernel declarations in import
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
      if (`MaxwellND).isPrefixOf owner then
        found.insert owner ((found[owner]?.getD {}).insert name info)
      else found
    | none => found
  let mut checked ← liftIO <| importModules #[{ module := `Mathlib }, { module := `Maxwell }] {}
  let mut count := 0
  let mut shared : Array Name := #[]
  let mut omitted : Array Name := #[]
  for moduleName in modules do
    if let some declarations := groups[moduleName]? then
      let fresh := Environment.ofKernelEnv checked.toKernelEnv
      -- Independent elaborations can generate the same simp congruence lemma.
      -- Check its type against the dependency and kernel-check its proof under
      -- a fresh name. Fail closed for every other kind of overlap.
      let mut pending := declarations
      let mut start := fresh
      for (name, info) in declarations.toList do
        if let some prior := fresh.toKernelEnv.find? name then
          match info, prior with
          | .thmInfo thm, .thmInfo old =>
            unless name.getString! == "congr_simp" && thm.levelParams == old.levelParams &&
                thm.type == old.type do
              throwError m!"Unexpected shared theorem {name} in {moduleName}"
            let checkName := Name.str (`MaxwellNDReplay ++ name) "checked"
            match start.addDeclCore 0 (.thmDecl {thm with name := checkName}) none with
            | .ok result => start := result
            | .error err => throwError m!"Rechecking shared {name}: {err.toMessageData {}}"
            pending := pending.erase name
            shared := shared.push name
            count := count + 1
          | _, _ => throwError m!"Unexpected shared declaration {name} in {moduleName}"
      let next ← liftIO <| start.replay pending
      for (name, info) in pending.toList do
        if info.isUnsafe || info.isPartial then
          -- Lean.Replay excludes executable implementations outside the safe kernel.
          omitted := omitted.push name
        else
          unless (fresh.toKernelEnv.find? name).isNone && (next.toKernelEnv.find? name).isSome do
            throwError m!"Replay did not freshly check {name} in {moduleName}"
          count := count + 1
      checked := next
  unless count > 0 && (checked.toKernelEnv.find? ``MaxwellND.threeDimensionalCounterexample).isSome do
    throwError "Replay did not reach the unconditional counterexample theorem"
  unless (checked.toKernelEnv.find? ``MaxwellND.allDimensionsCounterexample).isSome do
    throwError "Replay did not reach the all-dimensional theorem"
  logInfo m!"Rechecked {count} safe MaxwellND declarations in a fresh Mathlib and three-dimensional Maxwell environment. Shared compiler-generated theorems rechecked under fresh names: {shared}. Compiler-only unsafe or partial declarations omitted by Lean.Replay: {omitted}"
