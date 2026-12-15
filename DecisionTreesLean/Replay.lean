import Lean
import LeanChecker.Replay

/-! Command-line verification. Replay every project module as a single set
of declarations against the external imports only, using LeanChecker.
Invoke with the project modules on LEAN_PATH, e.g. lake env lean --run Replay.lean. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo : List Name := [`DT]
  let mut seen : NameSet := {}
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut compiled := 0
  repeat
    match todo with
    | [] => break
    | m :: tail =>
      todo := tail
      if seen.contains m then continue
      seen := seen.insert m
      let file ← findOLean m
      let parts ← readModuleDataParts #[file]
      let some (data, _) := parts[0]? | throw <| IO.userError s!"Empty file for {m}"
      if data.isModule then throw <| IO.userError s!"Unexpected split module {m}"
      for dep in data.imports do
        if (`DT).isPrefixOf dep.module then
          todo := dep.module :: todo
        else if !imports.any (fun t => t.module == dep.module) then
          imports := imports.push dep
      for name in data.constNames, decl in data.constants do
        if decl.isUnsafe || decl.isPartial then
          compiled := compiled + 1
          IO.println s!"Compiler auxiliary in {m}: {name}"
        if let some prior := decls[name]? then
          if prior.type != decl.type then throw <| IO.userError s!"Conflicting declaration types: {name}"
          IO.println s!"Repeated equation name with equal type in {m}: {name}"
        decls := decls.insert name decl
  if decls.isEmpty then throw <| IO.userError "Missing declarations"
  let base ← importModules imports {}
  for m in base.header.moduleNames do
    if (`DT).isPrefixOf m then throw <| IO.userError s!"Unexpected prior import {m}"
  IO.println s!"Project constants: {decls.size}. Compiler-generated unsafe/partial entries skipped by LeanChecker: {compiled}."
  discard <| base.replay' decls
  IO.println "Kernel replay passed using only external imports as the starting environment."
