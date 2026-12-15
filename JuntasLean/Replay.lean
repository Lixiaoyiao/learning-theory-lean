import LeanChecker.Replay
import Lean.Util.Path

/-! An additional kernel pass. Read only the project's stored
declarations and their dependency names. Construct a new environment
containing just the external dependencies. The replay function provided by LeanChecker
asks the Lean kernel to check the declarations in dependency order.
No project module is imported into that base environment. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (root, _) ← readModuleData (← findOLean `Juntas)
  let mut deps : Array Import := #[]
  let mut seen : NameSet := {}
  let mut included : NameSet := {}
  let mut defs : Std.HashMap Name ConstantInfo := {}
  let mut nMods := 0
  let mut duplicates := 0
  let mut skipped := 0
  let mut nThms := 0
  for im in root.imports do
    unless (`Juntas).isPrefixOf im.module do continue
    included := included.insert im.module
  for im in root.imports do
    unless included.contains im.module do continue
    let (md, _) ← readModuleData (← findOLean im.module)
    nMods := nMods + 1
    for imp in md.imports do
      if (`Juntas).isPrefixOf imp.module then
        unless included.contains imp.module do
          throw (IO.userError s!"Top-level import list omits {imp.module}")
      else if !seen.contains imp.module then
        deps := deps.push imp
        seen := seen.insert imp.module
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"Project declares an axiom {ci.name}")
      -- A lazily generated equation theorem can be emitted in
      -- several downstream modules. Compare both type and body.
      if let some old := defs[ci.name]? then
        unless old.type == ci.type && old.value? == ci.value? do
          throw (IO.userError s!"Conflicting declarations {ci.name}")
        duplicates := duplicates + 1
        continue
      if let .thmInfo _ := ci then nThms := nThms + 1
      defs := defs.insert ci.name ci
  if nMods == 0 || nThms == 0 then throw (IO.userError "Empty replay")
  IO.println s!"Replaying {defs.size} declarations from {nMods} modules, including {nThms} theorems."
  IO.println s!"Identical duplicate declarations counted once: {duplicates}."
  IO.println s!"Skipped unsafe or partial compiler declarations: {skipped}."
  let baseEnv ← importModules deps {} 0
  for m in baseEnv.header.moduleNames do
    if (`Juntas).isPrefixOf m then
      throw (IO.userError s!"Project module in base environment: {m}")
  let checked ← baseEnv.replay' defs
  for (n, _) in defs.toList do
    unless (checked.toKernelEnv.find? n).isSome do throw (IO.userError s!"Declaration absent after replay: {n}")
  IO.println "Kernel replay passed."
