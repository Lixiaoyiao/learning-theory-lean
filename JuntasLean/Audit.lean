import Juntas
import Lean.Util.CollectAxioms

/-! Batch form of #print axioms over every constant of every imported
Juntas module, including private definitions and compiler-generated
lemmas. The visited set is shared to avoid re-traversing mathlib. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut nmods := 0
  let mut nthms := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`Juntas).isPrefixOf m && m != `Juntas then
      nmods := nmods + 1
      roots := roots ++ md.constNames
      for c in md.constants do
        if let .thmInfo _ := c then nthms := nthms + 1
  if roots.isEmpty then throwError "no Juntas declarations found"
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "unexpected axiom dependency: {a}"
  logInfo m!"Checked {nmods} modules, {roots.size} declarations ({nthms} kernel theorems including generated lemmas)."
  logInfo m!"Axiom dependencies: {s.axioms}"
