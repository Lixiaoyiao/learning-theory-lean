import Lean
import DT

/-! Read-only dependency test. Walk proof constants, not textual mentions
of theorem names. Every required lemma must be reachable from DT.theorem7. -/
open Lean

private def belongs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => (`DT).isPrefixOf env.header.moduleNames[i.toNat]!

private def children (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let some v := ci.value? (allowOpaque := true) | return #[]
  return v.getUsedConstants.filter (belongs env)

private def paths (env : Environment) (root : Name) : NameMap (List Name) := Id.run do
  let mut found : NameMap (List Name) := {}
  found := found.insert root [root]
  let mut front := #[root]
  repeat
    if front.isEmpty then break
    let mut next := #[]
    for n in front do
      let some ns := found.get? n | continue
      for k in children env n do
        if !found.contains k then
          found := found.insert k (k :: ns)
          next := next.push k
    front := next
  return found

run_elab do
  let root := `DT.theorem7
  let found := paths (← getEnv) root
  let required := #[`DT.lemma4, `DT.lemma15, `DT.Network.lemma8,
    `DT.Scheme.lemma12, `DT.Layout.lemma14, `DT.Scheme.lemma10, `DT.lemma34]
  for k in required do
    let some path := found.get? k | throwError "Missing proof dependency {k}"
    logInfo (String.intercalate " -> " (path.reverse.map toString))
  logInfo m!"All {required.size} requested lemmas occur in the transitive proof dependencies of {root}."
