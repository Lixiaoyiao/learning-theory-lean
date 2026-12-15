import Lean
import DT

/-! Public entry points. Inspect both the types and their transitive axiom sets. -/
#check DT.lemma4
#check DT.lemma15
#check DT.Network.contraction
#check DT.Network.lemma8
#check DT.Network.lemma8_dp
#check DT.Scheme.lemma12
#check DT.Layout.lemma14
#check DT.Scheme.lemma10
#check DT.lemma34
#check DT.Layout.theorem7
#check DT.theorem7
#check DT.theorem7_search
#check DT.promise_gap
#check DT.Layout.FiniteReduction.gap
#check DT.Layout.FiniteReduction.recover_at_inverse
#check DT.Instance.both
#check DT.Star.small_threshold_fails

#print axioms DT.lemma4
#print axioms DT.lemma15
#print axioms DT.Network.contraction
#print axioms DT.Network.lemma8
#print axioms DT.Network.lemma8_dp
#print axioms DT.Scheme.lemma12
#print axioms DT.Layout.lemma14
#print axioms DT.Scheme.lemma10
#print axioms DT.lemma34
#print axioms DT.Layout.theorem7
#print axioms DT.theorem7
#print axioms DT.theorem7_search
#print axioms DT.promise_gap
#print axioms DT.Layout.FiniteReduction.gap
#print axioms DT.Layout.FiniteReduction.recover_at_inverse
#print axioms DT.Instance.both
#print axioms DT.Star.small_threshold_fails

open Lean in
run_elab do
  let env ← getEnv
  let mut declarations : Array Name := #[]
  let mut modules := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`DT).isPrefixOf m then
      modules := modules + 1
      declarations := declarations ++ md.constNames
  if declarations.isEmpty then
    throwError "No DT declarations were found"
  let traverse : CollectAxioms.M Unit := declarations.forM CollectAxioms.collect
  let (_, result) := (traverse.run env).run {}
  for n in result.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected dependency {n}"
  logInfo m!"Axiom audit passed for {modules} modules and {declarations.size} declarations, including private and generated declarations. Union = {result.axioms}"
