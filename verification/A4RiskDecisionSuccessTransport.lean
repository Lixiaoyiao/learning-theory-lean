import A4ActualSuccessSections
import A4RiskRuleGraphPullback
import A4NamedPairedMap

/-! A real rule conversion preserves the test loss at matching
training records and targets. -/

open Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4SectionRisk
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Convert decision keys by a training and an observation conversion,
leaving the test example itself unchanged. -/
def namedDecisionKeyMap (S S' X A A' training observation : bSet B) : bSet B :=
  A4CH.namedPairedMap (bSet.prod S X) A (bSet.prod S' X) A'
    (A4CH.namedPairedMap S X S' X training (A4CH.namedIdentityMap X)) observation

theorem namedDecisionKeyMap_is_function {G : B} {S S' X A A' training observation : bSet B}
    (hTrain : G ≤ bSet.is_function S S' training) (hObs : G ≤ bSet.is_function A A' observation) :
    G ≤ bSet.is_function (decisionCarrier S X A) (decisionCarrier S' X A')
      (namedDecisionKeyMap S S' X A A' training observation) :=
  A4CH.namedPairedMap_is_function (A4CH.namedPairedMap_is_function hTrain (le_top.trans (A4CH.namedIdentityMap_is_function X))) hObs

theorem namedDecisionKeyMap_evaluates {D : B} {S S' X A A' training observation s s' x a a' : bSet B}
    (hs : D ≤ s ∈ᴮ S) (hs' : D ≤ s' ∈ᴮ S')
    (hx : D ≤ x ∈ᴮ X) (ha : D ≤ a ∈ᴮ A) (ha' : D ≤ a' ∈ᴮ A')
    (hTrain : D ≤ bSet.pair s s' ∈ᴮ training) (hObs : D ≤ bSet.pair a a' ∈ᴮ observation) :
    D ≤ bSet.pair (bSet.pair (bSet.pair s x) a) (bSet.pair (bSet.pair s' x) a') ∈ᴮ
      namedDecisionKeyMap S S' X A A' training observation :=
  A4CH.namedPairedMap_evaluates (bSet.prod_mem hs hx) ha (bSet.prod_mem hs' hx) ha'
    (A4CH.namedPairedMap_evaluates hs hx hs' hx hTrain (A4CH.namedIdentityMap_pair hx)) hObs

set_option maxHeartbeats 850000 in
theorem pulledDecisionRule_success_eq {G D : B} (d e : ModelRiskCutNames B)
    (keys rule : bSet B)
    (convert : G ≤ bSet.is_func' (decisionCarrier d.training d.testing d.obsCarrier)
      (decisionCarrier e.training e.testing e.obsCarrier) keys)
    (hRule : G ≤ bSet.is_func' (decisionCarrier e.training e.testing e.obsCarrier) e.labelCarrier rule)
    (hDG : D ≤ G) (t t' s s' x a a' y : bSet B)
    (hObs : D ≤ bSet.is_func d.obsGraph) (hObs' : D ≤ bSet.is_func e.obsGraph)
    (hLab : D ≤ bSet.is_func d.labelGraph) (hLab' : D ≤ bSet.is_func e.labelGraph)
    (hs : D ≤ s ∈ᴮ d.training) (hs' : D ≤ s' ∈ᴮ e.training)
    (hx : D ≤ x ∈ᴮ d.testing) (hx' : D ≤ x ∈ᴮ e.testing)
    (ha : D ≤ a ∈ᴮ d.obsCarrier) (ha' : D ≤ a' ∈ᴮ e.obsCarrier)
    (hy : D ≤ y ∈ᴮ d.labelCarrier) (hy' : D ≤ y ∈ᴮ e.labelCarrier)
    (hObsAt : D ≤ bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ d.obsGraph)
    (hObsAt' : D ≤ bSet.pair (bSet.pair t' (bSet.pair s' x)) a' ∈ᴮ e.obsGraph)
    (hLabAt : D ≤ bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ d.labelGraph)
    (hLabAt' : D ≤ bSet.pair (bSet.pair t' (bSet.pair s' x)) y ∈ᴮ e.labelGraph)
    (hLink : D ≤ bSet.pair (bSet.pair (bSet.pair s x) a) (bSet.pair (bSet.pair s' x) a') ∈ᴮ keys) :
    D ⊓ successAtValue (namedDecisionRulePullback convert hRule)
      d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x =
    D ⊓ successAtValue rule e.obsGraph e.labelGraph e.obsCarrier e.labelCarrier t' s' x := by
  let k := bSet.pair (bSet.pair s x) a
  let k' := bSet.pair (bSet.pair s' x) a'
  have hk : D ≤ k ∈ᴮ decisionCarrier d.training d.testing d.obsCarrier := bSet.prod_mem (bSet.prod_mem hs hx) ha
  have hk' : D ≤ k' ∈ᴮ decisionCarrier e.training e.testing e.obsCarrier := bSet.prod_mem (bSet.prod_mem hs' hx') ha'
  have hTotal : D ≤ ⨆ z : bSet B, (z ∈ᴮ e.labelCarrier) ⊓ (bSet.pair k' z ∈ᴮ rule) :=
    (le_inf (hDG.trans ((hRule.trans inf_le_right).trans (iInf_le _ k'))) hk').trans bv_imp_elim
  obtain ⟨z,hz⟩ := bSet.exists_convert hTotal (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  have hLookup : D ≤ bSet.pair k z ∈ᴮ namedDecisionRulePullback convert hRule :=
    namedDecisionRulePullback_reverse convert hRule hk hk' (hz.trans inf_le_left) hLink (hz.trans inf_le_right)
  have hLeft := successAtValue_eq_of_graph_values (namedDecisionRulePullback convert hRule)
    d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x a y z hObs hLab
    (hDG.trans ((namedDecisionRulePullback_typed convert hRule).trans inf_le_left)) ha hy hObsAt hLabAt hLookup
  have hRight := successAtValue_eq_of_graph_values rule e.obsGraph e.labelGraph e.obsCarrier e.labelCarrier
    t' s' x a' y z hObs' hLab' (hDG.trans (hRule.trans inf_le_left)) ha' hy' hObsAt' hLabAt' (hz.trans inf_le_right)
  exact hLeft.trans hRight.symm

#print axioms namedDecisionKeyMap_is_function
#print axioms pulledDecisionRule_success_eq
end A4SectionRisk
