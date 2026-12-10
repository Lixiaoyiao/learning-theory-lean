import A4RiskStageDecisionRelabeling

/-! Pull back a predictor along the actual maps on decision keys.
The same output represents success in both presentations. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4SectionRisk

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The three readouts used by a prediction at corresponding records:
the two observation records and the common true label. -/
structure MatchingDecisionReadouts (D : B) (a b : ModelRiskCutNames B)
    (keys t u s s' x p p' y : bSet B) : Prop where
  leftObs : D ≤ p ∈ᴮ a.obsCarrier
  rightObs : D ≤ p' ∈ᴮ b.obsCarrier
  leftLabel : D ≤ y ∈ᴮ a.labelCarrier
  rightLabel : D ≤ y ∈ᴮ b.labelCarrier
  leftObsLookup : D ≤ bSet.pair (bSet.pair t (bSet.pair s x)) p ∈ᴮ a.obsGraph
  rightObsLookup : D ≤ bSet.pair (bSet.pair u (bSet.pair s' x)) p' ∈ᴮ b.obsGraph
  leftLabelLookup : D ≤ bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ a.labelGraph
  rightLabelLookup : D ≤ bSet.pair (bSet.pair u (bSet.pair s' x)) y ∈ᴮ b.labelGraph
  keyLookup : D ≤ bSet.pair (bSet.pair (bSet.pair s' x) p') (bSet.pair (bSet.pair s x) p) ∈ᴮ keys

structure StageDecisionKeyConversion (G : B) (a b : ModelRiskCutNames B)
    (R : TrainingRowLink G a.training b.training) (back : bSet B → bSet B) (keys : bSet B) : Prop where
  graph : G ≤ bSet.is_func' (decisionCarrier b.training b.testing b.obsCarrier)
    (decisionCarrier a.training a.testing a.obsCarrier) keys
  test : G ≤ a.testing =ᴮ b.testing
  labels : a.labelCarrier = b.labelCarrier
  leftObs : G ≤ bSet.is_func a.obsGraph
  rightObs : G ≤ bSet.is_func b.obsGraph
  leftLabel : G ≤ bSet.is_func a.labelGraph
  rightLabel : G ≤ bSet.is_func b.labelGraph
  readouts : ∀ (D : B) (s s' u x : bSet B), D ≤ G → D ≤ s ∈ᴮ a.training → D ≤ s' ∈ᴮ b.training →
    D ≤ R.related s s' → D ≤ u ∈ᴮ b.targets → D ≤ x ∈ᴮ a.testing →
    ∃ p p' y, MatchingDecisionReadouts D a b keys (back u) u s s' x p p' y

set_option maxHeartbeats 2200000 in
theorem StageDecisionKeyConversion.convertRule {G : B} {a b : ModelRiskCutNames B}
    {R : TrainingRowLink G a.training b.training} {back : bSet B → bSet B} {keys : bSet B}
    (h : StageDecisionKeyConversion G a b R back keys)
    (hTest : G ≤ a.testMeasure =ᴮ b.testMeasure)
    (D : B) (f : bSet B) (hD : D ≤ G)
    (hf : D ≤ ruleGraphValue f a.training a.testing a.obsCarrier a.labelCarrier) :
    ∃ g : bSet B, (D ≤ ruleGraphValue g b.training b.testing b.obsCarrier b.labelCarrier) ∧
      ∀ u : bSet B, let E := D ⊓ (u ∈ᴮ b.targets)
      TargetTestRelabeling a b (R.restrict (inf_le_left.trans hD : E ≤ G)) f g (back u) u := by
  rw [ruleGraphValue_eq_is_func'] at hf
  let f' := namedDecisionRulePullback (hD.trans h.graph) hf
  have hF : D ≤ ruleGraphValue f' b.training b.testing b.obsCarrier b.labelCarrier := by
    rw [ruleGraphValue_eq_is_func',← h.labels]
    exact namedDecisionRulePullback_typed (hD.trans h.graph) hf
  refine ⟨f',hF,fun u => ?_⟩
  let E := D ⊓ (u ∈ᴮ b.targets)
  have hEG : E ≤ G := inf_le_left.trans hD
  have hSection (C : B) (s s' U : bSet B) (hCE : C ≤ E) (hs : C ≤ s ∈ᴮ a.training)
      (hs' : C ≤ s' ∈ᴮ b.training) (hr : C ≤ R.related s s') :
      C ⊓ stageTestSection a f (back u) s U = C ⊓ stageTestSection b f' u s' U := by
    have hCG := hCE.trans hEG
    apply stageTestSection_eq_on f f' (back u) u s s' (hCG.trans h.test) _ U
    intro x
    let L := C ⊓ (x ∈ᴮ a.testing)
    have hLC : L ≤ C := inf_le_left
    have hLG := hLC.trans hCG
    have hx : L ≤ x ∈ᴮ a.testing := inf_le_right
    have hx' : L ≤ x ∈ᴮ b.testing := bSet.mem_congr bSet.bv_refl (hLG.trans h.test) hx
    obtain ⟨p,p',y,hR⟩ := h.readouts L s s' u x hLG (hLC.trans hs) (hLC.trans hs') (hLC.trans hr)
      (hLC.trans (hCE.trans inf_le_right)) hx
    exact (pulledDecisionRule_success_eq b a keys f (hD.trans h.graph) hf
      (hLC.trans (hCE.trans inf_le_left)) u (back u) s' s x p' p y
      (hLG.trans h.rightObs) (hLG.trans h.leftObs) (hLG.trans h.rightLabel) (hLG.trans h.leftLabel)
      (hLC.trans hs') (hLC.trans hs) hx' hx hR.rightObs hR.leftObs hR.rightLabel hR.leftLabel
      hR.rightObsLookup hR.leftObsLookup hR.rightLabelLookup hR.leftLabelLookup hR.keyLookup).symm
  exact ⟨hSection,fun C s s' p hCE hs hs' hr =>
    stageTestProbability_eq_on f f' (back u) u s s' (hCE.trans (hEG.trans hTest))
      (fun U => hSection C s s' U hCE hs hs' hr) p⟩

/-- The mixed-name correspondence between records induced by two
genuine inverse graphs. -/
def trainingRowLink_of_inverse {G : B} {S T f g : bSet B}
    (hf : G ≤ bSet.is_function S T f) (hg : G ≤ bSet.is_function T S g)
    (inv : ∀ s t : bSet B, (bSet.pair s t ∈ᴮ f) = (bSet.pair t s ∈ᴮ g)) :
    TrainingRowLink G S T := by
  refine ⟨fun s t => bSet.pair s t ∈ᴮ f,fun D s hD hs => A4CH.namedFunction_value_exists (hD.trans hf) hs,?_⟩
  intro D t hD ht
  obtain ⟨s,hs,hg'⟩ := A4CH.namedFunction_value_exists (hD.trans hg) ht
  exact ⟨s,hs,hg'.trans_eq (inv s t).symm⟩

#print axioms StageDecisionKeyConversion.convertRule
#print axioms trainingRowLink_of_inverse
end A4SectionRisk
