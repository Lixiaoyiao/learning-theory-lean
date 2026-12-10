import A4RiskTrainingEventTransport

/-! A typed conversion of predictors and the associated training and test
laws transfer per-rule measurability and the exact probability grid. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4SectionRisk

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def TrainingRowLink.restrict {G D : B} {S T : bSet B} (R : TrainingRowLink G S T) (hD : D ≤ G) :
    TrainingRowLink D S T :=
  ⟨R.related, fun E s hE => R.forth E s (hE.trans hD), fun E t hE => R.back E t (hE.trans hD)⟩

theorem TrainingEventsForward.restrict {G D : B} {a b : ModelRiskCutNames B}
    {R : TrainingRowLink G a.training b.training} (events : TrainingEventsForward a b R) (hD : D ≤ G) :
    TrainingEventsForward a b (R.restrict hD) :=
  ⟨fun E s hE => events.move E s (hE.trans hD)⟩

theorem GridTraceAgreement.restrict {G D : B} {a b : ModelRiskCutNames B}
    (h : GridTraceAgreement G a b) (hD : D ≤ G) :
    GridTraceAgreement D a b :=
  ⟨hD.trans h.reals,hD.trans h.order,hD.trans h.successor,hD.trans h.weightedAddition,
    hD.trans h.natZero,hD.trans h.realZero,hD.trans h.margin⟩

/-- A predictor is evaluated in both presentations of a target with the
same success section, and corresponding training events have the same law. -/
structure StageDecisionRelabeling (G : B) (a b : ModelRiskCutNames B)
    (R : TrainingRowLink G a.training b.training) (back : bSet B → bSet B) : Prop where
  targets : ∀ u : bSet B, G ⊓ (u ∈ᴮ b.targets) ≤ back u ∈ᴮ a.targets
  trainForward : TrainingEventsForward a b R
  trainBack : TrainingEventsForward b a R.symm
  trainFunction : G ≤ bSet.is_function a.trainComplete a.reals a.trainMeasure
  trainFunction' : G ≤ bSet.is_function b.trainComplete b.reals b.trainMeasure
  trainNull : G ≤ a.trainNull ⊆ᴮ a.trainComplete
  testComplete : G ≤ a.testComplete =ᴮ b.testComplete
  floor : G ≤ a.floor =ᴮ b.floor
  less : G ≤ a.realRatLess =ᴮ b.realRatLess
  cut : CutThresholdAgreement G a b
  grid : GridTraceAgreement G a b
  convert : ∀ (D : B) (f : bSet B) (hD : D ≤ G),
    D ≤ ruleGraphValue f a.training a.testing a.obsCarrier a.labelCarrier →
    ∃ g : bSet B, (D ≤ ruleGraphValue g b.training b.testing b.obsCarrier b.labelCarrier) ∧
      ∀ u : bSet B, let E := D ⊓ (u ∈ᴮ b.targets)
      TargetTestRelabeling a b (R.restrict (inf_le_left.trans hD : E ≤ G)) f g (back u) u

set_option maxHeartbeats 1800000 in
theorem StageDecisionRelabeling.ruleUpperTransport {G : B} {a b : ModelRiskCutNames B}
    {R : TrainingRowLink G a.training b.training} {back : bSet B → bSet B}
    (h : StageDecisionRelabeling G a b R back) :
    RuleUpperTransport G a b back := by
  intro D f hD hf
  obtain ⟨g,hg,hs⟩ := h.convert D f hD (hf.trans inf_le_left)
  refine ⟨g,le_inf hg ?_,?_⟩
  · apply le_iInf
    intro u
    rw [← _root_.deduction]
    let E := D ⊓ (u ∈ᴮ b.targets)
    have hEG : E ≤ G := inf_le_left.trans hD
    have ht : E ≤ back u ∈ᴮ a.targets := (le_inf hEG inf_le_right).trans (h.targets u)
    have hf0 := (le_inf (inf_le_left.trans (hf.trans (inf_le_right.trans (iInf_le _ (back u))))) ht).trans bv_imp_elim
    have hF := h.trainForward.restrict hEG
    have hS := hs u
    have hA := sectionAdmissibility_le_of_trainingRelabel (R.restrict hEG) hF
      (hEG.trans h.trainNull) (hEG.trans h.testComplete) f g (back u) u hS
    have hP := probabilityAdmissibility_le_of_trainingRelabel (R.restrict hEG) hF
      (hEG.trans h.cut.rationals) (hEG.trans h.grid.reals) (hEG.trans h.less) f g (back u) u hS
    exact le_inf ((le_inf le_rfl (hf0.trans inf_le_left)).trans hA)
      ((le_inf le_rfl (hf0.trans inf_le_right)).trans hP)
  · intro u m q
    let E := D ⊓ (u ∈ᴮ b.targets)
    have hEG : E ≤ G := inf_le_left.trans hD
    have hg0 := gridBelow_eq_on_of_cell_masses (h.grid.restrict hEG) f g (back u) u m q
      (fun j p => cellMass_eq_on_of_trainingRelabel (R.restrict hEG)
        (h.trainForward.restrict hEG) (h.trainBack.restrict hEG)
        (hEG.trans h.trainFunction) (hEG.trans h.trainFunction')
        (hEG.trans h.grid.reals) (hEG.trans h.floor) f g (back u) u (hs u) m j p)
    apply le_inf
    · rw [← _root_.deduction,hg0]
      exact inf_le_right
    · rw [← _root_.deduction,← hg0]
      exact inf_le_right

theorem StageDecisionRelabeling.ruleLowerTransport {G : B} {a b : ModelRiskCutNames B}
    {R : TrainingRowLink G a.training b.training} {back : bSet B → bSet B}
    (h : StageDecisionRelabeling G a b R back) :
    RuleLowerTransport G b a back := by
  intro D f hD hf
  obtain ⟨g,hg,hm⟩ := h.ruleUpperTransport D f hD hf
  refine ⟨g,hg,fun t m q => ?_⟩
  have h0 := hm t m q
  exact le_inf (h0.trans biimp_mpr) (h0.trans biimp_mp)

theorem StageDecisionRelabeling.riskUpper {G : B} {a b : ModelRiskCutNames B}
    {R : TrainingRowLink G a.training b.training} {back : bSet B → bSet B}
    (h : StageDecisionRelabeling G a b R back) (q : bSet B) :
    G ⊓ riskUpperValue a q ≤ riskUpperValue b q :=
  riskUpperValue_le_of_transport h.cut back h.targets h.ruleUpperTransport q

theorem StageDecisionRelabeling.riskLower {G : B} {a b : ModelRiskCutNames B}
    {R : TrainingRowLink G a.training b.training} {back : bSet B → bSet B}
    (h : StageDecisionRelabeling G a b R back) (q : bSet B) :
    G ⊓ riskLowerValue b q ≤ riskLowerValue a q :=
  riskLowerValue_le_of_transport
    ⟨bSet.bv_symm h.cut.rationals,bSet.bv_symm h.cut.order,bSet.bv_symm h.cut.zero⟩
    back h.targets h.ruleLowerTransport q

#print axioms StageDecisionRelabeling.riskUpper
#print axioms StageDecisionRelabeling.riskLower
end A4SectionRisk

