import A4CHMixedAdmissibility
import A4CHTrainingPointAtoms

/-! Countable training records need no proxy measurability argument.
In particular the zero-sample learner has one actual training record. -/

open Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem countableTraining_probabilityAdmissible {Γ : B} (d : ModelRiskCutNames B)
    (rule t trainBorel : bSet B)
    (hCount : Γ ≤ bSet.injects_into d.training bSet.omega)
    (hTrain : Γ ≤ sigmaFamilyValue d.training trainBorel)
    (hComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ d.trainNull)
    (hSingleton : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ (({s} : bSet B) ∈ᴮ trainBorel)) :
    Γ ≤ probabilityAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess := by
  apply le_iInf
  intro q
  rw [← deduction]
  let Δ := Γ ⊓ (q ∈ᴮ d.rationals)
  let P := namedRuleProbabilitySublevel d rule t q
  have hSub : Δ ≤ P ⊆ᴮ d.training := bSet.subset.mk_subset
  have hCP : Δ ≤ bSet.injects_into P bSet.omega :=
    bSet.injects_into_trans (bSet.injects_into_of_subset hSub) (inf_le_left.trans hCount)
  have hB : Δ ≤ P ∈ᴮ trainBorel :=
    countableNamedSubset_sigma (inf_le_left.trans hTrain) hSub hCP (inf_le_left.trans hSingleton)
  apply le_iSup_of_le P
  apply le_inf
  · rw [hComplete]
    exact namedCompletedFamily_contains (inf_le_left.trans hTrain) hB (inf_le_left.trans hEmpty)
  · apply le_iInf
    intro s
    rw [namedRuleProbabilitySublevel_mem]
    simp only [modelSuccessProbability_lookup]
    change Δ ≤ biimp ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d q (namedModelSuccessSection d rule t s))
      ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d q (namedModelSuccessSection d rule t s))
    exact le_inf (deduction.mp inf_le_right) (deduction.mp inf_le_right)

theorem zeroTraining_countable {Γ : B} {X : bSet B} :
    Γ ≤ bSet.injects_into (namedIidTrainingTuple X 0) bSet.omega := by
  apply injects_into_omega_of_checked_cover (fun _ => ∅)
  apply le_iInf
  intro s
  rw [← deduction]
  have he : Γ ≤ namedIidTrainingTuple X 0 =ᴮ ({∅} : bSet B) := namedIidTrainingTuple_zero X
  have hs : Γ ⊓ (s ∈ᴮ namedIidTrainingTuple X 0) ≤ s ∈ᴮ ({∅} : bSet B) :=
    bSet.mem_congr bSet.bv_refl (inf_le_left.trans he) inf_le_right
  exact le_iSup_of_le 0 (bSet.eq_mem_singleton hs)

/-- At zero samples, measurable test behavior is sufficient for every
test-first admissibility clause, even for uncountable labels. -/
theorem zeroTraining_rule_admissible {Γ : B} (d : ModelRiskCutNames B) (rule trainBorel : bSet B)
    (hZero : d.training = namedIidTrainingTuple d.testing 0)
    (hGraph : Γ ≤ ruleGraphValue rule d.training d.testing d.obsCarrier d.labelCarrier)
    (hTrain : Γ ≤ sigmaFamilyValue d.training trainBorel)
    (hComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ d.trainNull)
    (hSingleton : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ (({s} : bSet B) ∈ᴮ trainBorel))
    (hSections : Γ ≤ ⨅ t : bSet B, (t ∈ᴮ d.targets) ⟹ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹
      (namedModelSuccessSection d rule t s ∈ᴮ d.testComplete)) : Γ ≤ d.admissible rule := by
  have hCount : Γ ≤ bSet.injects_into d.training bSet.omega := by rw [hZero]; exact zeroTraining_countable
  refine le_inf hGraph (le_iInf fun t => ?_)
  rw [← deduction]
  let Δ := Γ ⊓ (t ∈ᴮ d.targets)
  have ht : Δ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹
      (namedModelSuccessSection d rule t s ∈ᴮ d.testComplete) :=
    (le_inf (inf_le_left.trans (hSections.trans (iInf_le _ t))) inf_le_right).trans bv_imp_elim
  refine le_inf ?_ (countableTraining_probabilityAdmissible d rule t trainBorel
    (inf_le_left.trans hCount) (inf_le_left.trans hTrain) hComplete
    (inf_le_left.trans hEmpty) (inf_le_left.trans hSingleton))
  apply le_iSup_of_le (∅ : bSet B)
  apply le_inf (inf_le_left.trans hEmpty)
  apply le_iInf
  intro s
  rw [← deduction,← deduction]
  apply le_iSup_of_le (namedModelSuccessSection d rule t s)
  rw [modelSuccessSection_formula]
  exact le_inf ((le_inf (inf_le_left.trans (inf_le_left.trans (ht.trans (iInf_le _ s))))
    (inf_le_left.trans inf_le_right)).trans bv_imp_elim) bSet.bv_refl

#print axioms countableTraining_probabilityAdmissible
#print axioms zeroTraining_rule_admissible

end A4CH

