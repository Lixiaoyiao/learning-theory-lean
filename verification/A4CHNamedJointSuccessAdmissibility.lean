import A4CHNamedProductNullSections
import A4CHNamedProductFubiniRiskPort
import A4CHAtomicSectionAllTargets

/-! A genuine jointly measurable success event yields the literal
test-first admissibility clauses of a named decision rule. -/

open Lattice A4Borel A4CodedNull A4SectionRisk A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem modelSuccessAt_train_ext (d : ModelRiskCutNames B) (rule t x : bSet B) :
    bSet.B_ext (fun s => successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x) := by
  unfold successAtValue
  have hk (G y : bSet B) : bSet.B_ext (fun s => bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ G) :=
    bSet.B_ext_term (fun k => bSet.pair k y ∈ᴮ G) (fun s => bSet.pair t (bSet.pair s x))
      bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl (bSet.pair_congr h bSet.bv_refl))
  have hg (a y : bSet B) : bSet.B_ext (fun s => bSet.pair (bSet.pair (bSet.pair s x) a) y ∈ᴮ rule) :=
    bSet.B_ext_term (fun k => bSet.pair k y ∈ᴮ rule) (fun s => bSet.pair (bSet.pair s x) a)
      bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr (bSet.pair_congr h bSet.bv_refl) bSet.bv_refl)
  exact bSet.B_ext_iSup (h := fun a => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_inf (bSet.B_ext_inf (hk d.obsGraph a) (hk d.labelGraph y)) (hg a y)))))

def namedJointModelSuccess (d : ModelRiskCutNames B) (rule t : bSet B) : bSet B :=
  namedPairRelation d.training d.testing
    (fun s x => successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x)

theorem namedJointModelSuccess_pair (d : ModelRiskCutNames B) (rule t s x : bSet B) :
    (bSet.pair s x ∈ᴮ namedJointModelSuccess d rule t) = ((s ∈ᴮ d.training) ⊓ (x ∈ᴮ d.testing)) ⊓
      successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x :=
  namedPairRelation_mem _ _ _ (modelSuccessAt_train_ext d rule t) (modelSuccessAt_test_ext d rule t) s x

theorem namedJointModelSuccess_section_eq {Γ : B} (d : ModelRiskCutNames B) (rule t s : bSet B)
    (hS : Γ ≤ s ∈ᴮ d.training) :
    Γ ≤ namedRelationSection d.testing (namedJointModelSuccess d rule t) s =ᴮ namedModelSuccessSection d rule t s := by
  apply namedSet_eq_of_pointwise_iff
  intro x
  rw [namedRelationSection_mem,namedJointModelSuccess_pair,namedModelSuccessSection_mem]
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left) (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (le_inf (le_inf (inf_le_left.trans hS) (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right)))

/-- Joint measurability of this actual rule's success suffices for both
test-first clauses, using the genuine named product law. -/
theorem modelTargetwise_admissible_of_joint_success {Γ : B} (d : ModelRiskCutNames B)
    {jt tn jn : bSet B}
    (train : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (test : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure tn)
    (joint : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) jt jn)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete train.mass test.mass joint.mass)
    (hTest : Γ ≤ bSet.is_func d.testMeasure)
    (hRats : d.rationals = modelRationalNameCarrier B) (hReals : d.reals = roundedCutCarrier B)
    (hLess : d.realRatLess = modelRealRationalLessGraph B) (rule t : bSet B)
    (hSuccess : Γ ≤ namedJointModelSuccess d rule t ∈ᴮ
      namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) :
    (Γ ≤ sectionAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
        d.training d.testing d.trainNull d.testComplete) ∧
    (Γ ≤ probabilityAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
        d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess) := by
  let H := namedJointModelSuccess d rule t
  obtain ⟨f,hSec,_,hRead,_⟩ := namedProductBorel_section_integral train test joint hRect hTest H hSuccess
  constructor
  · have hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ d.trainNull :=
      (le_inf (le_inf le_rfl train.finite.empty_mem) train.finite.empty).trans (le_bihimp_iff.mp (train.null_iff _)).2
    apply le_iSup_of_le ∅
    apply le_inf hEmpty
    apply le_iInf
    intro s
    rw [← deduction,← deduction]
    apply le_iSup_of_le (namedModelSuccessSection d rule t s)
    rw [modelSuccessSection_formula]
    exact le_inf (bSet.mem_congr (namedJointModelSuccess_section_eq d rule t s (inf_le_left.trans inf_le_right))
      bSet.bv_refl (inf_le_left.trans (hSec s))) bSet.bv_refl
  · have hProxy := namedProxyProbabilitySublevels_of_score d H f train.finite.sigma hRats hReals hLess hTest hRead
    apply le_iInf
    intro q
    rw [← deduction]
    have hv := (le_inf (inf_le_left.trans (hProxy.trans (iInf_le _ q))) inf_le_right).trans bv_imp_elim
    refine hv.trans (iSup_le fun V => le_iSup_of_le V (le_inf inf_le_left ?_))
    apply le_iInf
    intro s
    simp only [modelSuccessProbability_lookup]
    have hCmp : bSet.B_ext (namedMeasuredEventBelow d q) :=
      bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const
        (bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_const))
    let A := namedRelationSection d.testing H s
    let C := namedModelSuccessSection d rule t s
    let D := (V ∈ᴮ d.trainComplete) ⊓
      ⨅ s, biimp (s ∈ᴮ V) ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d q (namedRelationSection d.testing H s))
    have hAt : D ≤ biimp (s ∈ᴮ V) ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d q A) :=
      inf_le_right.trans (iInf_le _ s)
    change D ≤ biimp (s ∈ᴮ V) ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d q C)
    apply le_inf
    · rw [← deduction]
      have h := (le_inf (inf_le_left.trans (hAt.trans biimp_mp)) inf_le_right).trans bv_imp_elim
      exact le_inf (h.trans inf_le_left)
        ((le_inf (namedJointModelSuccess_section_eq d rule t s (h.trans inf_le_left)) (h.trans inf_le_right)).trans (hCmp A C))
    · rw [← deduction]
      have hs : D ⊓ ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d q C) ≤ s ∈ᴮ d.training :=
        inf_le_right.trans inf_le_left
      have hh := (le_inf (bSet.bv_symm (namedJointModelSuccess_section_eq d rule t s hs))
        (inf_le_right.trans inf_le_right)).trans (hCmp C A)
      exact (le_inf (inf_le_left.trans (hAt.trans biimp_mpr)) (le_inf hs hh)).trans bv_imp_elim

#print axioms modelTargetwise_admissible_of_joint_success

end A4CH
