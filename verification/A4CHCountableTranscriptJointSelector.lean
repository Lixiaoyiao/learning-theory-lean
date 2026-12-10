import A4CHCountableTranscriptJointConflict
import A4CHAtomicFiberPackage

/-! The previously checked atomic essential-union selector acts on the
literal high, label and observed transcript graphs of a named model. -/

open Lattice A4Borel A4CodedNull A4SectionRisk A4BooleanReal
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedTranscriptRuleSuccess (d : ModelRiskCutNames B) (t f : bSet B) : bSet B :=
  bSet.subset.mk (u := transcriptJoint d) (fun k =>
    ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓
      (transcriptFibreLabel d t ((transcriptJoint d).func k) y ⊓ (bSet.pair ((transcriptJoint d).func k) y ∈ᴮ f)))

theorem namedTranscriptRuleSuccess_mem (d : ModelRiskCutNames B) (t f x : bSet B) :
    (x ∈ᴮ namedTranscriptRuleSuccess d t f) = (x ∈ᴮ transcriptJoint d) ⊓
      ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓
        (transcriptFibreLabel d t x y ⊓ (bSet.pair x y ∈ᴮ f)) := by
  refine comprehension_mem_value (transcriptJoint d) (fun x => ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓
    (transcriptFibreLabel d t x y ⊓ (bSet.pair x y ∈ᴮ f))) ?_ x
  apply bSet.B_ext_iSup
  intro y
  apply bSet.B_ext_inf bSet.B_ext_const
  apply bSet.B_ext_inf _ bSet.B_ext_pair_mem_left
  exact bSet.B_ext_term (fun k => bSet.pair k y ∈ᴮ d.labelGraph) (bSet.pair t)
    bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl h)

private theorem actual_transcriptMiss_mem (X U J Y R L default i x : bSet B) :
    (x ∈ᴮ namedAtomicHighScoreMiss X U J Y R L default i) = (x ∈ᴮ X) ⊓
      ((bSet.pair i x ∈ᴮ R) ⊓ ⨆ y : bSet B, ((y ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair i x) y ∈ᴮ L)) ⊓
        (bSet.pair x y ∈ᴮ namedAtomicSelectedPredictor X U J Y R L default)ᶜ) :=
  comprehension_mem_value X _ (bSet.B_ext_inf bSet.B_ext_pair_mem_right
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_term (fun p => bSet.pair p y ∈ᴮ L) (fun x => bSet.pair i x) bSet.B_ext_pair_mem_left
        (fun h => bSet.pair_congr bSet.bv_refl h))) (bSet.B_ext_neg (h := bSet.B_ext_pair_mem_left))))) x

/-- Measurability and null miss for the chosen local graph, expressed
directly using the manuscript success and high-score sections. -/
theorem namedJointTranscript_rule_exists {Γ : B} (d : ModelRiskCutNames B)
    (t H : OmegaScoreIndex B → bSet B) (a default : bSet B) {σ jointGraph N : bSet B}
    (g : NamedProbabilityCutGraph Γ (transcriptJoint d) σ jointGraph N)
    (ρ : NamedProbabilityCutReading Γ (transcriptJoint d) σ jointGraph N)
    (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (transcriptJoint d)) d.labelCarrier d.labelGraph)
    (hN : Γ ≤ sigmaIdealClosureValue N)
    (hSec : Γ ≤ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedRelationSection (transcriptJoint d) (namedTranscriptHighGraph d t H a) j ∈ᴮ σ))
    (hd : Γ ≤ default ∈ᴮ d.labelCarrier)
    (hAgree : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedAtomicAgreement (transcriptJoint d) d.labelCarrier (namedTranscriptLabelGraph d t) i j ∈ᴮ σ))
    (hDefault : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
      (namedAtomicDefaultAgreement (transcriptJoint d) (namedTranscriptLabelGraph d t) i default ∈ᴮ σ))
    (hConflict : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedRelationSection (transcriptJoint d)
        (namedAtomicCompatibilityError (transcriptJoint d) omegaOne (namedTranscriptHighGraph d t H a)
          (namedTranscriptLabelGraph d t) i) j ∈ᴮ N)) :
    ∃ f : bSet B, (Γ ≤ bSet.is_function (transcriptJoint d) d.labelCarrier f) ∧ ∀ i,
      (Γ ≤ namedTranscriptRuleSuccess d (t i) f ∈ᴮ σ) ∧
      (Γ ≤
        namedRelativeComplement (namedTranscriptObservedRow d (t i) a (H i)) (namedTranscriptRuleSuccess d (t i) f) ∈ᴮ N) := by
  let R := namedTranscriptHighGraph d t H a
  let L := namedTranscriptLabelGraph d t
  let J := namedEssentialTestIndices (transcriptJoint d) omegaOne R N
  let F := namedAtomicSelectedPredictor (transcriptJoint d) omegaOne J d.labelCarrier R L default
  have hRead := namedTranscriptLabelGraph_typed d t hTarget hLab
  have hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N :=
    (le_inf (le_inf le_rfl ρ.finite.empty_mem) ρ.finite.empty).trans (le_bihimp_iff.mp (ρ.null_iff _)).2
  have hSelector := omegaOne_atomicFiberRule_exists g.sigma hN hEmpty hSec (g.strict_additive ρ)
    (g.strict_bounded ρ) (g.strict_positive_approx ρ) hRead hd hAgree hDefault hConflict
  refine ⟨F,hSelector.1,fun i => ?_⟩
  let I := (omegaOne : bSet B).func i
  let W := namedTranscriptRuleSuccess d (t i) F
  let W' := namedAtomicFiberSuccess (transcriptJoint d) omegaOne J d.labelCarrier R L default I
  have hI : Γ ≤ I ∈ᴮ omegaOne := by
    change Γ ≤ (omegaOne : bSet B).func i ∈ᴮ omegaOne
    rw [omegaOne_checkedIndex_cover]
    exact le_iSup_of_le i bSet.bv_refl
  have hSel := (le_inf (hSelector.2.trans (iInf_le _ I)) hI).trans bv_imp_elim
  have hE : Γ ≤ W =ᴮ W' := by
    apply namedSet_eq_of_pointwise_iff
    intro x
    rw [show (x ∈ᴮ W) = _ from namedTranscriptRuleSuccess_mem ..,show (x ∈ᴮ W') = _ from namedAtomicFiberSuccess_mem ..]
    simp only [L,I,namedTranscriptLabelGraph_lookup,inf_iSup_eq']
    apply iSup_congr
    intro y
    ac_rfl
  refine ⟨bSet.mem_congr (bSet.bv_symm hE) bSet.bv_refl (hSel.trans inf_le_left),?_⟩
  let U := namedRelativeComplement (namedTranscriptObservedRow d (t i) a (H i)) W
  let V := namedAtomicHighScoreMiss (transcriptJoint d) omegaOne J d.labelCarrier R L default I
  have hSub : Γ ≤ U ⊆ᴮ V := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedRelativeComplement_mem,
      show (x ∈ᴮ V) = _ from actual_transcriptMiss_mem ..]
    let Θ := Γ ⊓ ((x ∈ᴮ namedTranscriptObservedRow d (t i) a (H i)) ⊓ (x ∈ᴮ W)ᶜ)
    have hΘ : Θ ≤ Γ := inf_le_left
    have hR : Θ ≤ x ∈ᴮ namedTranscriptObservedRow d (t i) a (H i) := inf_le_right.trans inf_le_left
    have hx : Θ ≤ x ∈ᴮ (transcriptJoint d) := (hR.trans_eq (namedTranscriptObservedRow_mem ..)).trans inf_le_left
    have hH : Θ ≤ bSet.pair I x ∈ᴮ R := by
      rw [show (bSet.pair I x ∈ᴮ R) = _ from namedTranscriptHighGraph_lookup d t H a x i]
      exact hR.trans_eq (namedTranscriptObservedRow_mem ..)
    have hKey := bSet.prod_mem (hΘ.trans (hTarget i)) hx
    have hOut := (le_inf (hΘ.trans ((hLab.trans inf_le_right).trans (iInf_le _ (bSet.pair (t i) x))))
      hKey).trans bv_imp_elim
    refine le_inf hx (le_inf hH ?_)
    refine (le_inf le_rfl hOut).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    let Ξ := Θ ⊓ ((y ∈ᴮ d.labelCarrier) ⊓ transcriptFibreLabel d (t i) x y)
    have hy : Ξ ≤ y ∈ᴮ d.labelCarrier := inf_le_right.trans inf_le_left
    have hL : Ξ ≤ bSet.pair (bSet.pair I x) y ∈ᴮ L := by
      rw [show (bSet.pair (bSet.pair I x) y ∈ᴮ L) = _ from namedTranscriptLabelGraph_lookup d t x y i]
      exact le_inf (le_inf (inf_le_left.trans hx) hy) (inf_le_right.trans inf_le_right)
    refine le_inf (le_inf hy hL) ?_
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    let D := Ξ ⊓ (bSet.pair x y ∈ᴮ F)
    have hw : D ≤ x ∈ᴮ W := by
      rw [show (x ∈ᴮ W) = _ from namedTranscriptRuleSuccess_mem ..]
      exact le_inf (inf_le_left.trans (inf_le_left.trans hx))
        (le_iSup_of_le y (le_inf (inf_le_left.trans hy) (le_inf
          (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right)))
    exact (le_inf hw (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))).trans_eq inf_compl_eq_bot
  exact (le_inf (((hN.trans inf_le_left).trans (iInf_le _ V)).trans (iInf_le _ U))
    (le_inf (hSel.trans inf_le_right) hSub)).trans bv_imp_elim

#print axioms namedJointTranscript_rule_exists

end A4CH
