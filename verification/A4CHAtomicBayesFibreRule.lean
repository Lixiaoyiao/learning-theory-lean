import A4CHAtomicBayesRows
import A4CHAtomicFiberPackage

/-! The previously checked atomic essential-union selector acts on the
literal high, label and observed transcript graphs of a named model. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem actual_atomicMiss_mem (X U J Y R L default i x : bSet B) :
    (x ∈ᴮ namedAtomicHighScoreMiss X U J Y R L default i) = (x ∈ᴮ X) ⊓
      ((bSet.pair i x ∈ᴮ R) ⊓ ⨆ y : bSet B, ((y ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair i x) y ∈ᴮ L)) ⊓
        (bSet.pair x y ∈ᴮ namedAtomicSelectedPredictor X U J Y R L default)ᶜ) :=
  comprehension_mem_value X _ (bSet.B_ext_inf bSet.B_ext_pair_mem_right
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_term (fun p => bSet.pair p y ∈ᴮ L) (fun x => bSet.pair i x) bSet.B_ext_pair_mem_left
        (fun h => bSet.pair_congr bSet.bv_refl h))) (bSet.B_ext_neg (h := bSet.B_ext_pair_mem_left))))) x

/-- Measurability and null miss for the chosen local graph, expressed
directly using the manuscript success and high-score sections. -/
theorem namedAtomicBayesFibre_rule_exists {Γ : B} (d : ModelRiskCutNames B)
    (t H : OmegaScoreIndex B → bSet B) (s a default N : bSet B)
    (hs : Γ ≤ s ∈ᴮ d.training) (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hS : Γ ≤ sigmaFamilyValue d.testing d.testComplete) (hN : Γ ≤ sigmaIdealClosureValue N)
    (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N)
    (hSec : Γ ≤ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedRelationSection d.testing (namedAtomicBayesHighGraph d t H s a) j ∈ᴮ d.testComplete))
    (hAdd : Γ ≤ namedStrictMeasureAdditive (namedProbabilityAbove d.testMeasure d.reals))
    (hBound : Γ ≤ namedStrictMeasureBounded d.testing (namedProbabilityAbove d.testMeasure d.reals))
    (hApprox : Γ ≤ ⨅ A : bSet B, (A ∈ᴮ d.testComplete) ⟹
      ((A ∈ᴮ N)ᶜ ⟹ ⨆ k : ℕ, namedProbabilityAbove d.testMeasure d.reals A (labelFiberThreshold k)))
    (hd : Γ ≤ default ∈ᴮ d.labelCarrier)
    (hAgree : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedAtomicAgreement d.testing d.labelCarrier (namedAtomicFibreLabelGraph d t s) i j ∈ᴮ d.testComplete))
    (hDefault : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
      (namedAtomicDefaultAgreement d.testing (namedAtomicFibreLabelGraph d t s) i default ∈ᴮ d.testComplete))
    (hConflict : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedRelationSection d.testing
        (namedAtomicCompatibilityError d.testing omegaOne (namedAtomicBayesHighGraph d t H s a)
          (namedAtomicFibreLabelGraph d t s) i) j ∈ᴮ N)) :
    ∃ f : bSet B, (Γ ≤ bSet.is_function d.testing d.labelCarrier f) ∧ ∀ i,
      (Γ ≤ namedFibreRuleSuccess d (t i) s f ∈ᴮ d.testComplete) ∧
      (Γ ⊓ atomicFibreObservation d (t i) s a ≤
        namedRelativeComplement (namedRelationSection d.testing (H i) s) (namedFibreRuleSuccess d (t i) s f) ∈ᴮ N) := by
  let R := namedAtomicBayesHighGraph d t H s a
  let L := namedAtomicFibreLabelGraph d t s
  let J := namedEssentialTestIndices d.testing omegaOne R N
  let F := namedAtomicSelectedPredictor d.testing omegaOne J d.labelCarrier R L default
  have hRead := namedAtomicFibreLabelGraph_typed d t s hs hTarget hLab
  have hSelector := omegaOne_atomicFiberRule_exists hS hN hEmpty hSec hAdd hBound hApprox hRead hd hAgree hDefault hConflict
  refine ⟨F,hSelector.1,fun i => ?_⟩
  let I := (omegaOne : bSet B).func i
  let W := namedFibreRuleSuccess d (t i) s F
  let W' := namedAtomicFiberSuccess d.testing omegaOne J d.labelCarrier R L default I
  have hI : Γ ≤ I ∈ᴮ omegaOne := by
    change Γ ≤ (omegaOne : bSet B).func i ∈ᴮ omegaOne
    rw [omegaOne_checkedIndex_cover]
    exact le_iSup_of_le i bSet.bv_refl
  have hSel := (le_inf (hSelector.2.trans (iInf_le _ I)) hI).trans bv_imp_elim
  have hE : Γ ≤ W =ᴮ W' := by
    apply namedSet_eq_of_pointwise_iff
    intro x
    rw [show (x ∈ᴮ W) = _ from namedFibreRuleSuccess_mem ..,show (x ∈ᴮ W') = _ from namedAtomicFiberSuccess_mem ..]
    simp only [L,I,namedAtomicFibreLabelGraph_lookup,inf_iSup_eq']
    apply iSup_congr
    intro y
    ac_rfl
  refine ⟨bSet.mem_congr (bSet.bv_symm hE) bSet.bv_refl (hSel.trans inf_le_left),?_⟩
  let Δ := Γ ⊓ atomicFibreObservation d (t i) s a
  let U := namedRelativeComplement (namedRelationSection d.testing (H i) s) W
  let V := namedAtomicHighScoreMiss d.testing omegaOne J d.labelCarrier R L default I
  have hSub : Δ ≤ U ⊆ᴮ V := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedRelativeComplement_mem,namedRelationSection_mem,
      show (x ∈ᴮ V) = _ from actual_atomicMiss_mem ..]
    let Θ := Δ ⊓ (((x ∈ᴮ d.testing) ⊓ (bSet.pair s x ∈ᴮ H i)) ⊓ (x ∈ᴮ W)ᶜ)
    have hΘ : Θ ≤ Γ := inf_le_left.trans inf_le_left
    have hx : Θ ≤ x ∈ᴮ d.testing := inf_le_right.trans (inf_le_left.trans inf_le_left)
    have ho : Θ ≤ atomicFibreObs d (t i) s x a := (le_inf
      (inf_le_left.trans (inf_le_right.trans (iInf_le _ x))) hx).trans bv_imp_elim
    have hH : Θ ≤ bSet.pair I x ∈ᴮ R := by
      rw [show (bSet.pair I x ∈ᴮ R) = _ from namedAtomicBayesHighGraph_lookup d t H s a x i]
      exact le_inf hx (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right)) ho)
    have hKey := bSet.prod_mem (hΘ.trans (hTarget i)) (bSet.prod_mem (hΘ.trans hs) hx)
    have hOut := (le_inf (hΘ.trans ((hLab.trans inf_le_right).trans (iInf_le _ (bSet.pair (t i) (bSet.pair s x)))))
      hKey).trans bv_imp_elim
    refine le_inf hx (le_inf hH ?_)
    refine (le_inf le_rfl hOut).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    let Ξ := Θ ⊓ ((y ∈ᴮ d.labelCarrier) ⊓ atomicFibreLabel d (t i) s x y)
    have hy : Ξ ≤ y ∈ᴮ d.labelCarrier := inf_le_right.trans inf_le_left
    have hL : Ξ ≤ bSet.pair (bSet.pair I x) y ∈ᴮ L := by
      rw [show (bSet.pair (bSet.pair I x) y ∈ᴮ L) = _ from namedAtomicFibreLabelGraph_lookup d t s x y i]
      exact le_inf (le_inf (inf_le_left.trans hx) hy) (inf_le_right.trans inf_le_right)
    refine le_inf (le_inf hy hL) ?_
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    let D := Ξ ⊓ (bSet.pair x y ∈ᴮ F)
    have hw : D ≤ x ∈ᴮ W := by
      rw [show (x ∈ᴮ W) = _ from namedFibreRuleSuccess_mem ..]
      exact le_inf (inf_le_left.trans (inf_le_left.trans hx))
        (le_iSup_of_le y (le_inf (inf_le_left.trans hy) (le_inf
          (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right)))
    exact (le_inf hw (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))).trans_eq inf_compl_eq_bot
  exact (le_inf (((inf_le_left.trans (hN.trans inf_le_left)).trans (iInf_le _ V)).trans (iInf_le _ U))
    (le_inf (inf_le_left.trans (hSel.trans inf_le_right)) hSub)).trans bv_imp_elim

#print axioms namedAtomicBayesFibre_rule_exists

end A4CH
