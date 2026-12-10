import A4CHAtomicBayesConflict
import A4CHAtomicBayesFibreRule
import A4CHAtomicFibreTableChoice

/-! Transfer from checked omega-one rows to all internally indexed
atomic selectors, and compose them into one actual table. -/

open Lattice A4Borel A4CodedNull A4SectionRisk A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedAtomicConflictFibre_eq {Γ : B} (X R L : bSet B) {i j i' j' : bSet B}
    (hi : Γ ≤ i =ᴮ i') (hj : Γ ≤ j =ᴮ j') :
    Γ ≤ namedRelationSection X (namedAtomicCompatibilityError X omegaOne R L i) j =ᴮ
      namedRelationSection X (namedAtomicCompatibilityError X omegaOne R L i') j' := by
  have h (i j i' j' : bSet B) (hi : Γ ≤ i =ᴮ i') (hj : Γ ≤ j =ᴮ j') :
      Γ ≤ namedRelationSection X (namedAtomicCompatibilityError X omegaOne R L i) j ⊆ᴮ
        namedRelationSection X (namedAtomicCompatibilityError X omegaOne R L i') j' := by
    apply namedEvent_subset_of_mem
    intro x
    simp only [namedRelationSection_mem,namedAtomicCompatibilityError_pair]
    let P (i j : bSet B) := (x ∈ᴮ X) ⊓ (((j ∈ᴮ omegaOne) ⊓ (x ∈ᴮ X)) ⊓
      (((bSet.pair i x ∈ᴮ R) ⊓ (bSet.pair j x ∈ᴮ R)) ⊓
        ⨆ y : bSet B, ⨆ z : bSet B, ((bSet.pair (bSet.pair i x) y ∈ᴮ L) ⊓
          (bSet.pair (bSet.pair j x) z ∈ᴮ L)) ⊓ (y =ᴮ z)ᶜ))
    change Γ ⊓ P i j ≤ P i' j'
    have hI : bSet.B_ext (fun i => P i j) :=
      bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf bSet.B_ext_const
        (bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_const)
          (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf
            (bSet.B_ext_inf (labelGraph_index_ext L x _) bSet.B_ext_const) bSet.B_ext_const)))))
    have hJ : bSet.B_ext (P i') :=
      bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_const)
        (bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left)
          (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf
            (bSet.B_ext_inf bSet.B_ext_const (labelGraph_index_ext L x _)) bSet.B_ext_const)))))
    exact (le_inf (inf_le_left.trans hj) ((le_inf (inf_le_left.trans hi) inf_le_right).trans (hI i i'))).trans
      (hJ j j')
  exact bSet.subset_ext (h i j i' j' hi hj) (h i' j' i j (bSet.bv_symm hi) (bSet.bv_symm hj))

/-- Canonical compatibility tests suffice for the full internally
quantified selector. -/
theorem namedAtomicConflict_all_of_checked {Γ : B} (X R L N : bSet B)
    (h : ∀ i j : OmegaScoreIndex B, Γ ≤ namedRelationSection X
      (namedAtomicCompatibilityError X omegaOne R L ((omegaOne : bSet B).func i))
      ((omegaOne : bSet B).func j) ∈ᴮ N) :
    Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedRelationSection X (namedAtomicCompatibilityError X omegaOne R L i) j ∈ᴮ N) := by
  apply le_iInf
  intro i
  rw [← deduction]
  apply le_iInf
  intro j
  rw [← deduction,omegaOne_checkedIndex_cover i,omegaOne_checkedIndex_cover j]
  simp only [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro l
  apply iSup_le
  intro k
  let D := (Γ ⊓ (i =ᴮ (omegaOne : bSet B).func k)) ⊓ (j =ᴮ (omegaOne : bSet B).func l)
  have he := namedAtomicConflictFibre_eq X R L
    (show D ≤ i =ᴮ (omegaOne : bSet B).func k from inf_le_left.trans inf_le_right)
    (show D ≤ j =ᴮ (omegaOne : bSet B).func l from inf_le_right)
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (inf_le_left.trans (inf_le_left.trans (h k l)))

/-- Gluing of the actual selected local rules across atomic transcript
keys. The inputs are only measurable local sections, elementary
probability facts, and the actual pair-null tests. -/
theorem exists_namedAtomicBayesBranch {Γ : B} (d : ModelRiskCutNames B)
    (t H : OmegaScoreIndex B → bSet B) (At N default : bSet B)
    (hAtoms : Γ ≤ At ⊆ᴮ d.training) (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hObs : Γ ≤ bSet.is_func d.obsGraph)
    (hConst : ∀ i s, Γ ⊓ (s ∈ᴮ d.training) ≤
      ⨆ a : bSet B, (a ∈ᴮ d.obsCarrier) ⊓ atomicFibreObservation d (t i) s a)
    (hS : Γ ≤ sigmaFamilyValue d.testing d.testComplete)
    (hN : Γ ≤ sigmaIdealClosureValue N) (hNulls : Γ ≤ N ⊆ᴮ d.testComplete)
    (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N)
    (hAdd : Γ ≤ namedStrictMeasureAdditive (namedProbabilityAbove d.testMeasure d.reals))
    (hBound : Γ ≤ namedStrictMeasureBounded d.testing (namedProbabilityAbove d.testMeasure d.reals))
    (hApprox : Γ ≤ ⨅ A : bSet B, (A ∈ᴮ d.testComplete) ⟹
      ((A ∈ᴮ N)ᶜ ⟹ ⨆ k : ℕ, namedProbabilityAbove d.testMeasure d.reals A (labelFiberThreshold k)))
    (hd : Γ ≤ default ∈ᴮ d.labelCarrier)
    (hSec : ∀ s a, (Γ ⊓ (s ∈ᴮ At)) ⊓ (a ∈ᴮ d.obsCarrier) ≤ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedRelationSection d.testing (namedAtomicBayesHighGraph d t H s a) j ∈ᴮ d.testComplete))
    (hAgree : ∀ s, Γ ⊓ (s ∈ᴮ At) ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedAtomicAgreement d.testing d.labelCarrier (namedAtomicFibreLabelGraph d t s) i j ∈ᴮ d.testComplete))
    (hDefault : ∀ s, Γ ⊓ (s ∈ᴮ At) ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
      (namedAtomicDefaultAgreement d.testing (namedAtomicFibreLabelGraph d t s) i default ∈ᴮ d.testComplete))
    (hConflict : ∀ s a (i j : OmegaScoreIndex B), (Γ ⊓ (s ∈ᴮ At)) ⊓ (a ∈ᴮ d.obsCarrier) ≤
      namedRelationSection d.testing (namedAtomicCompatibilityError d.testing omegaOne
        (namedAtomicBayesHighGraph d t H s a) (namedAtomicFibreLabelGraph d t s) ((omegaOne : bSet B).func i))
        ((omegaOne : bSet B).func j) ∈ᴮ N) :
    ∃ G : bSet B, (Γ ≤ bSet.is_func G) ∧
      (Γ ≤ ⨅ q : bSet B, ((q ∈ᴮ modelDecisionDomain d) ⊓ atomicDecisionCase At q) ⟹
        ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair q y ∈ᴮ G)) ∧
      ∀ i s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ At) ≤
        ((namedModelSuccessSection d G (t i) s ∈ᴮ d.testComplete) ⊓
          ⨆ F : bSet B, (F ∈ᴮ N) ⊓ ((F ∈ᴮ d.testComplete) ⊓
            (namedRelativeComplement (namedRelationSection d.testing (H i) s)
              (namedModelSuccessSection d G (t i) s) ⊆ᴮ F))) := by
  apply exists_namedAtomicFibreTable_coverage d t H At N hObs hNulls hConst
  intro s a
  let D := (Γ ⊓ (s ∈ᴮ At)) ⊓ (a ∈ᴮ d.obsCarrier)
  have hD : D ≤ Γ := inf_le_left.trans inf_le_left
  have hs : D ≤ s ∈ᴮ d.training := bSet.mem_of_mem_subset (hD.trans hAtoms) (inf_le_left.trans inf_le_right)
  obtain ⟨f,hf,hEach⟩ := namedAtomicBayesFibre_rule_exists d t H s a default N hs
    (fun i => hD.trans (hTarget i)) (hD.trans hLab) (hD.trans hS) (hD.trans hN) (hD.trans hEmpty)
    (hSec s a) (hD.trans hAdd) (hD.trans hBound) (hD.trans hApprox) (hD.trans hd)
    (inf_le_left.trans (hAgree s)) (inf_le_left.trans (hDefault s))
    (namedAtomicConflict_all_of_checked _ _ _ N (hConflict s a))
  apply le_iSup_of_le f
  refine le_inf (bSet.mem_functions_iff.mpr hf) (le_iInf fun i => ?_)
  rw [← deduction]
  exact le_inf (inf_le_left.trans (hEach i).1) (hEach i).2

#print axioms namedAtomicConflict_all_of_checked
#print axioms exists_namedAtomicBayesBranch

end A4CH
