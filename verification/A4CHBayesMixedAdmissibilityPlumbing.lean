import A4CHAtomicSectionAllTargets
import A4CHNamedStrictProbabilityLaw
import A4CHNamedLawNullPatch

/-! Measurable outcomes of the atomic selector and the diffuse conull
patch entail the two actual mixed-rule admissibility clauses. -/

open Lattice A4Borel A4CodedNull A4SectionRisk A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedTestMeasureNullInvariant_of_probability {Γ : B} (d : ModelRiskCutNames B)
    {N : bSet B} (g : NamedProbabilityCutGraph Γ d.testing d.testComplete d.testMeasure N)
    (L : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure N)
    (hNulls : Γ ≤ N ⊆ᴮ d.testComplete) :
    Γ ≤ namedTestMeasureNullInvariant d N := by
  apply le_iInf
  intro P
  apply le_iInf
  intro Q
  apply le_iInf
  intro F
  rw [← deduction]
  let D := Γ ⊓ ((((P ∈ᴮ d.testComplete) ⊓ (Q ∈ᴮ d.testComplete)) ⊓ (F ∈ᴮ N)) ⊓ namedAgreesOff P Q F)
  have hD : D ≤ Γ := inf_le_left
  have hP : D ≤ P ∈ᴮ d.testComplete := inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have hQ : D ≤ Q ∈ᴮ d.testComplete := inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hN : D ≤ F ∈ᴮ N := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hF : D ≤ F ∈ᴮ d.testComplete := bSet.mem_of_mem_subset (hD.trans hNulls) hN
  have h0 : D ≤ L.mass F =ᴮ checkedCut 0 :=
    (le_inf (le_inf hD hF) hN).trans (le_bihimp_iff.mp (L.null_iff F)).1
  have he : D ≤ L.mass P =ᴮ L.mass Q :=
    (L.finite.on hD).eq_of_agreesOff hP hQ hF h0 (inf_le_right.trans inf_le_right)
  have hFunc := g.function.trans (inf_le_left.trans inf_le_left)
  have step (P Q : bSet B) (hP : D ≤ P ∈ᴮ d.testComplete) (hQ : D ≤ Q ∈ᴮ d.testComplete)
      (he : D ≤ L.mass P =ᴮ L.mass Q) (p : bSet B) :
      D ≤ (bSet.pair P p ∈ᴮ d.testMeasure) ⟹ (bSet.pair Q p ∈ᴮ d.testMeasure) := by
    rw [← deduction]
    have hp : D ⊓ (bSet.pair P p ∈ᴮ d.testMeasure) ≤ L.mass P =ᴮ p :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans (hD.trans hFunc)) bSet.bv_refl
        (inf_le_left.trans ((le_inf hD hP).trans (L.lookup P))) inf_le_right
    have hu := bSet.bv_trans (bSet.bv_symm (inf_le_left.trans he)) hp
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl hu) bSet.bv_refl
      (inf_le_left.trans ((le_inf hD hQ).trans (L.lookup Q)))
  exact le_iInf (fun p => le_inf (step P Q hP hQ he p) (step Q P hQ hP (bSet.bv_symm he) p))

set_option maxHeartbeats 1500000 in
open Fol in
theorem modelSectionAdmissibility_target_ext (d : ModelRiskCutNames B) (rule : bSet B) :
    bSet.B_ext (fun t => sectionAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      d.training d.testing d.trainNull d.testComplete) := by
  let args (t : bSet B) : DVec (bSet B) 10 :=
    DVec.cons rule (DVec.cons d.obsGraph (DVec.cons d.labelGraph (DVec.cons d.obsCarrier
      (DVec.cons d.labelCarrier (DVec.cons t (DVec.cons d.training (DVec.cons d.testing
        (DVec.cons d.trainNull (DVec.cons d.testComplete DVec.nil)))))))))
  have he (t : bSet B) := (sectionAdmissibilityFormula_realize rule d.obsGraph d.labelGraph d.obsCarrier
    d.labelCarrier t d.training d.testing d.trainNull d.testComplete).symm
  intro t u
  change (t =ᴮ u) ⊓ sectionAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
    d.training d.testing d.trainNull d.testComplete ≤ sectionAdmissibilityValue rule d.obsGraph
    d.labelGraph d.obsCarrier d.labelCarrier u d.training d.testing d.trainNull d.testComplete
  rw [he t,he u]
  have hArgs : (t =ᴮ u) ≤ ⨅ j : Fin 10, (V B).eq ((args t).nth j.val j.isLt) ((args u).nth j.val j.isLt) := by
    apply le_iInf
    intro j
    fin_cases j <;> first | exact le_rfl | exact bSet.bv_refl
  exact (inf_le_inf_right _ hArgs).trans
    (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) _ _ sectionAdmissibilityFormula DVec.nil)

set_option maxHeartbeats 1500000 in
open Fol in
theorem modelProbabilityAdmissibility_target_ext (d : ModelRiskCutNames B) (rule : bSet B) :
    bSet.B_ext (fun t => probabilityAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess) := by
  let args (t : bSet B) : DVec (bSet B) 13 :=
    DVec.cons rule (DVec.cons d.obsGraph (DVec.cons d.labelGraph (DVec.cons d.obsCarrier (DVec.cons d.labelCarrier
      (DVec.cons t (DVec.cons d.training (DVec.cons d.testing (DVec.cons d.trainComplete (DVec.cons d.testMeasure
        (DVec.cons d.rationals (DVec.cons d.reals (DVec.cons d.realRatLess DVec.nil))))))))))))
  have he (t : bSet B) := (probabilityAdmissibilityFormula_realize rule d.obsGraph d.labelGraph d.obsCarrier
    d.labelCarrier t d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess).symm
  intro t u
  change (t =ᴮ u) ⊓ probabilityAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
    d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess ≤
    probabilityAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier u
      d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess
  rw [he t,he u]
  have hArgs : (t =ᴮ u) ≤ ⨅ j : Fin 13, (V B).eq ((args t).nth j.val j.isLt) ((args u).nth j.val j.isLt) := by
    apply le_iInf
    intro j
    fin_cases j <;> first | exact le_rfl | exact bSet.bv_refl
  exact (inf_le_inf_right _ hArgs).trans
    (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) _ _ probabilityAdmissibilityFormula DVec.nil)

theorem namedTargetCover_all_of_checked {Γ : B} {T : bSet B} (t : (omegaOne : bSet B).type → bSet B)
    (hCover : ∀ u : bSet B, Γ ⊓ (u ∈ᴮ T) ≤ ⨆ i, u =ᴮ t i)
    (A : bSet B → B) (hExt : bSet.B_ext A) (hA : ∀ i, Γ ≤ A (t i)) :
    ∀ u : bSet B, Γ ⊓ (u ∈ᴮ T) ≤ A u := by
  intro u
  refine (le_inf le_rfl (hCover u)).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  exact (le_inf (bSet.bv_symm inf_le_right) (inf_le_left.trans (inf_le_left.trans (hA i)))).trans (hExt (t i) u)

#print axioms namedTestMeasureNullInvariant_of_probability
#print axioms modelSectionAdmissibility_target_ext
#print axioms modelProbabilityAdmissibility_target_ext

end A4CH
