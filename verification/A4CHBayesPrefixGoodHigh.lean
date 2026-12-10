import A4CHScoresFromNamedBayes
import A4CHNamedOmegaPredictorFibre
import A4CHRuleTargetUpperFromSections

/-! Run the actual named prefix predictor built from a single
finite-Bayes coherent score package through the literal upper grid. -/

open A4Borel A4CodedNull A4SectionRisk A4BooleanReal Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def modelBelowTargetArgs (d : ModelRiskCutNames B) (rule t m q : bSet B) : DVec (bSet B) 20 :=
  DVec.cons rule (DVec.cons d.obsGraph (DVec.cons d.labelGraph (DVec.cons d.obsCarrier
    (DVec.cons d.labelCarrier (DVec.cons t (DVec.cons d.training (DVec.cons d.testing
    (DVec.cons d.testMeasure (DVec.cons d.reals (DVec.cons d.floor (DVec.cons m
    (DVec.cons d.trainMeasure (DVec.cons d.natOrder (DVec.cons d.succ (DVec.cons d.addWeight
    (DVec.cons d.natZero (DVec.cons d.realZero (DVec.cons d.gridLess (DVec.cons q DVec.nil)))))))))))))))))))

set_option maxHeartbeats 1500000 in
open Fol in
theorem modelBelow_target_ext (d : ModelRiskCutNames B) (rule m q : bSet B) :
    bSet.B_ext (fun t => d.below rule t m q) := by
  have he (t : bSet B) : d.below rule t m q = boolean_realize_bounded_formula (S := V B)
      (modelBelowTargetArgs d rule t m q) gridBelowFormula DVec.nil :=
    (gridBelowFormula_realize rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor m d.trainMeasure d.natOrder d.succ d.addWeight d.natZero d.realZero d.gridLess q).symm
  intro t u
  change (t =ᴮ u) ⊓ d.below rule t m q ≤ d.below rule u m q
  rw [he,he]
  have hArgs : (t =ᴮ u) ≤ ⨅ j : Fin 20, (V B).eq
      ((modelBelowTargetArgs d rule t m q).nth j.val j.isLt)
      ((modelBelowTargetArgs d rule u m q).nth j.val j.isLt) := by
    apply le_iInf
    intro j
    fin_cases j <;> first | exact le_rfl | exact bSet.bv_refl
  exact (inf_le_inf_right _ hArgs).trans
    (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) _ _ gridBelowFormula DVec.nil)

section
variable {Γ : B} {d : ModelRiskCutNames B} {σ graph nulls : bSet B} {a : ℚ}
variable {L : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing) σ graph nulls}
variable {targets : OmegaScoreIndex B → bSet B}
variable (P : NamedBayesScorePackage L d.obsGraph d.labelGraph targets a)

def namedBayesPrefixBad (i : OmegaScoreIndex B) : bSet B :=
  namedBadUnion (bSet.prod d.training d.testing) ((omegaOne : bSet B).func i)
    (namedOmegaScoreTable (namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph targets i))

def namedBayesPrefixGoodHigh (i : OmegaScoreIndex B) : bSet B :=
  namedRelativeComplement (P.score.layers i).support (namedBayesPrefixBad P i)

def namedBayesPrefixRule (fallback : bSet B → bSet B) : bSet B :=
  namedOmegaStrictPredictor P.score d.obsCarrier d.labelCarrier d.obsGraph d.labelGraph targets fallback

theorem namedBayesPrefixBad_null (hIdeal : Γ ≤ sigmaIdealClosureValue nulls) (i : OmegaScoreIndex B) :
    Γ ≤ namedBayesPrefixBad P i ∈ᴮ nulls := by
  have hi : Γ ≤ (omegaOne : bSet B).func i ∈ᴮ omegaOne := by
    rw [omegaOne_checkedIndex_cover]
    exact le_iSup_of_le i bSet.bv_refl
  have hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ nulls :=
    (le_inf (le_inf le_rfl L.finite.empty_mem) L.finite.empty).trans (le_bihimp_iff.mp (L.null_iff _)).2
  exact namedOmegaScoreTable_prefix_null _ hi hIdeal hEmpty (fun j => P.pairNull i j)

theorem namedBayesPrefixGoodHigh_mass_of_BorelZero (i : OmegaScoreIndex B)
    (hBadBorel : Γ ≤ namedBayesPrefixBad P i ∈ᴮ σ)
    (hBadZero : Γ ≤ L.mass (namedBayesPrefixBad P i) =ᴮ checkedCut 0) :
    (Γ ≤ namedBayesPrefixGoodHigh P i ∈ᴮ σ) ∧
    Γ ≤ checkedCut (1-2*(1-a)) ⊆ᴮ L.mass (namedBayesPrefixGoodHigh P i) := by
  let X := bSet.prod d.training d.testing
  let H := (P.score.layers i).support
  let N := namedBayesPrefixBad P i
  let U := namedBayesPrefixGoodHigh P i
  let F := namedRelativeComplement X H
  have hH : Γ ≤ H ∈ᴮ σ := (P.score.layers i).support_measurable L.finite.sigma
  have hN' : Γ ≤ N ∈ᴮ σ := hBadBorel
  have hN0 : Γ ≤ L.mass N =ᴮ checkedCut 0 := hBadZero
  have hU : Γ ≤ U ∈ᴮ σ := namedEventDifference_sigma L.finite.sigma hH hN'
  have hAgree : Γ ≤ namedAgreesOff U H N := by
    apply le_iInf
    intro z
    rw [← deduction,show (z ∈ᴮ U) = (z ∈ᴮ H) ⊓ (z ∈ᴮ N)ᶜ from namedRelativeComplement_mem ..]
    exact le_inf (deduction.mp (inf_le_right.trans inf_le_left)) (deduction.mp (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
  have he := L.finite.eq_of_agreesOff hU hH hN' hN0 hAgree
  have hF := namedRelativeComplement_sigma L.finite.sigma hH
  have hFsum : Γ ≤ addCut (L.mass F) (L.mass H) =ᴮ checkedCut 1 := bSet.bv_trans
    ((le_inf (le_inf le_rfl (le_inf hF hH)) (namedEventDifference_disjoint Γ X H)).trans (L.finite.disjointAdd F H))
    (bSet.bv_trans ((le_inf le_rfl (namedEventDifference_union_of_subset (sigmaEvent_subset L.finite.sigma hH))).trans
      (L.finite.congr _ _)) L.one)
  have hMass := successCut_of_failureUpper ((le_inf le_rfl hH).trans (L.finite.typed _)) hFsum (P.failure i)
  exact ⟨hU,bSet.bv_rw'' (bSet.bv_symm he) hMass bSet.B_ext_subset_right⟩

theorem namedBayesPrefixGoodHigh_mass
    (hIdeal : Γ ≤ sigmaIdealClosureValue nulls) (hNullMeas : Γ ≤ nulls ⊆ᴮ σ) (i : OmegaScoreIndex B) :
    (Γ ≤ namedBayesPrefixGoodHigh P i ∈ᴮ σ) ∧
    Γ ≤ checkedCut (1-2*(1-a)) ⊆ᴮ L.mass (namedBayesPrefixGoodHigh P i) := by
  have hN := namedBayesPrefixBad_null P hIdeal i
  have hN' := bSet.mem_of_mem_subset hNullMeas hN
  exact namedBayesPrefixGoodHigh_mass_of_BorelZero P i hN'
    ((le_inf (le_inf le_rfl hN') hN).trans (le_bihimp_iff.mp (L.null_iff _)).1)

theorem namedBayesPrefixGoodHigh_section_subset (fallback : bSet B → bSet B)
    (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r)
    (targets_mem : ∀ i, Γ ≤ targets i ∈ᴮ d.targets)
    (hObs : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (i : OmegaScoreIndex B) (s : bSet B) :
    Γ ⊓ (s ∈ᴮ d.training) ≤ namedRelationSection d.testing (namedBayesPrefixGoodHigh P i) s ⊆ᴮ
      namedModelSuccessSection d (namedBayesPrefixRule P fallback) (targets i) s :=
  namedOmegaStrictPredictor_high_good_fibre_subset_success P.score targets i fallback hf
    inf_le_right (inf_le_left.trans (targets_mem i)) (inf_le_left.trans hObs) (inf_le_left.trans hLab)

end

#print axioms namedBayesPrefixGoodHigh_mass
#print axioms namedBayesPrefixGoodHigh_section_subset

end A4CH
