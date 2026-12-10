import A4CHBayesPrefixGoodHigh

/-! Force the literal uniform CH upper cut for the actual named
prefix predictor obtained from finite-prior Bayes feasibility. -/

open A4Borel A4CodedNull A4SectionRisk A4BooleanReal Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 2400000 in
/-- The finite-Bayes score package produces a specific typed predictor.
Ordinary test-first admissibility clauses for that predictor and the
product-law section/Fubini ports suffice for its actual all-target risk. -/
theorem modelRiskUpper_namedBayesPrefix {Γ : B} (d : ModelRiskCutNames B)
    {σ graph nulls testNull : bSet B} {a : ℚ}
    {targets : OmegaScoreIndex B → bSet B}
    (L : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing) σ graph nulls)
    (P : NamedBayesScorePackage L d.obsGraph d.labelGraph targets a)
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (νGraph : NamedProbabilityCutGraph Γ d.testing d.testComplete d.testMeasure testNull)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (fallback : bSet B → bSet B) (trainBorel threshold : bSet B) (q : ℚ) (hq : 2*(1-a) ≤ q)
    (hF : Γ ≤ ⨅ k : bSet B, (k ∈ᴮ modelDecisionDomain d) ⟹ (fallback k ∈ᴮ d.labelCarrier))
    (hf : ∀ x y, (x =ᴮ y) ≤ fallback x =ᴮ fallback y)
    (hObs : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTarget : ∀ i, Γ ≤ targets i ∈ᴮ d.targets)
    (hCover : ∀ t : bSet B, Γ ⊓ (t ∈ᴮ d.targets) ≤ ⨆ i, t =ᴮ targets i)
    (arith : NamedUpperGridArithmetic Γ d) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hTrain : Γ ≤ bSet.is_func d.trainMeasure)
    (hTrainComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hTrainNull : Γ ≤ sigmaIdealClosureValue d.trainNull) (hTrainNullMeas : Γ ≤ d.trainNull ⊆ᴮ d.trainComplete)
    (hJointNull : Γ ≤ sigmaIdealClosureValue nulls) (hJointNullMeas : Γ ≤ nulls ⊆ᴮ σ)
    (hRat : ∀ p : ℚ, Γ ≤ rationalTag p ∈ᴮ d.rationals)
    (hThreshold : Γ ≤ bSet.pair (rationalTag q) threshold ∈ᴮ d.ratLess)
    (hSection : ∀ t : bSet B, Γ ⊓ (t ∈ᴮ d.targets) ≤
      sectionAdmissibilityValue (namedBayesPrefixRule P fallback)
        d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing d.trainNull d.testComplete)
    (hProbability : ∀ t : bSet B, Γ ⊓ (t ∈ᴮ d.targets) ≤
      probabilityAdmissibilityValue (namedBayesPrefixRule P fallback) d.obsGraph d.labelGraph d.obsCarrier
        d.labelCarrier t d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess)
    (hProductSection : ∀ H : bSet B, Γ ≤ H ∈ᴮ σ →
      ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ namedRelationSection d.testing H s ∈ᴮ d.testComplete)
    (hProductSublevels : ∀ H : bSet B, Γ ≤ H ∈ᴮ σ → Γ ≤ namedProxyProbabilitySublevels d H)
    (hProductFubini : namedProductUpperFubini (Γ := Γ) (d := d) (σ := σ) L.mass μ.mass) :
    Γ ≤ riskUpperValue d threshold := by
  let rule := namedBayesPrefixRule P fallback
  have hRule : Γ ≤ d.admissible rule := by
    refine le_inf ?_ (le_iInf fun t => ?_)
    · exact namedPrefixRule_ruleGraphValue d.training d.testing d.obsCarrier omegaOne d.labelCarrier
        _ _ _ fallback (bSet.check_Ord PSet.aleph_one_Ord) hF hf
        (namedOmegaLabels_is_func _ _ _ _ _ (hLab.trans inf_le_left))
    · rw [← deduction]
      exact le_inf (hSection t) (hProbability t)
  have hTest := νGraph.function.trans (inf_le_left.trans inf_le_left)
  have hTestEmpty := ν.finite.empty_mem
  have hTestNull : Γ ≤ (∅ : bSet B) ∈ᴮ testNull :=
    (le_inf (le_inf le_rfl hTestEmpty) ν.finite.empty).trans (le_bihimp_iff.mp (ν.null_iff _)).2
  have hAll (i : OmegaScoreIndex B) (m : ℕ) (hm : 0 < m) :
      Γ ≤ (d.below rule (targets i) (bSet.of_nat m) (rationalTag q))ᶜ := by
    let H := namedBayesPrefixGoodHigh P i
    have hJoint := namedBayesPrefixGoodHigh_mass P hJointNull hJointNullMeas i
    obtain ⟨f,hf'⟩ := exists_namedHighScore_of_sublevels d H ν μ.finite.sigma arith.reals hLess hTest hRat
      (hProductSection H hJoint.1) (hProductSublevels H hJoint.1)
    obtain ⟨N,hN,g,hg⟩ := exists_namedLearnerScore_of_admissibility d rule (targets i) ν μ.finite.sigma
      hTrainNullMeas arith.reals hLess hTest hRat ((le_inf le_rfl (hTarget i)).trans (hSection _))
      ((le_inf le_rfl (hTarget i)).trans (hProbability _))
    have hN' := bSet.mem_of_mem_subset hTrainNullMeas hN
    have hN0 : Γ ≤ μ.mass N =ᴮ checkedCut 0 :=
      (le_inf (le_inf le_rfl hN') hN).trans (le_bihimp_iff.mp (μ.null_iff N)).1
    have hDom : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤ f.value s ⊆ᴮ g.value s := by
      apply namedSectionScore_le_of_testNull d νGraph ν f g hf' hg
      intro s
      apply le_iSup_of_le ∅
      refine le_inf (inf_le_left.trans (inf_le_left.trans hTestNull))
        (le_inf (inf_le_left.trans (inf_le_left.trans hTestEmpty)) ?_)
      let A := namedRelationSection d.testing H s
      let C := namedModelSuccessSection d rule (targets i) s
      have hAC : Γ ⊓ (s ∈ᴮ d.training) ≤ A ⊆ᴮ C :=
        namedBayesPrefixGoodHigh_section_subset P fallback hf hTarget hObs hLab i s
      rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,namedRelativeComplement_mem]
      let Δ := ((Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ) ⊓ ((x ∈ᴮ A) ⊓ (x ∈ᴮ C)ᶜ)
      have hc : Δ ≤ x ∈ᴮ C := bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hAC))
        (inf_le_right.trans inf_le_left)
      exact ((le_inf hc (inf_le_right.trans inf_le_right)).trans_eq inf_compl_eq_bot).trans bot_le
    have hBound : Γ ≤ checkedCut (1-q) ⊆ᴮ checkedCut (1-2*(1-a)) := by
      rw [checkedCut_subset_checked,if_pos (by linarith)]
      exact le_top
    exact modelRuleGrid_noBelow_of_high d rule (targets i) N trainBorel (L.mass H) q arith
      f g μ hTrainComplete hTrainNull hN' hN0 hTrain hTest hg hDom (bSet.subset_trans' hBound hJoint.2)
      m hm (hProductFubini H f hJoint.1 hf' m hm)
  refine modelRiskUpper_of_checked_noBelow d rule threshold q arith.natZero (hRat q) hThreshold hRule ?_
  intro t m hm
  let Δ := Γ ⊓ (t ∈ᴮ d.targets)
  change Δ ≤ _
  refine (le_inf le_rfl (hCover t)).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  exact (le_inf (bSet.bv_symm inf_le_right) (inf_le_left.trans (inf_le_left.trans (hAll i m hm)))).trans
    (bSet.B_ext_neg (h := modelBelow_target_ext d rule (bSet.of_nat m) (rationalTag q)) (targets i) t)

#print axioms modelRiskUpper_namedBayesPrefix

end A4CH
