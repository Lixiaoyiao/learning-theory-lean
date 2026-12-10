import A4CHBayesMixedCoverage
import A4CHMixedLearner

/-! The coordinated finite-Bayes proof for the actual mixed learner
uses the atomic-fibre high cover and the diffuse prefix high cover. -/

open A4Borel A4CodedNull A4SectionRisk A4BooleanReal Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 2400000 in
/-- The actual mixed named rule attains the finite-Bayes quantitative
bound when its completed test/training section clauses hold. Atomic
misses are covered by actual named test-null sets. -/
theorem modelRiskUpper_namedBayesMixed_of_BorelZero {Γ : B} (d : ModelRiskCutNames B)
    {σ graph nulls testNull : bSet B} {a : ℚ}
    {targets : OmegaScoreIndex B → bSet B}
    (L : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing) σ graph nulls)
    (P : NamedBayesScorePackage L d.obsGraph d.labelGraph targets a)
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (νGraph : NamedProbabilityCutGraph Γ d.testing d.testComplete d.testMeasure testNull)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (At atomic : bSet B) (fallback : bSet B → bSet B) (trainBorel threshold : bSet B) (q : ℚ) (hq : 2*(1-a) ≤ q)
    (hF : Γ ≤ ⨅ k : bSet B, (k ∈ᴮ modelDecisionDomain d) ⟹ (fallback k ∈ᴮ d.labelCarrier))
    (hf : ∀ x y, (x =ᴮ y) ≤ fallback x =ᴮ fallback y)
    (hA : Γ ≤ bSet.is_func atomic)
    (hATotal : Γ ≤ ⨅ k : bSet B, ((k ∈ᴮ modelDecisionDomain d) ⊓ atomicDecisionCase At k) ⟹
      ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair k y ∈ᴮ atomic))
    (hObs : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTarget : ∀ i, Γ ≤ targets i ∈ᴮ d.targets)
    (hCover : ∀ t : bSet B, Γ ⊓ (t ∈ᴮ d.targets) ≤ ⨆ i, t =ᴮ targets i)
    (arith : NamedUpperGridArithmetic Γ d) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hTrain : Γ ≤ bSet.is_func d.trainMeasure)
    (hTrainComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hTrainNull : Γ ≤ sigmaIdealClosureValue d.trainNull) (hTrainNullMeas : Γ ≤ d.trainNull ⊆ᴮ d.trainComplete)
    (hBad : ∀ i, (Γ ≤ namedBayesPrefixBad P i ∈ᴮ σ) ∧ (Γ ≤ L.mass (namedBayesPrefixBad P i) =ᴮ checkedCut 0))
    (hRat : ∀ p : ℚ, Γ ≤ rationalTag p ∈ᴮ d.rationals)
    (hThreshold : Γ ≤ bSet.pair (rationalTag q) threshold ∈ᴮ d.ratLess)
    (hSection : ∀ t : bSet B, Γ ⊓ (t ∈ᴮ d.targets) ≤
      sectionAdmissibilityValue (modelMixedRule d At atomic (namedBayesPrefixRule P fallback))
        d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing d.trainNull d.testComplete)
    (hProbability : ∀ t : bSet B, Γ ⊓ (t ∈ᴮ d.targets) ≤
      probabilityAdmissibilityValue (modelMixedRule d At atomic (namedBayesPrefixRule P fallback)) d.obsGraph d.labelGraph d.obsCarrier
        d.labelCarrier t d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess)
    (hAtomic : ∀ i s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ At) ≤
      ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ ((F ∈ᴮ d.testComplete) ⊓
        (namedRelativeComplement (namedRelationSection d.testing (P.score.layers i).support s)
          (namedModelSuccessSection d atomic (targets i) s) ⊆ᴮ F)))
    (hProductSection : ∀ H : bSet B, Γ ≤ H ∈ᴮ σ →
      ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ namedRelationSection d.testing H s ∈ᴮ d.testComplete)
    (hProductSublevels : ∀ H : bSet B, Γ ≤ H ∈ᴮ σ → Γ ≤ namedProxyProbabilitySublevels d H)
    (hProductFubini : namedProductUpperFubini (Γ := Γ) (d := d) (σ := σ) L.mass μ.mass) :
    Γ ≤ riskUpperValue d threshold := by
  let diffuse := namedBayesPrefixRule P fallback
  let rule := modelMixedRule d At atomic diffuse
  have hRule : Γ ≤ d.admissible rule := by
    refine le_inf ?_ (le_iInf fun t => ?_)
    · have hD := namedOmegaStrictPredictor_is_function P.score d.obsCarrier d.labelCarrier d.obsGraph
        d.labelGraph targets fallback hF hf (hLab.trans inf_le_left)
      apply modelMixedRule_ruleGraph_of_components d At atomic diffuse hA
        (hD.trans (inf_le_left.trans inf_le_left)) hATotal
      apply le_iInf
      intro k
      rw [← deduction]
      exact (le_inf (inf_le_left.trans ((hD.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ k)))
        (inf_le_right.trans inf_le_left)).trans bv_imp_elim
    · rw [← deduction]
      exact le_inf (hSection t) (hProbability t)
  have hTest := νGraph.function.trans (inf_le_left.trans inf_le_left)
  have hTestEmpty := ν.finite.empty_mem
  have hTestNull : Γ ≤ (∅ : bSet B) ∈ᴮ testNull :=
    (le_inf (le_inf le_rfl hTestEmpty) ν.finite.empty).trans (le_bihimp_iff.mp (ν.null_iff _)).2
  have hAll (i : OmegaScoreIndex B) (m : ℕ) (hm : 0 < m) :
      Γ ≤ (d.below rule (targets i) (bSet.of_nat m) (rationalTag q))ᶜ := by
    let H := namedBayesPrefixGoodHigh P i
    have hJoint := namedBayesPrefixGoodHigh_mass_of_BorelZero P i (hBad i).1 (hBad i).2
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
      exact inf_le_left.trans (namedBayesMixed_goodHigh_miss P At atomic fallback hf hTarget hObs hLab
        hTestNull hTestEmpty i s (hAtomic i s))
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

theorem modelRiskUpper_namedBayesMixed {Γ : B} (d : ModelRiskCutNames B)
    {σ graph nulls testNull : bSet B} {a : ℚ}
    {targets : OmegaScoreIndex B → bSet B}
    (L : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing) σ graph nulls)
    (P : NamedBayesScorePackage L d.obsGraph d.labelGraph targets a)
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (νGraph : NamedProbabilityCutGraph Γ d.testing d.testComplete d.testMeasure testNull)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (At atomic : bSet B) (fallback : bSet B → bSet B) (trainBorel threshold : bSet B) (q : ℚ) (hq : 2*(1-a) ≤ q)
    (hF : Γ ≤ ⨅ k : bSet B, (k ∈ᴮ modelDecisionDomain d) ⟹ (fallback k ∈ᴮ d.labelCarrier))
    (hf : ∀ x y, (x =ᴮ y) ≤ fallback x =ᴮ fallback y)
    (hA : Γ ≤ bSet.is_func atomic)
    (hATotal : Γ ≤ ⨅ k : bSet B, ((k ∈ᴮ modelDecisionDomain d) ⊓ atomicDecisionCase At k) ⟹
      ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair k y ∈ᴮ atomic))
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
      sectionAdmissibilityValue (modelMixedRule d At atomic (namedBayesPrefixRule P fallback))
        d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing d.trainNull d.testComplete)
    (hProbability : ∀ t : bSet B, Γ ⊓ (t ∈ᴮ d.targets) ≤
      probabilityAdmissibilityValue (modelMixedRule d At atomic (namedBayesPrefixRule P fallback)) d.obsGraph d.labelGraph d.obsCarrier
        d.labelCarrier t d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess)
    (hAtomic : ∀ i s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ At) ≤
      ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ ((F ∈ᴮ d.testComplete) ⊓
        (namedRelativeComplement (namedRelationSection d.testing (P.score.layers i).support s)
          (namedModelSuccessSection d atomic (targets i) s) ⊆ᴮ F)))
    (hProductSection : ∀ H : bSet B, Γ ≤ H ∈ᴮ σ →
      ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ namedRelationSection d.testing H s ∈ᴮ d.testComplete)
    (hProductSublevels : ∀ H : bSet B, Γ ≤ H ∈ᴮ σ → Γ ≤ namedProxyProbabilitySublevels d H)
    (hProductFubini : namedProductUpperFubini (Γ := Γ) (d := d) (σ := σ) L.mass μ.mass) :
    Γ ≤ riskUpperValue d threshold := by
  have hBad (i : OmegaScoreIndex B) :
      (Γ ≤ namedBayesPrefixBad P i ∈ᴮ σ) ∧ (Γ ≤ L.mass (namedBayesPrefixBad P i) =ᴮ checkedCut 0) := by
    have hN := namedBayesPrefixBad_null P hJointNull i
    have hB := bSet.mem_of_mem_subset hJointNullMeas hN
    exact ⟨hB,(le_inf (le_inf le_rfl hB) hN).trans (le_bihimp_iff.mp (L.null_iff _)).1⟩
  exact modelRiskUpper_namedBayesMixed_of_BorelZero d L P μ νGraph ν At atomic fallback trainBorel threshold q hq
    hF hf hA hATotal hObs hLab hTarget hCover arith hLess hTrain hTrainComplete hTrainNull hTrainNullMeas hBad
    hRat hThreshold hSection hProbability hAtomic hProductSection hProductSublevels hProductFubini

#print axioms modelRiskUpper_namedBayesMixed

end A4CH
