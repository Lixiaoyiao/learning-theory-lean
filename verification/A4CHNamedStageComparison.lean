import A4CHNamedBayesUnit
import A4CHBayesDirectSumComparison
import A4CHNamedActualBayesRiskLower
import A4CHAtomicGridUpperArithmetic

/-! Assemble the shared finite-prior cut directly into the actual
asymptotic risk comparison, using the validated single experiment and
the real test-first product risk lower theorem. -/

open A4Borel A4BooleanReal A4SectionRisk A4LearningCuts Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B T : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 1700000 in
/-- The two experiments share the same named single-task Bayes cut.
The product input is an analytic finite-prior tensor bound and the
ordinary named experiment geometry. The literal lower risk cut is derived. -/
theorem namedBayesRiskBridge_of_actualCaps {G : B} (d dr : ModelRiskCutNames B) (r : ℕ)
    (t : T → bSet B) {baseFamily : bSet B} {base : bSet B → bSet B}
    (baseLaw : NamedFiniteCutLaw G (bSet.prod d.training d.testing) baseFamily base)
    (baseOne : G ≤ base (bSet.prod d.training d.testing) =ᴮ checkedCut 1)
    (hObsAgree : ∀ i j, G ≤ graphAgreementEvent (bSet.prod d.training d.testing) d.obsGraph (t i) (t j) ∈ᴮ baseFamily)
    (hLabAgree : ∀ i j, G ≤ graphAgreementEvent (bSet.prod d.training d.testing) d.labelGraph (t i) (t j) ∈ᴮ baseFamily)
    {testNull jointGraph jointNull : bSet B}
    (train : NamedProbabilityCutReading G dr.training dr.trainComplete dr.trainMeasure dr.trainNull)
    (test : NamedProbabilityCutReading G dr.testing dr.testComplete dr.testMeasure testNull)
    (joint : NamedProbabilityCutReading G (bSet.prod dr.training dr.testing)
      (namedProductBorel dr.training dr.testing dr.trainComplete dr.testComplete) jointGraph jointNull)
    (hRect : NamedRectangleProductLaw G dr.trainComplete dr.testComplete train.mass test.mass joint.mass)
    (trainBorel : bSet B) (hComplete : dr.trainComplete = namedCompletedFamily dr.training trainBorel dr.trainNull)
    (hNull : G ≤ A4CodedNull.sigmaIdealClosureValue dr.trainNull) (hNulls : G ≤ dr.trainNull ⊆ᴮ dr.trainComplete)
    (hLess : dr.realRatLess = modelRealRationalLessGraph B)
    (hProb : G ≤ bSet.is_function dr.testComplete (roundedCutCarrier B) dr.testMeasure)
    (hObs : G ≤ bSet.is_function (bSet.prod dr.targets (bSet.prod dr.training dr.testing)) dr.obsCarrier dr.obsGraph)
    (hLab : G ≤ bSet.is_function (bSet.prod dr.targets (bSet.prod dr.training dr.testing)) dr.labelCarrier dr.labelGraph)
    (hTar : ∀ u : Fin r → T, G ≤ atomicTupleName r (fun i => t (u i)) ∈ᴮ dr.targets)
    (hBorel : ∀ (n : ℕ) (f : Fin (n+1) → T) (p : BayesPattern (Fin r → Fin (n+1))), G ≤
      namedBayesPattern (bSet.prod dr.training dr.testing) dr.obsGraph dr.labelGraph
        (fun u => atomicTupleName r (fun i => t (f (u i)))) p ∈ᴮ
          namedProductBorel dr.training dr.testing dr.trainComplete dr.testComplete)
    (hSingle : ∀ Δ : B, Δ ≤ G → ∀ a c l : ℚ, 0 ≤ a → a < c → c ≤ 1 → 2*(1-a) < l →
      (∀ (n : ℕ) (f : Fin (n+1) → T) (π : RationalPrior (Fin (n+1))),
        Δ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation (bSet.prod d.training d.testing)
          d.obsGraph d.labelGraph (fun i => t (f i)) base π) →
      Δ ≤ riskUpperValue (atomicGridNames d) (rationalTag l))
    (hCap : ∀ (Δ : B), Δ ≤ G → ∀ (n : ℕ) (f : Fin (n+1) → T) (π : RationalPrior (Fin (n+1))) (c : ℚ),
      0 ≤ c → c ≤ 1 →
      (Δ ≤ namedFinitePriorBayesExpectation (bSet.prod d.training d.testing)
        d.obsGraph d.labelGraph (fun i => t (f i)) base π ⊆ᴮ checkedCut c) →
      Δ ≤ namedFinitePriorBayesExpectation (bSet.prod dr.training dr.testing) dr.obsGraph dr.labelGraph
        (fun u : Fin r → Fin (n+1) => atomicTupleName r (fun i => t (f (u i)))) joint.mass (π.iid r) ⊆ᴮ
        checkedCut (c^r)) :
    NamedBayesRiskBridge (atomicGridNames d) (atomicGridNames dr) r G
      (fun _ f π => namedFinitePriorBayesExpectation (bSet.prod d.training d.testing)
        d.obsGraph d.labelGraph (fun i => t (f i)) base π) := by
  refine ⟨fun _ f π => namedFinitePriorBayesExpectation_unit baseLaw baseOne _ π
    (fun i j => hObsAgree (f i) (f j)) (fun i j => hLabAgree (f i) (f j)), hSingle, ?_⟩
  intro Δ hD n f π c u hc hc1 hu hBayes
  have hRect' : NamedRectangleProductLaw Δ dr.trainComplete dr.testComplete
      (train.on hD).mass (test.on hD).mass (joint.on hD).mass :=
    fun A C => (inf_le_inf_right _ (inf_le_inf_right _ hD)).trans (hRect A C)
  have arith := atomicGridNames_arithmetic dr
  have hZero := (atomicGridNames_upperArithmetic (Γ := Δ) dr).realZero
  have hRatLess (q : ℚ) (hq : u < q) :
      Δ ≤ bSet.pair (rationalTag u) (rationalTag q) ∈ᴮ (atomicGridNames dr).ratLess := by
    change Δ ≤ bSet.pair (groundRatTag B u) (groundRatTag B q) ∈ᴮ (atomicGridNames dr).ratLess
    rw [atomicGridNames_rat_lt,if_pos hq]
    exact le_top
  exact riskLowerValue_of_actualNamedFinitePriorBayes (atomicGridNames dr)
    (fun v : Fin r → Fin (n+1) => atomicTupleName r (fun i => t (f (v i)))) (π.iid r)
    (train.on hD) (test.on hD) (joint.on hD) hRect' trainBorel hComplete (hD.trans hNull) (hD.trans hNulls)
    rfl hLess (fun q => le_top.trans (atomicGridNames_rat_mem dr q)) (hD.trans hProb)
    (hD.trans hObs) (hD.trans hLab) (fun v => hD.trans (hTar (f ∘ v)))
    (fun p => hD.trans (hBorel n f p)) (c^r) u hu (hCap Δ hD n f π c hc hc1 hBayes)
    rfl rfl hZero rfl rfl arith.natOrder arith.successor hRatLess

#print axioms namedBayesRiskBridge_of_actualCaps

end A4CH
