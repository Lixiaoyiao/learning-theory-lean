import A4CHNamedStageComparison
import A4CHNamedIidTrainingRiskLaws
import A4CHNamedSplitIidRiskLaws
import A4CHNamedActualSplitIidBayesCap
import A4CHNamedBayesPatternRectangle
import A4CHNamedIidSplitGraphReadings
import A4CHNamedSplitBayesBorel

/-! The single and split iid laws share one Bayes comparison. The
product cap and literal lower risk are proved from the named data. -/

open A4Borel A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B T : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev comparisonPatternFintype {Θ : Type} [Fintype Θ]
    (r : ℕ) (h : DecidableEq (Fin r → Θ)) : Fintype (BayesPattern (Fin r → Θ)) :=
  let row := @Pi.instFintype (Fin r → Θ) (fun _ => Bool) h inferInstance (fun _ => Bool.fintype)
  let table := @Pi.instFintype (Fin r → Θ) (fun _ => (Fin r → Θ) → Bool) h inferInstance (fun _ => row)
  @instFintypeProd _ _ table table

set_option maxHeartbeats 3500000 in
/-- The explicitly constructed single-stage and split iid probability
laws give the direct-sum bridge once the named graph readouts are
compatible. The single-cut proof can come from either verified learner. -/
theorem namedBayesRiskBridge_of_iid_laws {G : B} {X σ graph nulls : bSet B}
    {μ : NamedProbabilityCutReading G X σ graph nulls} {n r : ℕ}
    {singleNames productNames : ModelRiskCutNames B}
    (K : NamedIidTrainingRiskLaws μ n singleNames)
    (L : NamedSplitIidRiskLaws K.train K.test r productNames)
    (t : T → bSet B) (trainObs testLabel : bSet B)
    (hObs : G ≤ bSet.is_func K.d.obsGraph) (hLab : G ≤ bSet.is_func K.d.labelGraph)
    (ho : G ≤ bSet.is_func trainObs) (hl : G ≤ bSet.is_func testLabel)
    (hBaseRead : ∀ s x : bSet B, ∃ a y : T → bSet B, ∀ i,
      let D := (G ⊓ (s ∈ᴮ K.d.training)) ⊓ (x ∈ᴮ K.d.testing)
      D ≤ (bSet.pair (bSet.pair (t i) (bSet.pair s x)) (a i) ∈ᴮ K.d.obsGraph) ⊓
        (bSet.pair (bSet.pair (t i) s) (a i) ∈ᴮ trainObs) ⊓
        (bSet.pair (bSet.pair (t i) (bSet.pair s x)) (y i) ∈ᴮ K.d.labelGraph) ⊓
        (bSet.pair (bSet.pair (t i) x) (y i) ∈ᴮ testLabel))
    (hTrainAgree : ∀ i j, G ≤ graphAgreementEvent K.d.training trainObs (t i) (t j) ∈ᴮ K.d.trainComplete)
    (hTestAgree : ∀ i j, G ≤ graphAgreementEvent K.d.testing testLabel (t i) (t j) ∈ᴮ K.d.testComplete)
    (hObsAgree : ∀ i j, G ≤ graphAgreementEvent (bSet.prod K.d.training K.d.testing) K.d.obsGraph (t i) (t j) ∈ᴮ
      namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete)
    (hLabAgree : ∀ i j, G ≤ graphAgreementEvent (bSet.prod K.d.training K.d.testing) K.d.labelGraph (t i) (t j) ∈ᴮ
      namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete)
    (hSplitRead : ∀ (Δ : B), Δ ≤ G → ∀ (m : ℕ) (f : Fin (m+1) → T),
      HasNamedIidSplitPatternReadings Δ r (namedSplitCarrier r K.d.training K.d.testing) L.d.obsGraph L.d.labelGraph
        (fun _ => bSet.prod K.d.training K.d.testing) (fun _ => K.d.obsGraph) (fun _ => K.d.labelGraph)
        (fun _ i => t (f i)))
    (hProdObs : G ≤ bSet.is_function (bSet.prod L.d.targets (bSet.prod L.d.training L.d.testing))
      L.d.obsCarrier L.d.obsGraph)
    (hProdLab : G ≤ bSet.is_function (bSet.prod L.d.targets (bSet.prod L.d.training L.d.testing))
      L.d.labelCarrier L.d.labelGraph)
    (hProdT : ∀ u : Fin r → T, G ≤ atomicTupleName r (fun i => t (u i)) ∈ᴮ L.d.targets)
    (hSingle : ∀ Δ : B, Δ ≤ G → ∀ a c l : ℚ, 0 ≤ a → a < c → c ≤ 1 → 2*(1-a) < l →
      (∀ (m : ℕ) (f : Fin (m+1) → T) (π : RationalPrior (Fin (m+1))),
        Δ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation (bSet.prod K.d.training K.d.testing)
          K.d.obsGraph K.d.labelGraph (fun i => t (f i)) K.joint.mass π) →
      Δ ≤ riskUpperValue K.d (rationalTag l)) :
    NamedBayesRiskBridge (atomicGridNames K.d) (atomicGridNames L.d) r G
      (fun _ f π => namedFinitePriorBayesExpectation (bSet.prod K.d.training K.d.testing)
        K.d.obsGraph K.d.labelGraph (fun i => t (f i)) K.joint.mass π) := by
  let Z := bSet.prod K.d.training K.d.testing
  let W := bSet.prod L.d.training L.d.testing
  let A₀ (m : ℕ) (f : Fin (m+1) → T) (p : BayesPattern (Fin (m+1))) :=
    namedFactorBayesCell K.d.training trainObs (t ∘ f) p.1
  let C₀ (m : ℕ) (f : Fin (m+1) → T) (p : BayesPattern (Fin (m+1))) :=
    namedFactorBayesCell K.d.testing testLabel (t ∘ f) p.2
  have hA₀ (m : ℕ) (f : Fin (m+1) → T) (p : BayesPattern (Fin (m+1))) : G ≤ A₀ m f p ∈ᴮ K.d.trainComplete :=
    namedFactorBayesCell_sigma (t ∘ f) _ K.train.finite.sigma (fun i j => hTrainAgree (f i) (f j))
  have hC₀ (m : ℕ) (f : Fin (m+1) → T) (p : BayesPattern (Fin (m+1))) : G ≤ C₀ m f p ∈ᴮ K.d.testComplete :=
    namedFactorBayesCell_sigma (t ∘ f) _ K.test.finite.sigma (fun i j => hTestAgree (f i) (f j))
  have hF₀ (m : ℕ) (f : Fin (m+1) → T) (p : BayesPattern (Fin (m+1))) :
      G ≤ namedBayesPattern Z K.d.obsGraph K.d.labelGraph (t ∘ f) p =ᴮ bSet.prod (A₀ m f p) (C₀ m f p) :=
    namedBayesPattern_eq_rectangle (t ∘ f) p hObs hLab ho hl
      (fun s x => by
        obtain ⟨a,y,hAt⟩ := hBaseRead s x
        exact ⟨a ∘ f,y ∘ f,fun i => hAt (f i)⟩)
  have hBorel (m : ℕ) (f : Fin (m+1) → T) (q : BayesPattern (Fin r → Fin (m+1))) :
      G ≤ namedBayesPattern W L.d.obsGraph L.d.labelGraph
        (fun u => atomicTupleName r (fun i => t (f (u i)))) q ∈ᴮ
        namedProductBorel L.d.training L.d.testing L.d.trainComplete L.d.testComplete :=
    L.pattern_measurable (t ∘ f) K.d.obsGraph K.d.labelGraph (hSplitRead G le_rfl m f)
      (A₀ m f) (C₀ m f) (hA₀ m f) (hC₀ m f) (hF₀ m f) q
  let hTrainBorel : bSet B := namedIidCylinderSigma r (namedIidCarrier r K.d.training) K.d.trainComplete
  have hProb := L.testGraph.function
  have hUpper : ∀ Δ : B, Δ ≤ G → ∀ a c l : ℚ, 0 ≤ a → a < c → c ≤ 1 → 2*(1-a) < l →
      (∀ (m : ℕ) (f : Fin (m+1) → T) (π : RationalPrior (Fin (m+1))),
        Δ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation Z K.d.obsGraph K.d.labelGraph
          (fun i => t (f i)) K.joint.mass π) →
      Δ ≤ riskUpperValue (atomicGridNames K.d) (rationalTag l) := by
    rw [K.checked_names]
    exact hSingle
  have hCap (Δ : B) (hDG : Δ ≤ G) (m : ℕ) (f : Fin (m+1) → T) (π : RationalPrior (Fin (m+1)))
      (c : ℚ) (_ : 0 ≤ c) (_ : c ≤ 1)
      (hSingleCap : Δ ≤ namedFinitePriorBayesExpectation Z K.d.obsGraph K.d.labelGraph (t ∘ f) K.joint.mass π ⊆ᴮ checkedCut c) :
      Δ ≤ namedFinitePriorBayesExpectation W L.d.obsGraph L.d.labelGraph
        (fun u : Fin r → Fin (m+1) => atomicTupleName r (fun i => t (f (u i)))) L.joint.mass (π.iid r) ⊆ᴮ checkedCut (c^r) := by
    let A := A₀ m f
    let C := C₀ m f
    have hA (p : BayesPattern (Fin (m+1))) : Δ ≤ A p ∈ᴮ K.d.trainComplete := hDG.trans (hA₀ m f p)
    have hC (p : BayesPattern (Fin (m+1))) : Δ ≤ C p ∈ᴮ K.d.testComplete := hDG.trans (hC₀ m f p)
    have hF (p : BayesPattern (Fin (m+1))) :
        Δ ≤ namedBayesPattern Z K.d.obsGraph K.d.labelGraph (t ∘ f) p =ᴮ bSet.prod (A p) (C p) :=
      hDG.trans (hF₀ m f p)
    have hB₁ (p : BayesPattern (Fin (m+1))) : Δ ≤ namedBayesPattern Z K.d.obsGraph K.d.labelGraph
        (t ∘ f) p ∈ᴮ namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete :=
      namedBayesPattern_sigma (t ∘ f) p (hDG.trans K.joint.finite.sigma)
        (fun i j => hDG.trans (hObsAgree (f i) (f j))) (fun i j => hDG.trans (hLabAgree (f i) (f j)))
    have hTr : NamedIidCylinderLaw Δ r (namedIidCarrier r K.d.training) K.d.trainComplete K.train.mass L.trainBorel.mass :=
      fun E => (inf_le_inf_right _ hDG).trans (L.train_cylinders E)
    have hTe : NamedIidCylinderLaw Δ r (namedIidCarrier r K.d.testing) K.d.testComplete K.test.mass L.testBorel.mass :=
      fun E => (inf_le_inf_right _ hDG).trans (L.test_cylinders E)
    have hRect₁ : NamedRectangleProductLaw Δ K.d.trainComplete K.d.testComplete K.train.mass K.test.mass K.joint.mass :=
      fun U V => (inf_le_inf_right _ (inf_le_inf_right _ hDG)).trans (K.rect U V)
    have hRect : NamedRectangleProductLaw Δ L.d.trainComplete L.d.testComplete L.train.mass L.test.mass L.joint.mass :=
      fun U V => (inf_le_inf_right _ (inf_le_inf_right _ hDG)).trans (L.rect U V)
    have hRaw := actualNamedSplitIidBayesCap r L.d (t ∘ f) π
      (K.train.finite.on hDG) (K.test.finite.on hDG) (K.joint.finite.on hDG)
      (L.trainBorel.finite.on hDG) (L.testBorel.finite.on hDG) hTr hTe hRect₁ L.layout.1 L.layout.2
      (L.train.on hDG) (L.test.on hDG) (L.joint.on hDG) hRect (hDG.trans L.train_borel_in_completion)
      (hDG.trans L.test_borel_in_completion)
      (fun U => (inf_le_inf_right _ hDG).trans (L.train_borel_mass U))
      (fun U => (inf_le_inf_right _ hDG).trans (L.test_borel_mass U))
      A C hA hC hF hB₁ (hSplitRead Δ hDG m f) (fun q => hDG.trans (hBorel m f q)) c hSingleCap
    unfold namedFinitePriorBayesExpectation
    let U := Fin r → Fin (m+1)
    let coord : DecidableEq U :=
      @Fintype.decidablePiFintype (Fin r) (fun _ => Fin (m+1)) (fun _ => bSet.decidable_eq_𝔹) (Fin.fintype r)
    let I₀ := comparisonPatternFintype r coord
    let I₁ := comparisonPatternFintype r (bSet.decidable_eq_𝔹 : DecidableEq U)
    let vals (q : BayesPattern U) := L.joint.mass
      (namedBayesPattern W L.d.obsGraph L.d.labelGraph
        (fun u => atomicTupleName r (fun i => t (f (u i)))) q)
    exact hRaw.trans_eq (congrArg (fun I => @finiteWeightedCut B _ (BayesPattern U) I
      (bayesPatternWeight (π.iid r)) vals ⊆ᴮ checkedCut (c^r)) (Subsingleton.elim I₀ I₁))


  exact namedBayesRiskBridge_of_actualCaps K.d L.d r t K.joint.finite K.joint.one hObsAgree hLabAgree
    L.train L.test L.joint L.rect hTrainBorel L.train_completion L.train_ideal L.train_null_measured
    L.real_order hProb hProdObs hProdLab hProdT hBorel hUpper hCap

#print axioms namedBayesRiskBridge_of_iid_laws

end A4CH
