import A4CHCollapseIidSingleCut
import A4CHCollapseBinarySubspaceTargets
import A4CHNamedBinarySubspaceSingletons
import A4CHNamedDefaultLabel
import A4CHNamedObservedSingletonRow
import A4CHNamedTrainingObservationAgreement
import A4CHNamedReadoutAgreementLift
import A4CHNamedSplitProductReadout
import A4CHNamedIidBayesComparison

/-! Instantiate the named CH direct-sum comparison on the canonical
countably generated and separated Borel presentation with literal finite training records. -/

open A4BooleanReal A4Borel A4SectionRisk Lattice collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

abbrev CollapseBorelName := bSet 𝔹_collapse

def collapseSingleReadouts (n : ℕ) (X Y H : CollapseBorelName)
    (template : ModelRiskCutNames 𝔹_collapse) : ModelRiskCutNames 𝔹_collapse :=
  { template with
    targets := H
    obsCarrier := namedIidTrainingTuple Y n
    labelCarrier := Y
    obsGraph := namedJointObservationGraph n H X Y
    labelGraph := namedJointLabelGraph H (namedIidTrainingTuple X n) X Y }

def collapseProductReadouts (r : ℕ) (d template : ModelRiskCutNames 𝔹_collapse) :
    ModelRiskCutNames 𝔹_collapse :=
  { template with
    targets := namedIidCarrier r d.targets
    obsCarrier := namedIidCarrier r d.obsCarrier
    labelCarrier := namedIidCarrier r d.labelCarrier
    obsGraph := namedSplitProductReadoutGraph r d.targets d.training d.testing d.obsCarrier d.obsGraph
    labelGraph := namedSplitProductReadoutGraph r d.targets d.training d.testing d.labelCarrier d.labelGraph }

set_option maxHeartbeats 4800000 in
/-- The verified single and iid-product comparison on countably presented Borel
spaces, starting with a named marginal probability and a nonempty named
family of Borel target functions. -/
theorem collapse_countably_presented_iid_no_gap {G : 𝔹_collapse} [Nonempty (OmegaScoreIndex 𝔹_collapse)]
    {X Y H graph nulls GX GY gX gY : CollapseBorelName}
    {μ : NamedProbabilityCutReading G X (generatedBorelName X GX) graph nulls}
    (hCode : G ≤ bSet.injects_into X binaryReals)
    (hx : G ≤ bSet.is_func' bSet.omega (bSet.bv_powerset X) gX)
    (hy : G ≤ bSet.is_func' bSet.omega (bSet.bv_powerset Y) gY)
    (hGX : G ≤ GX ⊆ᴮ bSet.image bSet.omega (bSet.bv_powerset X) gX)
    (hGY : G ≤ GY ⊆ᴮ bSet.image bSet.omega (bSet.bv_powerset Y) gY)
    (E : ℕ → CollapseBorelName) (hE : ∀ n, G ≤ E n ∈ᴮ generatedBorelName Y GY)
    (hSep : ∀ y z : CollapseBorelName, ((G ⊓ (y ∈ᴮ Y)) ⊓ (z ∈ᴮ Y)) ⊓
      (⨅ n : ℕ, biimp (y ∈ᴮ E n) (z ∈ᴮ E n)) ≤ y =ᴮ z)
    (hH : G ≤ H ⊆ᴮ namedBorelConcepts X Y GX GY)
    (hne : G ≤ bSet.exists_mem H) (n r : ℕ) (hr : 0 < r) (template : ModelRiskCutNames 𝔹_collapse)
    (K : NamedIidTrainingRiskLaws μ n (collapseSingleReadouts n X Y H template))
    (L : NamedSplitIidRiskLaws K.train K.test r (collapseProductReadouts r K.d template)) :
    ∀ u l : ℚ, u < (1/8 : ℚ) * min 1 ((r : ℚ)*l) →
      G ⊓ riskUpperValue (atomicGridNames L.d) (rationalTag u) ⊓
        riskLowerValue (atomicGridNames K.d) (rationalTag l) ≤ ⊥ := by
  have hg := K.layout
  have hK := K.readouts
  have hKt : K.d.targets = H := hK.2.2.2.2
  have hKo : K.d.obsCarrier = namedIidTrainingTuple Y n := hK.2.2.1
  have hKy : K.d.labelCarrier = Y := hK.2.2.2.1
  have hKobs : K.d.obsGraph = namedJointObservationGraph n H X Y := hK.1
  have hKlab : K.d.labelGraph = namedJointLabelGraph H (namedIidTrainingTuple X n) X Y := hK.2.1
  have hFuncs : G ≤ H ⊆ᴮ bSet.functions X Y := by
    apply namedEvent_subset_of_mem
    intro f
    have hm := bSet.mem_of_mem_subset (inf_le_left.trans hH) (show G ⊓ (f ∈ᴮ H) ≤ f ∈ᴮ H from inf_le_right)
    exact (hm.trans_eq (namedBorelConcepts_mem X Y GX GY f)).trans inf_le_left
  obtain ⟨t,ht,hCover⟩ := collapse_checked_targets_of_countably_generated_concepts hH hne hx hy hGX hGY E hE hSep
  have hT (i : OmegaScoreIndex 𝔹_collapse) : G ≤ t i ∈ᴮ K.d.targets := by rw [hKt]; exact ht i
  have hAll (u : CollapseBorelName) : G ⊓ (u ∈ᴮ K.d.targets) ≤ ⨆ i, u =ᴮ t i := by rw [hKt]; exact hCover u
  have hFun (i : OmegaScoreIndex 𝔹_collapse) : G ≤ bSet.is_function X Y (t i) :=
    bSet.mem_functions_iff.mp (bSet.mem_of_mem_subset hFuncs (ht i))
  have hMeas (i : OmegaScoreIndex 𝔹_collapse) :
      G ≤ conceptMeasurableValue (t i) X (generatedBorelName X GX) (generatedBorelName Y GY) :=
    ((bSet.mem_of_mem_subset hH (ht i)).trans_eq (namedBorelConcepts_mem X Y _ _ (t i))).trans inf_le_right
  obtain ⟨default,hDefault⟩ := exists_namedDefaultLabel_of_typed_concept μ (hFun (Classical.choice inferInstance))
  have hDef : G ≤ default ∈ᴮ K.d.labelCarrier := by rw [hKy]; exact hDefault
  let A := namedTrainingObservationGraph n H X Y
  let C := namedTargetApplicationGraph H X Y
  have hA : G ≤ bSet.is_function (bSet.prod H (namedIidTrainingTuple X n)) (namedIidTrainingTuple Y n) A :=
    namedTrainingObservationGraph_is_function n H X Y hFuncs
  have hC : G ≤ bSet.is_function (bSet.prod H X) Y C := namedTargetApplicationGraph_is_function H X Y hFuncs
  have hObs : G ≤ bSet.is_function (bSet.prod K.d.targets (bSet.prod K.d.training K.d.testing)) K.d.obsCarrier K.d.obsGraph := by
    rw [hKt,hg.1,hg.2,hKo,hKobs]
    exact namedJointObservationGraph_is_function n H X Y hFuncs
  have hLab : G ≤ bSet.is_function (bSet.prod K.d.targets (bSet.prod K.d.training K.d.testing)) K.d.labelCarrier K.d.labelGraph := by
    rw [hKt,hg.1,hg.2,hKy,hKlab]
    exact namedJointLabelGraph_is_function H (namedIidTrainingTuple X n) X Y hFuncs
  have hnTrain : G ≤ (∅ : CollapseBorelName) ∈ᴮ K.d.trainNull :=
    (le_inf (le_inf le_rfl K.train.finite.empty_mem) K.train.finite.empty).trans
      (le_bihimp_iff.mp (K.train.null_iff _)).2
  have hTestBorel {U : CollapseBorelName} (hU : G ≤ U ∈ᴮ generatedBorelName X GX) :
      G ≤ U ∈ᴮ K.d.testComplete := by
    rw [K.test_completion,hg.2]
    exact namedCompletedFamily_contains (le_top.trans (generatedBorelName_sigmaFamily X _)) hU K.test_null_empty
  have hTrainBorel {U : CollapseBorelName} (hU : G ≤ U ∈ᴮ K.trainBorel) :
      G ≤ U ∈ᴮ K.d.trainComplete := by
    rw [K.train_completion]
    exact namedCompletedFamily_contains K.train_borel hU hnTrain
  have hTestEq (i j : OmegaScoreIndex 𝔹_collapse) :
      G ≤ graphAgreementEvent X C (t i) (t j) ∈ᴮ generatedBorelName X GX :=
    namedTargetApplication_agreement_measurable (ht i) (ht j) hFuncs μ.finite.sigma
      (hMeas i) (hMeas j) E hE hSep
  have hTrainEq (i j : OmegaScoreIndex 𝔹_collapse) :
      G ≤ graphAgreementEvent K.d.training A (t i) (t j) ∈ᴮ K.d.trainComplete := by
    apply hTrainBorel
    rw [hg.1,K.trainBorel_name]
    exact namedTrainingObservationAgreement_measurable n hFuncs (ht i) (ht j) μ.finite.sigma (hTestEq i j)
  have hTestEq' (i j : OmegaScoreIndex 𝔹_collapse) :
      G ≤ graphAgreementEvent K.d.testing C (t i) (t j) ∈ᴮ K.d.testComplete := by
    rw [hg.2]
    exact hTestBorel (hTestEq i j)
  let J := namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete
  have hObsEq (i j : OmegaScoreIndex 𝔹_collapse) :
      G ≤ graphAgreementEvent (bSet.prod K.d.training K.d.testing) K.d.obsGraph (t i) (t j) ∈ᴮ J := by
    have hRect := namedProductBorel_rectangle_measurable K.train.finite.sigma K.test.finite.sigma
      (hTrainEq i j) K.testGraph.ambient
    have hA' : G ≤ bSet.is_function (bSet.prod H K.d.training) (namedIidTrainingTuple Y n) A := by
      rw [hg.1]
      exact hA
    have hE : K.d.obsGraph = namedJointReadoutGraph true H K.d.training K.d.testing (namedIidTrainingTuple Y n) A := by
      rw [hg.1,hg.2,hKobs]
      rfl
    rw [hE]
    have he := namedJointReadoutAgreement_eq_rectangle true (ht i) (ht j) hA'
      (S := K.d.training) (X := K.d.testing)
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hRect
  have hLabEq (i j : OmegaScoreIndex 𝔹_collapse) :
      G ≤ graphAgreementEvent (bSet.prod K.d.training K.d.testing) K.d.labelGraph (t i) (t j) ∈ᴮ J := by
    have hRect := namedProductBorel_rectangle_measurable K.train.finite.sigma K.test.finite.sigma
      K.trainGraph.ambient (hTestEq' i j)
    have hC' : G ≤ bSet.is_function (bSet.prod H K.d.testing) Y C := by
      rw [hg.2]
      exact hC
    have hE : K.d.labelGraph = namedJointReadoutGraph false H K.d.training K.d.testing Y C := by
      rw [hg.1,hg.2,hKlab]
      rfl
    rw [hE]
    have he := namedJointReadoutAgreement_eq_rectangle false (ht i) (ht j) hC'
      (S := K.d.training) (X := K.d.testing)
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hRect
  have hFibre (i : OmegaScoreIndex 𝔹_collapse) (y : CollapseBorelName) :
      G ⊓ (y ∈ᴮ Y) ≤ namedLabelFiber X (t i) y ∈ᴮ generatedBorelName X GX :=
    namedLabelFiber_measurable_of_concept (inf_le_left.trans (hMeas i))
      (namedSingleton_measurable_of_countable_separation E
        (inf_le_left.trans (le_top.trans (generatedBorelName_sigmaFamily Y GY)))
        (fun j => inf_le_left.trans (hE j))
        (fun x z => (inf_le_inf_right _ (inf_le_inf_right _ (inf_le_inf_right _ inf_le_left))).trans (hSep x z))
        inf_le_right)
  have hCoord (j : Fin n) : G ≤ ⨅ U : CollapseBorelName, (U ∈ᴮ generatedBorelName X GX) ⟹
      (namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) U j.val ∈ᴮ K.d.trainComplete) := by
    apply le_iInf
    intro U
    rw [← deduction]
    have hU := namedTrainingGraphCoordinate_measurable (inf_le_left.trans μ.finite.sigma) (show G ⊓ (U ∈ᴮ generatedBorelName X GX) ≤
      U ∈ᴮ generatedBorelName X GX from inf_le_right) j
    rw [K.train_completion,hg.1,K.trainBorel_name]
    exact namedCompletedFamily_contains (le_top.trans (namedTrainingGraphBorel_sigma n X (generatedBorelName X GX)))
      hU (inf_le_left.trans hnTrain)
  have hObsMeas (i : OmegaScoreIndex 𝔹_collapse) (a : CollapseBorelName) :
      G ⊓ (a ∈ᴮ K.d.obsCarrier) ≤ namedTranscriptObservedRow K.d (t i) a (transcriptJoint K.d) ∈ᴮ J := by
    have hF : G ≤ K.d.targets ⊆ᴮ bSet.functions X Y := by rw [hKt]; exact hFuncs
    have hEq : K.d.obsGraph = namedJointObservationGraph n K.d.targets X Y := by rw [hKt,hKobs]
    exact namedTranscriptObservedRow_measurable_of_trainingObservation n K.d X Y (t i) a (generatedBorelName X GX)
      hg.1 hg.2 hKo hEq hF (hT i) K.train.finite.sigma K.test.finite.sigma hCoord (hFibre i)
  have hSingle := K.single_cut_collapse t t default (by rw [hg.2]; exact hCode) (by rw [hKy]; exact hKo)
    hObs hLab hT hAll hDef hObsEq hLabEq hObsMeas
    (by
      intro i s
      unfold atomicFibreObservation atomicFibreObs
      rw [hg.1,hg.2,hKo,hKobs]
      exact namedJointObservationGraph_hConst n H X Y (t i) s hFuncs (ht i))
    (fun i => (hFun i).trans (inf_le_left.trans inf_le_left))
    (by
      intro i y
      rw [K.test_completion,hg.2,hKy]
      exact namedCompletedFamily_contains (inf_le_left.trans μ.finite.sigma) (hFibre i y) (inf_le_left.trans K.test_null_empty))
    (by
      intro i s
      unfold atomicFibreLabel
      rw [hg.1,hKlab]
      exact namedJointLabelGraph_hLabelEq H _ X Y (t i) s)
  have hLo : L.d.obsGraph = namedSplitProductReadoutGraph r K.d.targets K.d.training K.d.testing K.d.obsCarrier K.d.obsGraph :=
    L.readouts.1
  have hLl : L.d.labelGraph = namedSplitProductReadoutGraph r K.d.targets K.d.training K.d.testing K.d.labelCarrier K.d.labelGraph :=
    L.readouts.2.1
  have hLt : L.d.targets = namedIidCarrier r K.d.targets := L.readouts.2.2.2.2
  have hPO : G ≤ bSet.is_function (bSet.prod L.d.targets (bSet.prod L.d.training L.d.testing)) L.d.obsCarrier L.d.obsGraph := by
    rw [hLt,L.layout.1,L.layout.2,L.readouts.2.2.1,hLo]
    exact namedSplitProductReadoutGraph_is_function r _ _ _ _ _ hObs
  have hPL : G ≤ bSet.is_function (bSet.prod L.d.targets (bSet.prod L.d.training L.d.testing)) L.d.labelCarrier L.d.labelGraph := by
    rw [hLt,L.layout.1,L.layout.2,L.readouts.2.2.2.1,hLl]
    exact namedSplitProductReadoutGraph_is_function r _ _ _ _ _ hLab
  have hRead (s x : CollapseBorelName) : ∃ u v : OmegaScoreIndex 𝔹_collapse → CollapseBorelName, ∀ i,
      let D := (G ⊓ (s ∈ᴮ K.d.training)) ⊓ (x ∈ᴮ K.d.testing)
      D ≤ (bSet.pair (bSet.pair (t i) (bSet.pair s x)) (u i) ∈ᴮ K.d.obsGraph) ⊓
        (bSet.pair (bSet.pair (t i) s) (u i) ∈ᴮ A) ⊓
        (bSet.pair (bSet.pair (t i) (bSet.pair s x)) (v i) ∈ᴮ K.d.labelGraph) ⊓
        (bSet.pair (bSet.pair (t i) x) (v i) ∈ᴮ C) := by
    let D := (G ⊓ (s ∈ᴮ K.d.training)) ⊓ (x ∈ᴮ K.d.testing)
    have hD : D ≤ G := inf_le_left.trans inf_le_left
    have hs : D ≤ s ∈ᴮ namedIidTrainingTuple X n := (inf_le_left.trans inf_le_right).trans_eq (congrArg (fun S => s ∈ᴮ S) hg.1)
    have hx : D ≤ x ∈ᴮ X := (inf_le_right : D ≤ x ∈ᴮ K.d.testing).trans_eq (congrArg (fun S => x ∈ᴮ S) hg.2)
    have hAtO (i : OmegaScoreIndex 𝔹_collapse) := namedFunction_value_exists (hD.trans hA)
      (bSet.prod_mem (hD.trans (ht i)) hs)
    have hAtL (i : OmegaScoreIndex 𝔹_collapse) := namedFunction_value_exists (hD.trans hC)
      (bSet.prod_mem (hD.trans (ht i)) hx)
    choose u hu hU using hAtO
    choose v hv hV using hAtL
    refine ⟨u,v,fun i => ?_⟩
    rw [hKobs,hKlab,namedJointObservationGraph,namedJointLabelGraph,namedJointReadoutGraph_lookup,namedJointReadoutGraph_lookup]
    exact le_inf (le_inf (le_inf
      (le_inf (le_inf (bSet.prod_mem (hD.trans (ht i)) (bSet.prod_mem hs hx)) (hu i)) (hU i)) (hU i))
      (le_inf (le_inf (bSet.prod_mem (hD.trans (ht i)) (bSet.prod_mem hs hx)) (hv i)) (hV i))) (hV i)
  have hSplit (Δ : 𝔹_collapse) (hΔ : Δ ≤ G) (m : ℕ) (f : Fin (m+1) → OmegaScoreIndex 𝔹_collapse) :
      HasNamedIidSplitPatternReadings Δ r (namedSplitCarrier r K.d.training K.d.testing) L.d.obsGraph L.d.labelGraph
        (fun _ => bSet.prod K.d.training K.d.testing) (fun _ => K.d.obsGraph) (fun _ => K.d.labelGraph)
        (fun _ i => t (f i)) := by
    apply HasNamedIidSplitPatternReadings.of_graphLookups r K.d.training K.d.testing K.d.targets
      K.d.obsGraph K.d.labelGraph L.d.obsGraph L.d.labelGraph K.d.obsCarrier K.d.labelCarrier (t ∘ f)
      (fun i => hΔ.trans (hT (f i))) (hΔ.trans hObs) (hΔ.trans hLab)
      (hΔ.trans (hPO.trans (inf_le_left.trans inf_le_left))) (hΔ.trans (hPL.trans (inf_le_left.trans inf_le_left)))
    · rw [hLo]
      exact namedSplitProductReadoutGraph_compatibility r _ _ _ _ _ (t ∘ f) (hΔ.trans hObs)
    · rw [hLl]
      exact namedSplitProductReadoutGraph_compatibility r _ _ _ _ _ (t ∘ f) (hΔ.trans hLab)
  have hPT (v : Fin r → OmegaScoreIndex 𝔹_collapse) : G ≤ atomicTupleName r (fun i => t (v i)) ∈ᴮ L.d.targets := by
    rw [hLt,namedIidCarrier,namedIidCylinder_mem_tuple]
    exact le_iInf (fun i => hT (v i))
  have hBridge := namedBayesRiskBridge_of_iid_laws K L t A C
    (hObs.trans (inf_le_left.trans inf_le_left)) (hLab.trans (inf_le_left.trans inf_le_left))
    (hA.trans (inf_le_left.trans inf_le_left)) (hC.trans (inf_le_left.trans inf_le_left))
    hRead hTrainEq hTestEq' hObsEq hLabEq hSplit hPO hPL hPT hSingle
  intro u l hu
  exact modelRiskCuts_no_gap_from_Bayes _ _ r hr _ hBridge.unit rfl rfl
    (atomicGridNames_rat_lt _) (atomicGridNames_rat_lt _) rfl rfl hBridge.single hBridge.product hu

/-- The binary-real presentation is the coordinate-test instance. -/
theorem collapse_binary_iid_no_gap {G : 𝔹_collapse} [Nonempty (OmegaScoreIndex 𝔹_collapse)]
    {X Y H graph nulls : CollapseBorelName}
    {μ : NamedProbabilityCutReading G X (namedBinarySubspaceBorel X) graph nulls}
    (hX : G ≤ X ⊆ᴮ binaryReals) (hY : G ≤ Y ⊆ᴮ binaryReals)
    (hH : G ≤ H ⊆ᴮ namedBorelConcepts X Y (namedBinarySubspaceGenerators X) (namedBinarySubspaceGenerators Y))
    (hne : G ≤ bSet.exists_mem H) (n r : ℕ) (hr : 0 < r) (template : ModelRiskCutNames 𝔹_collapse)
    (K : NamedIidTrainingRiskLaws μ n (collapseSingleReadouts n X Y H template))
    (L : NamedSplitIidRiskLaws K.train K.test r (collapseProductReadouts r K.d template)) :
    ∀ u l : ℚ, u < (1/8 : ℚ) * min 1 ((r : ℚ)*l) →
      G ⊓ riskUpperValue (atomicGridNames L.d) (rationalTag u) ⊓
        riskLowerValue (atomicGridNames K.d) (rationalTag l) ≤ ⊥ :=
  collapse_countably_presented_iid_no_gap (bSet.injects_into_of_subset hX)
    (le_top.trans (namedBinarySubspaceGeneratorGraph_typed X))
    (le_top.trans (namedBinarySubspaceGeneratorGraph_typed Y))
    bSet.subset_self bSet.subset_self (namedBinarySubspaceCoordinate Y)
    (fun n => le_top.trans (namedBinarySubspaceCoordinate_measurable Y n))
    (namedBinarySubspaceCoordinates_separate hY) hH hne n r hr template K L

theorem exists_collapse_binary_iid_no_gap {G : 𝔹_collapse} [Nonempty (OmegaScoreIndex 𝔹_collapse)]
    {X Y H graph nulls : CollapseBorelName}
    (μ : NamedProbabilityCutReading G X (namedBinarySubspaceBorel X) graph nulls)
    (hμ : G ≤ bSet.is_func graph) (hX : G ≤ X ⊆ᴮ binaryReals) (hY : G ≤ Y ⊆ᴮ binaryReals)
    (hH : G ≤ H ⊆ᴮ namedBorelConcepts X Y (namedBinarySubspaceGenerators X) (namedBinarySubspaceGenerators Y))
    (hne : G ≤ bSet.exists_mem H) (n r : ℕ) (hr : 0 < r) (template : ModelRiskCutNames 𝔹_collapse) :
    ∃ K : NamedIidTrainingRiskLaws μ n (collapseSingleReadouts n X Y H template),
      ∃ L : NamedSplitIidRiskLaws K.train K.test r (collapseProductReadouts r K.d template),
        ∀ u l : ℚ, u < (1/8 : ℚ) * min 1 ((r : ℚ)*l) →
          G ⊓ riskUpperValue (atomicGridNames L.d) (rationalTag u) ⊓
            riskLowerValue (atomicGridNames K.d) (rationalTag l) ≤ ⊥ := by
  obtain ⟨K⟩ := exists_namedIidTrainingRiskLaws μ hμ (namedBinarySubspaceSingletons_measurable hX)
    n (collapseSingleReadouts n X Y H template)
  obtain ⟨L⟩ := exists_namedSplitIidRiskLaws K.train K.test
    (K.trainGraph.function.trans (inf_le_left.trans inf_le_left))
    (K.testGraph.function.trans (inf_le_left.trans inf_le_left)) r (collapseProductReadouts r K.d template)
  exact ⟨K,L,collapse_binary_iid_no_gap hX hY hH hne n r hr template K L⟩

#print axioms collapse_countably_presented_iid_no_gap
#print axioms exists_collapse_binary_iid_no_gap

end A4CH
