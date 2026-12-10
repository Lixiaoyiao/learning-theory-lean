import A4CHCountableTranscriptBayesRule
import A4CHNamedJointSuccessUpper
import A4CHNamedBorelNullIdeal

/-! The countable-transcript single-task bridge uses the raw joint
Borel law with its actual outer-null ideal and does not need an
injection into the label carrier. -/

open Lattice A4Borel A4CodedNull A4SectionRisk A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def NamedProbabilityCutReading.outerNull {Γ : B} {X σ graph N : bSet B}
    (L : NamedProbabilityCutReading Γ X σ graph N) :
    NamedProbabilityCutReading Γ X σ graph (namedBorelOuterNull X σ L.mass) := by
  refine ⟨L.mass,L.finite,L.countable,L.lookup,L.one,?_⟩
  intro U
  let D := Γ ⊓ (U ∈ᴮ σ)
  apply le_bihimp_iff.mpr
  constructor
  · exact (namedBorelOuterNull_borel_eq_zero_iff L (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right)).mp inf_le_right
  · exact (namedBorelOuterNull_borel_eq_zero_iff L (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right)).mpr inf_le_right

private theorem NamedProbabilityCutGraph.outerNull {Γ : B} {X σ graph N : bSet B}
    (g : NamedProbabilityCutGraph Γ X σ graph N)
    (L : NamedProbabilityCutReading Γ X σ graph N) :
    NamedProbabilityCutGraph Γ X σ graph (namedBorelOuterNull X σ L.mass) := by
  refine ⟨g.sigma,g.function,g.ambient,g.zero,g.one,g.bounds,g.disjointAdd,g.countableAdd,?_⟩
  intro U m
  let D := Γ ⊓ (bSet.pair U m ∈ᴮ graph)
  have hU : D ≤ U ∈ᴮ σ := bSet.mem_left_of_prod_mem
    (bSet.mem_of_mem_subset (inf_le_left.trans (g.function.trans inf_le_right)) inf_le_right)
  have he : D ≤ L.mass U =ᴮ m := bSet.eq_of_is_func_of_eq
    (inf_le_left.trans (g.function.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl
      ((le_inf inf_le_left hU).trans (L.lookup U)) inf_le_right
  apply le_bihimp_iff.mpr
  constructor
  · have h0 := (namedBorelOuterNull_borel_eq_zero_iff L (inf_le_left.trans inf_le_left) (inf_le_left.trans hU)).mp
      (show D ⊓ (U ∈ᴮ namedBorelOuterNull X σ L.mass) ≤ U ∈ᴮ namedBorelOuterNull X σ L.mass from inf_le_right)
    exact bSet.bv_trans (bSet.bv_symm (inf_le_left.trans he)) h0
  · exact (namedBorelOuterNull_borel_eq_zero_iff L (inf_le_left.trans inf_le_left)
      (inf_le_left.trans hU)).mpr (bSet.bv_trans (inf_le_left.trans he) inf_le_right)

private theorem probabilityCutGraph_at_condition {Γ Δ : B} {X σ graph N : bSet B}
    (g : NamedProbabilityCutGraph Γ X σ graph N) (h : Δ ≤ Γ) :
    NamedProbabilityCutGraph Δ X σ graph N :=
  ⟨h.trans g.sigma,h.trans g.function,h.trans g.ambient,h.trans g.zero,h.trans g.one,
    fun U m => (inf_le_inf_right _ h).trans (g.bounds U m),
    fun D U V p q r hD => g.disjointAdd D U V p q r (hD.trans h),
    fun D E r p hD => g.countableAdd D E r p (hD.trans h),
    fun U m => (inf_le_inf_right _ h).trans (g.null_iff U m)⟩

set_option maxHeartbeats 2600000 in
theorem namedBayes_single_of_countable_transcripts {Γ : B} [Nonempty (OmegaScoreIndex B)] (d : ModelRiskCutNames B)
    (t : OmegaScoreIndex B → bSet B)
    {testNull jointGraph jointNull : bSet B}
    (train : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (test : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (joint : NamedProbabilityCutReading Γ (transcriptJoint d)
      (namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) jointGraph jointNull)
    (jointLaw : NamedProbabilityCutGraph Γ (transcriptJoint d)
      (namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) jointGraph jointNull)
    (trainBorel default : bSet B)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete train.mass test.mass joint.mass)
    (hTrain : Γ ≤ bSet.is_func d.trainMeasure) (hTest : Γ ≤ bSet.is_func d.testMeasure)
    (hObs : Γ ≤ bSet.is_function (bSet.prod d.targets (transcriptJoint d)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_function (bSet.prod d.targets (transcriptJoint d)) d.labelCarrier d.labelGraph)
    (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hCover : ∀ u : bSet B, Γ ⊓ (u ∈ᴮ d.targets) ≤ ⨆ i, u =ᴮ t i)
    (hCount : Γ ≤ bSet.injects_into d.obsCarrier bSet.omega)
    (hd : Γ ≤ default ∈ᴮ d.labelCarrier)
    (hObsAgree : ∀ i j, Γ ≤ graphAgreementEvent (transcriptJoint d) d.obsGraph (t i) (t j) ∈ᴮ
      namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hLabAgree : ∀ i j, Γ ≤ graphAgreementEvent (transcriptJoint d) d.labelGraph (t i) (t j) ∈ᴮ
      namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hObsMeas : ∀ i a, Γ ⊓ (a ∈ᴮ d.obsCarrier) ≤ namedTranscriptObservedRow d (t i) a (transcriptJoint d) ∈ᴮ
      namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hLabelMeas : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedAtomicAgreement (transcriptJoint d) d.labelCarrier (namedTranscriptLabelGraph d t) i j ∈ᴮ
        namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete))
    (hDefaultMeas : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
      (namedAtomicDefaultAgreement (transcriptJoint d) (namedTranscriptLabelGraph d t) i default ∈ᴮ
        namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete))
    (arith : NamedUpperGridArithmetic Γ d) (hRat : d.rationals = modelRationalNameCarrier B)
    (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hRatOrder : ∀ q l : ℚ, q < l → Γ ≤ bSet.pair (rationalTag q) (rationalTag l) ∈ᴮ d.ratLess)
    (hTrainComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hTrainIdeal : Γ ≤ sigmaIdealClosureValue d.trainNull) :
    ∀ Δ : B, Δ ≤ Γ → ∀ a c l : ℚ, 0 ≤ a → a < c → c ≤ 1 → 2*(1-a) < l →
      (∀ (m : ℕ) (f : Fin (m+1) → OmegaScoreIndex B) (π : RationalPrior (Fin (m+1))),
        Δ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation
          (transcriptJoint d) d.obsGraph d.labelGraph (fun i => t (f i)) joint.mass π) →
      Δ ≤ riskUpperValue d (rationalTag l) := by
  intro Δ hD a c l ha hac hc hl hPrior
  let M := train.on hD
  let V := test.on hD
  let R₀ := joint.on hD
  let R := R₀.outerNull
  let g := (probabilityCutGraph_at_condition jointLaw hD).outerNull R₀
  have hRect' := hRect.restrict hD
  have hJoint : Δ ≤ transcriptJoint d ∈ᴮ namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete :=
    hD.trans jointLaw.ambient
  have hO := hD.trans hObs
  have hL := hD.trans hLab
  have hT (i : OmegaScoreIndex B) := hD.trans (hTarget i)
  obtain ⟨P⟩ := exists_namedBayesScorePackage R t hJoint
    (hO.trans (inf_le_left.trans inf_le_left)) (hL.trans (inf_le_left.trans inf_le_left))
    (namedLookupsOn_of_function t hT hO) (namedLookupsOn_of_function t hT hL)
    (fun i j => hD.trans (hObsAgree i j)) (fun i j => hD.trans (hLabAgree i j))
    ⟨ha,hac.le.trans hc⟩ hac hPrior
  obtain ⟨rule,hRule,hGood⟩ := exists_namedCountableTranscriptBayesRule d g R P default (hD.trans hd)
    (hO.trans inf_le_left) (hL.trans inf_le_left) (namedBorelOuterNull_sigmaIdeal R₀)
    (hD.trans hCount) hT (fun i a => (inf_le_inf_right _ hD).trans (hObsMeas i a))
    (hD.trans hLabelMeas) (hD.trans hDefaultMeas)
  obtain ⟨q,hq,hql⟩ := exists_between hl
  have hCompare : Δ ≤ checkedCut (1-q) ⊆ᴮ checkedCut (1-2*(1-a)) := by
    rw [checkedCut_subset_checked,if_pos (by linarith)]
    exact le_top
  have A : NamedUpperGridArithmetic Δ d :=
    ⟨arith.reals,arith.floor,arith.weightedAdd,hD.trans arith.weightedAddFunction,arith.less,
      arith.natZero,hD.trans arith.realZero,hD.trans arith.succFunction,
      fun m j h => hD.trans (arith.order m j h),fun j => hD.trans (arith.succ j)⟩
  exact modelRiskUpper_of_namedJointSuccess_cut d t M V R hRect' (hD.trans hTrain) (hD.trans hTest)
    A hRat hLess rule trainBorel (rationalTag l) q hTrainComplete (hD.trans hTrainIdeal) hRule
    (hD.trans (hRatOrder q l hql)) (fun u => (inf_le_inf_right _ hD).trans (hCover u))
    (fun i => (hGood i).1) (fun i => bSet.subset_trans' hCompare (hGood i).2)

#print axioms namedBayes_single_of_countable_transcripts
end A4CH
