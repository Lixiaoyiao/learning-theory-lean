import A4CHNamedIidTrainingSingleCut
import A4CHNamedIidTrainingCountableCut
import A4CHCollapseFallbackInjection
import A4CHNamedJointLabelFibres

/-! Both label-cardinality cases of the actual single-stage learner in
the CH collapse, on the same probability names and the same risk cut. -/

open A4BooleanReal A4Borel A4SectionRisk Lattice collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem readProbabilityGraphAt {G Δ : B} {X σ graph nulls : bSet B}
    (law : NamedProbabilityCutGraph G X σ graph nulls) (h : Δ ≤ G) :
    NamedProbabilityCutGraph Δ X σ graph nulls :=
  ⟨h.trans law.sigma,h.trans law.function,h.trans law.ambient,h.trans law.zero,h.trans law.one,
    fun U m => (inf_le_inf_right _ h).trans (law.bounds U m),
    fun D U V p q r hD => law.disjointAdd D U V p q r (hD.trans h),
    fun D E r p hD => law.countableAdd D E r p (hD.trans h),
    fun U m => (inf_le_inf_right _ h).trans (law.null_iff U m)⟩

/-- Restriction changes the Boolean condition and preserves all actual
experiment names. -/
def NamedIidTrainingRiskLaws.on {G Δ : B} {X σ graph nulls : bSet B} {n : ℕ}
    {μ : NamedProbabilityCutReading G X σ graph nulls} {names : ModelRiskCutNames B}
    (K : NamedIidTrainingRiskLaws μ n names) (h : Δ ≤ G) :
    NamedIidTrainingRiskLaws (μ.on h) n names where
  d := K.d
  layout := K.layout
  readouts := K.readouts
  trainBorel := K.trainBorel
  trainBorel_name := K.trainBorel_name
  testNull := K.testNull
  train := K.train.on h
  test := K.test.on h
  trainGraph := readProbabilityGraphAt K.trainGraph h
  testGraph := readProbabilityGraphAt K.testGraph h
  jointGraph := K.jointGraph
  jointNull := K.jointNull
  joint := K.joint.on h
  joint_probability := readProbabilityGraphAt K.joint_probability h
  rect := K.rect.restrict h
  train_completion := K.train_completion
  test_completion := K.test_completion
  train_borel := h.trans K.train_borel
  train_ideal := h.trans K.train_ideal
  test_ideal := h.trans K.test_ideal
  train_null_measured := h.trans K.train_null_measured
  test_null_measured := h.trans K.test_null_measured
  train_singleton := h.trans K.train_singleton
  test_null_empty := h.trans K.test_null_empty
  test_singleton_null := h.trans K.test_singleton_null
  diffuse_live s := (inf_le_inf_right _ (inf_le_inf_right _ h)).trans (K.diffuse_live s)
  training_functional := h.trans K.training_functional
  null_marginal j := h.trans (K.null_marginal j)
  checked_names := K.checked_names
  arithmetic := ⟨K.arithmetic.reals,K.arithmetic.floor,K.arithmetic.weightedAdd,h.trans K.arithmetic.weightedAddFunction,
    K.arithmetic.less,K.arithmetic.natZero,h.trans K.arithmetic.realZero,h.trans K.arithmetic.succFunction,
    fun m j h' => h.trans (K.arithmetic.order m j h'),fun j => h.trans (K.arithmetic.succ j)⟩
  rationals := K.rationals
  real_order := K.real_order
  rational_order a b hab := h.trans (K.rational_order a b hab)

set_option maxHeartbeats 2500000 in
/-- The countable and uncountable label conditions exhaust the actual
CH single-stage risk proof. The diffuse injection is constructed from
the real coding of the input and the uncountability condition. -/
theorem NamedIidTrainingRiskLaws.single_cut_collapse
    {G : 𝔹_collapse} [Nonempty (OmegaScoreIndex 𝔹_collapse)]
    {X σ graph nulls : bSet 𝔹_collapse} {μ : NamedProbabilityCutReading G X σ graph nulls} {n : ℕ}
    {names : ModelRiskCutNames 𝔹_collapse} (K : NamedIidTrainingRiskLaws μ n names)
    (t label : OmegaScoreIndex 𝔹_collapse → bSet 𝔹_collapse) (default : bSet 𝔹_collapse)
    (hInputCode : G ≤ bSet.injects_into K.d.testing binaryReals)
    (hObsCarrier : K.d.obsCarrier = namedIidTrainingTuple K.d.labelCarrier n)
    (hObs : G ≤ bSet.is_function (bSet.prod K.d.targets (transcriptJoint K.d)) K.d.obsCarrier K.d.obsGraph)
    (hLab : G ≤ bSet.is_function (bSet.prod K.d.targets (transcriptJoint K.d)) K.d.labelCarrier K.d.labelGraph)
    (hTarget : ∀ i, G ≤ t i ∈ᴮ K.d.targets)
    (hCover : ∀ u : bSet 𝔹_collapse, G ⊓ (u ∈ᴮ K.d.targets) ≤ ⨆ i, u =ᴮ t i)
    (hd : G ≤ default ∈ᴮ K.d.labelCarrier)
    (hObsAgree : ∀ i j, G ≤ graphAgreementEvent (transcriptJoint K.d) K.d.obsGraph (t i) (t j) ∈ᴮ
      namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete)
    (hLabAgree : ∀ i j, G ≤ graphAgreementEvent (transcriptJoint K.d) K.d.labelGraph (t i) (t j) ∈ᴮ
      namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete)
    (hObsMeas : ∀ i a, G ⊓ (a ∈ᴮ K.d.obsCarrier) ≤
      namedTranscriptObservedRow K.d (t i) a (transcriptJoint K.d) ∈ᴮ
        namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete)
    (hConst : ∀ i s, G ⊓ (s ∈ᴮ K.d.training) ≤
      ⨆ a : bSet 𝔹_collapse, (a ∈ᴮ K.d.obsCarrier) ⊓ atomicFibreObservation K.d (t i) s a)
    (hLabelFunction : ∀ i, G ≤ bSet.is_func (label i))
    (hLabelBorel : ∀ i y, G ⊓ (y ∈ᴮ K.d.labelCarrier) ≤ namedLabelFiber K.d.testing (label i) y ∈ᴮ K.d.testComplete)
    (hLabelEq : ∀ i s, G ⊓ (s ∈ᴮ K.d.training) ≤ ⨅ (x : bSet 𝔹_collapse) (y : bSet 𝔹_collapse),
      atomicFibreLabel K.d (t i) s x y ⟹ (bSet.pair x y ∈ᴮ label i)) :
    ∀ Δ : 𝔹_collapse, Δ ≤ G → ∀ a c l : ℚ, 0 ≤ a → a < c → c ≤ 1 → 2*(1-a) < l →
      (∀ (m : ℕ) (f : Fin (m+1) → OmegaScoreIndex 𝔹_collapse) (π : RationalPrior (Fin (m+1))),
        Δ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation
          (transcriptJoint K.d) K.d.obsGraph K.d.labelGraph (fun i => t (f i)) K.joint.mass π) →
      Δ ≤ riskUpperValue K.d (rationalTag l) := by
  intro Δ hDG a c l ha hac hc hl hPrior
  let Z := namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete
  have hLabelMeas := namedTranscriptLabelAgreement_measurable K.d t Z
    hLab hLabAgree
  have hDefault (i : OmegaScoreIndex 𝔹_collapse) :
      G ≤ namedGraphPreimage (transcriptJoint K.d) K.d.labelGraph (t i) ({default} : bSet 𝔹_collapse) ∈ᴮ Z := by
    have he := namedGraphSingletonPreimage_of_test_fibre K.d (t i) (label i) default
      (hTarget i) hLab (hLabelFunction i) (hLabelEq i)
    have hX := sigmaFamilyValue_ambient K.train.finite.sigma
    have hY := (le_inf le_rfl hd).trans (hLabelBorel i default)
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
      (namedProductBorel_rectangle_measurable K.train.finite.sigma K.test.finite.sigma hX hY)
  have hDefaultMeas := namedTranscriptDefaultAgreement_measurable K.d t Z default hd hDefault
  let count := bSet.injects_into K.d.labelCarrier bSet.omega
  have hEq : Δ = (Δ ⊓ count) ⊔ (Δ ⊓ countᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [hEq]
  apply sup_le
  · let D := Δ ⊓ count
    have hDΔ : D ≤ Δ := inf_le_left
    have hD : D ≤ G := hDΔ.trans hDG
    exact (K.on hD).single_cut_countable t default hObsCarrier
      (show D ≤ count from inf_le_right) (hD.trans hObs) (hD.trans hLab)
      (fun i => hD.trans (hTarget i)) (fun u => (inf_le_inf_right _ hD).trans (hCover u)) (hD.trans hd)
      (fun i j => hD.trans (hObsAgree i j)) (fun i j => hD.trans (hLabAgree i j))
      (fun i z => (inf_le_inf_right _ hD).trans (hObsMeas i z)) (hD.trans hLabelMeas) (hD.trans hDefaultMeas)
      D le_rfl a c l ha hac hc hl (fun m f π => hDΔ.trans (hPrior m f π))
  · let D := Δ ⊓ countᶜ
    have hDΔ : D ≤ Δ := inf_le_left
    have hD : D ≤ G := hDΔ.trans hDG
    obtain ⟨embed,hEmbed⟩ := exists_collapse_fallback_injection_of_real_code (hD.trans hInputCode)
      (show D ≤ countᶜ from inf_le_right)
    exact (K.on hD).single_cut t label embed default (hD.trans hObs) (hD.trans hLab)
      (fun i => hD.trans (hTarget i)) (fun u => (inf_le_inf_right _ hD).trans (hCover u))
      (fun i j => hD.trans (hObsAgree i j)) (fun i j => hD.trans (hLabAgree i j))
      (fun i s => (inf_le_inf_right _ hD).trans (hConst i s))
      (bSet.is_func'_of_is_function (hEmbed.trans inf_le_left)) (hEmbed.trans inf_le_right) (hD.trans hd)
      (fun i => hD.trans (hLabelFunction i)) (fun i y => (inf_le_inf_right _ hD).trans (hLabelBorel i y))
      (fun i s => (inf_le_inf_right _ hD).trans (hLabelEq i s))
      D le_rfl a c l ha hac hc hl (fun m f π => hDΔ.trans (hPrior m f π))

#print axioms NamedIidTrainingRiskLaws.single_cut_collapse

end A4CH
