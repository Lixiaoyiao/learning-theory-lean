import A4CHBayesMixedUpperFromPatches
import A4CHBayesPrefixBorelZero
import A4CHBayesDiffuseTrainPatch
import A4CHAtomicBayesHighMeasurable
import A4CHNamedDiffuseBorelFibres

/-! The single-task side of the named direct-sum bridge. Finite-prior
Bayes lower bounds construct the coherent scores, both branches of the
learner, and its literal uniform upper risk cut. -/

open Lattice A4Borel A4CodedNull A4SectionRisk A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedProbabilityCutGraph_on {Γ Δ : B} {X σ graph nulls : bSet B}
    (g : NamedProbabilityCutGraph Γ X σ graph nulls) (h : Δ ≤ Γ) :
    NamedProbabilityCutGraph Δ X σ graph nulls :=
  ⟨h.trans g.sigma,h.trans g.function,h.trans g.ambient,h.trans g.zero,h.trans g.one,
    fun U m => (inf_le_inf_right _ h).trans (g.bounds U m),
    fun D U V p q r hD => g.disjointAdd D U V p q r (hD.trans h),
    fun D E r p hD => g.countableAdd D E r p (hD.trans h),
    fun U m => (inf_le_inf_right _ h).trans (g.null_iff U m)⟩

private theorem namedUpperGridArithmetic_on {Γ Δ : B} {d : ModelRiskCutNames B}
    (g : NamedUpperGridArithmetic Γ d) (h : Δ ≤ Γ) : NamedUpperGridArithmetic Δ d :=
  ⟨g.reals,g.floor,g.weightedAdd,h.trans g.weightedAddFunction,g.less,g.natZero,
    h.trans g.realZero,h.trans g.succFunction,fun m j hh => h.trans (g.order m j hh),
    fun j => h.trans (g.succ j)⟩

set_option maxHeartbeats 5000000 in
/-- The single comparison follows from the actual fixed-marginal named
experiment. Pair agreements are Borel, observed transcripts depend only
on training inputs, and the iid experiment supplies null coordinate
preimages and the usual atom/nonatom split. The diffuse implementation
uses the given Borel injection into the label carrier. -/
theorem namedBayes_single_of_experiment_Borel {Γ : B} [Nonempty (OmegaScoreIndex B)] (d : ModelRiskCutNames B)
    (t : OmegaScoreIndex B → bSet B) (label : OmegaScoreIndex B → bSet B)
    {testNull jointGraph jointNull : bSet B}
    (μGraph : NamedProbabilityCutGraph Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (νGraph : NamedProbabilityCutGraph Γ d.testing d.testComplete d.testMeasure testNull)
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (ρ : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) jointGraph jointNull)
    (trainBorel testBorel inputAtoms inputNull embed default : bSet B) (n : ℕ)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete μ.mass ν.mass ρ.mass)
    (hObs : Γ ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hCover : ∀ u : bSet B, Γ ⊓ (u ∈ᴮ d.targets) ≤ ⨆ i, u =ᴮ t i)
    (hObsAgree : ∀ i j, Γ ≤ graphAgreementEvent (bSet.prod d.training d.testing) d.obsGraph (t i) (t j) ∈ᴮ
      namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hLabAgree : ∀ i j, Γ ≤ graphAgreementEvent (bSet.prod d.training d.testing) d.labelGraph (t i) (t j) ∈ᴮ
      namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hConst : ∀ i s, Γ ⊓ (s ∈ᴮ d.training) ≤
      ⨆ a : bSet B, (a ∈ᴮ d.obsCarrier) ⊓ atomicFibreObservation d (t i) s a)
    (arith : NamedUpperGridArithmetic Γ d)
    (hRat : d.rationals = modelRationalNameCarrier B) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hRatOrder : ∀ q l : ℚ, q < l → Γ ≤ bSet.pair (rationalTag q) (rationalTag l) ∈ᴮ d.ratLess)
    (hTrainComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hTestComplete : d.testComplete = namedCompletedFamily d.testing testBorel testNull)
    (hTrainBorel : Γ ≤ sigmaFamilyValue d.training trainBorel)
    (hTrainIdeal : Γ ≤ sigmaIdealClosureValue d.trainNull) (hTrainNullMeas : Γ ≤ d.trainNull ⊆ᴮ d.trainComplete)
    (hTestIdeal : Γ ≤ sigmaIdealClosureValue testNull) (hTestNullMeas : Γ ≤ testNull ⊆ᴮ d.testComplete)

    (hTrainSingleton : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ (({s} : bSet B) ∈ᴮ trainBorel))
    (hTraining : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ bSet.is_func s)
    (hInputIdeal : Γ ≤ sigmaIdealClosureValue inputNull) (hInputEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ inputNull)
    (hInputSingleton : Γ ≤ ⨅ x : bSet B, ((x ∈ᴮ d.testing) ⊓ (x ∈ᴮ inputAtoms)ᶜ) ⟹
      (({x} : bSet B) ∈ᴮ inputNull))
    (hMarginal : ∀ j : Fin n, Γ ≤ ⨅ C : bSet B, (C ∈ᴮ inputNull) ⟹
      (namedTrainingCoordinatePreimage d.training C j.val ∈ᴮ d.trainNull))
    (hLive : ∀ s : bSet B,
      (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ namedTrainingPointAtoms d.training d.trainNull)ᶜ ≤
        diffuseTrainingValue d.testing inputAtoms s n)
    (hEmbed : Γ ≤ bSet.is_func' d.testing d.labelCarrier embed)
    (hInj : Γ ≤ bSet.is_inj embed) (hd : Γ ≤ default ∈ᴮ d.labelCarrier)
    (hLabelFunction : ∀ i, Γ ≤ bSet.is_func (label i))
    (hLabelBorel : ∀ i y, Γ ⊓ (y ∈ᴮ d.labelCarrier) ≤ namedLabelFiber d.testing (label i) y ∈ᴮ d.testComplete)
    (hLabelEq : ∀ i s, Γ ⊓ (s ∈ᴮ d.training) ≤ ⨅ (x : bSet B) (y : bSet B),
      atomicFibreLabel d (t i) s x y ⟹ (bSet.pair x y ∈ᴮ label i))
    (hAtomicLabelAgree : ∀ s : bSet B, Γ ⊓ (s ∈ᴮ namedTrainingPointAtoms d.training d.trainNull) ≤
      ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
        (namedAtomicAgreement d.testing d.labelCarrier (namedAtomicFibreLabelGraph d t s) i j ∈ᴮ d.testComplete))
    (hAtomicDefaultAgree : ∀ s : bSet B, Γ ⊓ (s ∈ᴮ namedTrainingPointAtoms d.training d.trainNull) ≤
      ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
        (namedAtomicDefaultAgreement d.testing (namedAtomicFibreLabelGraph d t s) i default ∈ᴮ d.testComplete)) :
    ∀ Δ : B, Δ ≤ Γ → ∀ a c l : ℚ, 0 ≤ a → a < c → c ≤ 1 → 2*(1-a) < l →
      (∀ (m : ℕ) (f : Fin (m+1) → OmegaScoreIndex B) (π : RationalPrior (Fin (m+1))),
        Δ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation
          (bSet.prod d.training d.testing) d.obsGraph d.labelGraph (fun i => t (f i)) ρ.mass π) →
      Δ ≤ riskUpperValue d (rationalTag l) := by
  intro Δ hD a c l ha hac hc hl hPrior
  let M := μ.restrict hD
  let V := ν.restrict hD
  let R := ρ.restrict hD
  let MGraph := namedProbabilityCutGraph_on μGraph hD
  let VGraph := namedProbabilityCutGraph_on νGraph hD
  let At := namedTrainingPointAtoms d.training d.trainNull
  let Z := bSet.prod d.training d.testing
  have hObsF := hD.trans (hObs.trans inf_le_left)
  have hLabF := hD.trans (hLab.trans inf_le_left)
  have hTest := hD.trans (νGraph.function.trans (inf_le_left.trans inf_le_left))
  have hTrain := hD.trans (μGraph.function.trans (inf_le_left.trans inf_le_left))
  have hJoint : Δ ≤ Z ∈ᴮ namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete := by
    exact namedProductBorel_rectangle_measurable M.finite.sigma V.finite.sigma
      (hD.trans μGraph.ambient) (hD.trans νGraph.ambient)
  obtain ⟨P⟩ := exists_namedBayesScorePackage R t hJoint (hObsF.trans inf_le_left) (hLabF.trans inf_le_left)
    (namedLookupsOn_of_function t (fun i => hD.trans (hTarget i)) (hD.trans hObs))
    (namedLookupsOn_of_function t (fun i => hD.trans (hTarget i)) (hD.trans hLab))
    (fun i j => hD.trans (hObsAgree i j)) (fun i j => hD.trans (hLabAgree i j))
    ⟨ha,hac.le.trans hc⟩ hac hPrior
  let H (i : OmegaScoreIndex B) := (P.score.layers i).support
  have hAtoms : Δ ≤ At ⊆ᴮ d.training := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro s
    rw [← deduction,namedTrainingPointAtoms_mem]
    exact inf_le_right.trans inf_le_left
  have hBorelSingle (s : bSet B) : Δ ⊓ (s ∈ᴮ d.training) ≤ ({s} : bSet B) ∈ᴮ trainBorel :=
    (le_inf (inf_le_left.trans (hD.trans (hTrainSingleton.trans (iInf_le _ s)))) inf_le_right).trans bv_imp_elim
  have hN0 : Δ ≤ (∅ : bSet B) ∈ᴮ d.trainNull :=
    (le_inf (le_inf le_rfl M.finite.empty_mem) M.finite.empty).trans (le_bihimp_iff.mp (M.null_iff _)).2
  have hNT : Δ ≤ (∅ : bSet B) ∈ᴮ testNull :=
    (le_inf (le_inf le_rfl V.finite.empty_mem) V.finite.empty).trans (le_bihimp_iff.mp (V.null_iff _)).2
  have hSingle (s : bSet B) : Δ ⊓ (s ∈ᴮ d.training) ≤ ({s} : bSet B) ∈ᴮ d.trainComplete := by
    rw [hTrainComplete]
    exact namedCompletedFamily_contains (inf_le_left.trans (hD.trans hTrainBorel)) (hBorelSingle s)
      (inf_le_left.trans hN0)
  have hSingleQuant : Δ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ (({s} : bSet B) ∈ᴮ d.trainComplete) :=
    le_iInf (fun s => deduction.mp (hSingle s))
  have hCount : Δ ≤ bSet.injects_into At bSet.omega :=
    namedTrainingPointAtoms_countable (MGraph.strict_additive M) (MGraph.strict_bounded M)
      hSingleQuant (MGraph.strict_positive_approx M)
  have hSec (E : bSet B) (hE : Δ ≤ E ∈ᴮ namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) (s : bSet B) :
      Δ ⊓ (s ∈ᴮ d.training) ≤ namedRelationSection d.testing E s ∈ᴮ d.testComplete :=
    namedProductBorel_testSection_measurable (inf_le_left.trans M.finite.sigma)
      (inf_le_left.trans V.finite.sigma) (inf_le_left.trans hE) inf_le_right
  have hRectMem (U W : bSet B) : (Δ ⊓ (U ∈ᴮ d.trainComplete)) ⊓ (W ∈ᴮ d.testComplete) ≤
      bSet.prod U W ∈ᴮ namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete :=
    namedProductBorel_rectangle_measurable (inf_le_left.trans (inf_le_left.trans M.finite.sigma))
      (inf_le_left.trans (inf_le_left.trans V.finite.sigma)) (inf_le_left.trans inf_le_right) inf_le_right
  have hPair (i j : OmegaScoreIndex B) :=
    namedBayesPairFailure_BorelZero d R P (fun i j => hD.trans (hObsAgree i j))
      (fun i j => hD.trans (hLabAgree i j)) i j
  have hBad (i : OmegaScoreIndex B) :=
    namedBayesPrefixBad_BorelZero d R P (fun i j => hD.trans (hObsAgree i j))
      (fun i j => hD.trans (hLabAgree i j)) i
  have hAtomicConflict := namedAtomicBayesConflict_at_all_atoms_of_pairBorel d M V R P (hLabF.trans inf_le_left)
    (hRect.restrict hD) hSingle (fun i j => (hPair i j).1) (hD.trans hTestIdeal) hSec hRectMem
  have hLocalSec (s a : bSet B) : (Δ ⊓ (s ∈ᴮ At)) ⊓ (a ∈ᴮ d.obsCarrier) ≤
      ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
        (namedRelationSection d.testing (namedAtomicBayesHighGraph d t H s a) j ∈ᴮ d.testComplete) := by
    let D := (Δ ⊓ (s ∈ᴮ At)) ⊓ (a ∈ᴮ d.obsCarrier)
    have hDD : D ≤ Δ := inf_le_left.trans inf_le_left
    have hs : D ≤ s ∈ᴮ d.training := bSet.mem_of_mem_subset (hDD.trans hAtoms) (inf_le_left.trans inf_le_right)
    exact namedAtomicBayesHighGraph_sections_sigma d t H s a (hDD.trans V.finite.sigma)
      (hDD.trans (hObsF.trans inf_le_left))
      (fun i => (le_inf hDD hs).trans (hSec _ ((P.score.layers i).support_measurable R.finite.sigma) s))
      (fun i => (le_inf (hDD.trans hD) hs).trans (hConst i s))
  obtain ⟨atomic,hAtomF,hAtomTotal,hAtom⟩ := exists_namedAtomicBayesBranch d t H At testNull default hAtoms
    (fun i => hD.trans (hTarget i)) hLabF (hObsF.trans inf_le_left)
    (fun i s => (inf_le_inf_right _ hD).trans (hConst i s)) V.finite.sigma (hD.trans hTestIdeal)
    (hD.trans hTestNullMeas) hNT (by simpa only [arith.reals] using (VGraph.strict_additive V))
    (by simpa only [arith.reals] using (VGraph.strict_bounded V)) (by
      simpa only [arith.reals] using (VGraph.strict_positive_approx V))
    (hD.trans hd) hLocalSec (fun s => (inf_le_inf_right _ hD).trans (hAtomicLabelAgree s))
    (fun s => (inf_le_inf_right _ hD).trans (hAtomicDefaultAgree s)) hAtomicConflict
  obtain ⟨fallback,hf,hF,hEval⟩ := exists_namedDiffuseDecisionFallback d.training d.testing d.obsCarrier
    d.labelCarrier inputAtoms embed default n (hD.trans hTraining) (hD.trans hEmbed) (hD.trans hd)
  have hDiffuse (i : OmegaScoreIndex B) := exists_namedBayesDiffuse_trainPatch_of_BorelZero d M V R P fallback i
    At inputAtoms embed (label i) default n (hD.trans (hTarget i)) hObsF hLabF hTest (hRect.restrict hD)
    (hBad i).1 (hBad i).2 (hD.trans hTrainIdeal) (hD.trans hTestIdeal) hF hf
    (hD.trans hEmbed) (hD.trans hd) (namedDiffuseTrainingExceptional_null_of_Borel_fibres n VGraph V (hD.trans (hLabelFunction i))
      (fun y => (inf_le_inf_right _ hD).trans (hLabelBorel i y)) (hD.trans hInputIdeal) (hD.trans hTrainIdeal)
      (hD.trans hInputEmpty) hN0 (hD.trans hInj) (hD.trans hInputSingleton) (fun j => hD.trans (hMarginal j)))
    (fun s => deduction.mpr (hD.trans (hTraining.trans (iInf_le _ s))))
    (fun s => (inf_le_inf_right _ (inf_le_inf_right _ hD)).trans (hLive s)) hEval
    (fun s => (inf_le_inf_right _ hD).trans (hLabelEq i s))
  obtain ⟨q,hq,hql⟩ := exists_between hl
  exact modelRiskUpper_namedBayesMixed_of_BorelZero_and_patches d M VGraph V R P At atomic fallback trainBorel testBorel
    (rationalTag l) q hq.le (hRect.restrict hD) hF hf hAtomF hAtomTotal hObsF hLabF
    (fun i => hD.trans (hTarget i)) (fun u => (inf_le_inf_right _ hD).trans (hCover u))
    (namedUpperGridArithmetic_on arith hD) hLess hTrain hTrainComplete hTestComplete (hD.trans hTrainBorel)
    (hD.trans hTrainIdeal) (hD.trans hTrainNullMeas) (hD.trans hTestIdeal) (hD.trans hTestNullMeas)
    hBad hAtoms hCount (hD.trans hTrainSingleton) hRat
    (hD.trans (hRatOrder q l hql)) hAtom hDiffuse

theorem namedBayes_single_of_experiment {Γ : B} [Nonempty (OmegaScoreIndex B)] (d : ModelRiskCutNames B)
    (t : OmegaScoreIndex B → bSet B) (label : OmegaScoreIndex B → bSet B)
    {testNull jointGraph jointNull : bSet B}
    (μGraph : NamedProbabilityCutGraph Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (νGraph : NamedProbabilityCutGraph Γ d.testing d.testComplete d.testMeasure testNull)
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (ρ : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) jointGraph jointNull)
    (trainBorel testBorel inputAtoms inputNull embed default : bSet B) (n : ℕ)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete μ.mass ν.mass ρ.mass)
    (hObs : Γ ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hCover : ∀ u : bSet B, Γ ⊓ (u ∈ᴮ d.targets) ≤ ⨆ i, u =ᴮ t i)
    (hObsAgree : ∀ i j, Γ ≤ graphAgreementEvent (bSet.prod d.training d.testing) d.obsGraph (t i) (t j) ∈ᴮ
      namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hLabAgree : ∀ i j, Γ ≤ graphAgreementEvent (bSet.prod d.training d.testing) d.labelGraph (t i) (t j) ∈ᴮ
      namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hConst : ∀ i s, Γ ⊓ (s ∈ᴮ d.training) ≤
      ⨆ a : bSet B, (a ∈ᴮ d.obsCarrier) ⊓ atomicFibreObservation d (t i) s a)
    (arith : NamedUpperGridArithmetic Γ d)
    (hRat : d.rationals = modelRationalNameCarrier B) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hRatOrder : ∀ q l : ℚ, q < l → Γ ≤ bSet.pair (rationalTag q) (rationalTag l) ∈ᴮ d.ratLess)
    (hTrainComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hTestComplete : d.testComplete = namedCompletedFamily d.testing testBorel testNull)
    (hTrainBorel : Γ ≤ sigmaFamilyValue d.training trainBorel)
    (hTrainIdeal : Γ ≤ sigmaIdealClosureValue d.trainNull) (hTrainNullMeas : Γ ≤ d.trainNull ⊆ᴮ d.trainComplete)
    (hTestIdeal : Γ ≤ sigmaIdealClosureValue testNull) (hTestNullMeas : Γ ≤ testNull ⊆ᴮ d.testComplete)
    (_hJointIdeal : Γ ≤ sigmaIdealClosureValue jointNull)
    (_hJointNullMeas : Γ ≤ jointNull ⊆ᴮ namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hTrainSingleton : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ (({s} : bSet B) ∈ᴮ trainBorel))
    (hTraining : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ bSet.is_func s)
    (hInputIdeal : Γ ≤ sigmaIdealClosureValue inputNull) (hInputEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ inputNull)
    (hInputSingleton : Γ ≤ ⨅ x : bSet B, ((x ∈ᴮ d.testing) ⊓ (x ∈ᴮ inputAtoms)ᶜ) ⟹
      (({x} : bSet B) ∈ᴮ inputNull))
    (hMarginal : ∀ j : Fin n, Γ ≤ ⨅ C : bSet B, (C ∈ᴮ inputNull) ⟹
      (namedTrainingCoordinatePreimage d.training C j.val ∈ᴮ d.trainNull))
    (hLive : ∀ s : bSet B,
      (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ namedTrainingPointAtoms d.training d.trainNull)ᶜ ≤
        diffuseTrainingValue d.testing inputAtoms s n)
    (hEmbed : Γ ≤ bSet.is_func' d.testing d.labelCarrier embed)
    (hInj : Γ ≤ bSet.is_inj embed) (hd : Γ ≤ default ∈ᴮ d.labelCarrier)
    (hLabelFunction : ∀ i, Γ ≤ bSet.is_func (label i))
    (hLabelBorel : ∀ i y, Γ ⊓ (y ∈ᴮ d.labelCarrier) ≤ namedLabelFiber d.testing (label i) y ∈ᴮ d.testComplete)
    (hLabelEq : ∀ i s, Γ ⊓ (s ∈ᴮ d.training) ≤ ⨅ (x : bSet B) (y : bSet B),
      atomicFibreLabel d (t i) s x y ⟹ (bSet.pair x y ∈ᴮ label i))
    (hAtomicLabelAgree : ∀ s : bSet B, Γ ⊓ (s ∈ᴮ namedTrainingPointAtoms d.training d.trainNull) ≤
      ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
        (namedAtomicAgreement d.testing d.labelCarrier (namedAtomicFibreLabelGraph d t s) i j ∈ᴮ d.testComplete))
    (hAtomicDefaultAgree : ∀ s : bSet B, Γ ⊓ (s ∈ᴮ namedTrainingPointAtoms d.training d.trainNull) ≤
      ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
        (namedAtomicDefaultAgreement d.testing (namedAtomicFibreLabelGraph d t s) i default ∈ᴮ d.testComplete)) :
    ∀ Δ : B, Δ ≤ Γ → ∀ a c l : ℚ, 0 ≤ a → a < c → c ≤ 1 → 2*(1-a) < l →
      (∀ (m : ℕ) (f : Fin (m+1) → OmegaScoreIndex B) (π : RationalPrior (Fin (m+1))),
        Δ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation
          (bSet.prod d.training d.testing) d.obsGraph d.labelGraph (fun i => t (f i)) ρ.mass π) →
      Δ ≤ riskUpperValue d (rationalTag l) :=
  namedBayes_single_of_experiment_Borel d t label μGraph νGraph μ ν ρ
    trainBorel testBorel inputAtoms inputNull embed default n hRect hObs hLab hTarget hCover hObsAgree hLabAgree
    hConst arith hRat hLess hRatOrder hTrainComplete hTestComplete hTrainBorel hTrainIdeal hTrainNullMeas
    hTestIdeal hTestNullMeas hTrainSingleton hTraining hInputIdeal hInputEmpty hInputSingleton hMarginal hLive
    hEmbed hInj hd hLabelFunction hLabelBorel hLabelEq hAtomicLabelAgree hAtomicDefaultAgree

#print axioms namedBayes_single_of_experiment_Borel
#print axioms namedBayes_single_of_experiment
end A4CH
