import LeanPapers.DirectSums.Risk.CountablySupportedIID
import LeanPapers.DirectSums.Risk.CountablySupportedIterated
import LeanPapers.DirectSums.Risk.TargetwiseRiskTransport

/-! Exact randomized direct sums with test-first integration and separately
completed target laws in the iid fixed-marginal experiment. -/

open Set MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.CountablySupported

open FinitePrior

/-- Countably supported target paths make the joint and iterated models
equivalent in minimax risk without measurable agreement assumptions. -/
theorem iteratedMinimaxRisk_eq_targetwise_of_supported_paths
    {I S X A Y : Type*} [Nonempty I] [Nonempty A] [Nonempty Y]
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure S) (D : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) (label : S × X → I → Y)
    (hTf : ∀ i a, MeasurableSet {z | obs z i = a})
    (hLf : ∀ i b, MeasurableSet {z | label z i = b})
    (hTSupp : ∀ i, HasCountableSupport (μ.prod D) (fun z => obs z i))
    (hLSupp : ∀ i, HasCountableSupport (μ.prod D) (fun z => label z i)) :
    iteratedMinimaxRisk μ D obs label = targetwiseMinimaxRisk (μ.prod D) obs label := by
  let ν := μ.prod D
  obtain ⟨obs',hT,hTf',hTR⟩ :=
    exists_countableRange_modification ν (Classical.choice ‹Nonempty A›) obs hTf hTSupp
  obtain ⟨label',hL,hLf',hLR⟩ :=
    exists_countableRange_modification ν (Classical.choice ‹Nonempty Y›) label hLf hLSupp
  have hT' := measurableAgreement_of_countable_range hTf' hTR
  have hL' := measurableAgreement_of_countable_range hLf' hLR
  have hId := (targetwiseMinimax_of_countably_supported_train_label ν obs label hTf hLf hTSupp hLSupp).1
  apply iteratedMinimaxRisk_eq_targetwise_of_finite_priors μ D ?_ ?_ hId
  · rw [achievable_congr_ae ν hT hL]
    exact ⟨0,zero_achievable ν obs' hL'⟩
  · intro m t π
    apply (measurable_value π (fun i j => hT' (t i) (t j))
      (fun i j => hL' (t i) (t j))).aestronglyMeasurable.congr
    filter_upwards [ae_all_iff.mpr (fun j : Fin (m+1) => hT (t j)),
      ae_all_iff.mpr (fun j : Fin (m+1) => hL (t j))] with z hz h'z
    have ho : FinitePrior.matrix (fun z j => obs z (t j)) z =
        FinitePrior.matrix (fun z j => obs' z (t j)) z :=
      congrArg (fun f : Fin (m+1) → A => fun j => matchCode f (f j)) (funext hz)
    have hl : FinitePrior.matrix (fun z j => label z (t j)) z =
        FinitePrior.matrix (fun z j => label' z (t j)) z :=
      congrArg (fun f : Fin (m+1) → Y => fun j => matchCode f (f j)) (funext h'z)
    simp only [value,experiment,ho,hl]

abbrev splitTraining {I X Y : Type*} {n : ℕ}
    (h : I → X → Y) (z : (Fin n → X) × X) (t : I) : Fin n → Y :=
  fun j => h t (z.1 j)

abbrev splitTest {I X Y : Type*} {n : ℕ}
    (h : I → X → Y) (z : (Fin n → X) × X) (t : I) : Y :=
  h t z.2

/-- The rows of the input path can be separated into training inputs and
test input, with the same minimax risk under the iterated convention. -/
theorem iid_iteratedMinimaxRisk_eq_path_of_supported_labels
    {I X Y : Type*} [Nonempty I] [Nonempty Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (D : Measure X) [IsProbabilityMeasure D] (n : ℕ) (h : I → X → Y)
    (hMeas : ∀ t, Measurable (h t)) (hSupport : ∀ t, HasCountableSupport D (h t)) :
    iteratedMinimaxRisk (Measure.pi (fun _ : Fin n => D)) D (splitTraining h) (splitTest h) =
      targetwiseMinimaxRisk (Measure.pi (fun _ : Fin (n+1) => D)) (trainingPath h) (testPath h) := by
  let σ := Measure.pi (fun _ : Fin n => D)
  let ν := σ.prod D
  have hTrainMeas (t : I) : Measurable (fun z : (Fin n → X) × X => splitTraining h z t) :=
    measurable_pi_iff.mpr (fun j => (hMeas t).comp ((measurable_pi_apply j).comp measurable_fst))
  have hTestMeas (t : I) : Measurable (fun z : (Fin n → X) × X => splitTest h z t) :=
    (hMeas t).comp measurable_snd
  have hTrainSupp (t : I) : HasCountableSupport ν (fun z => splitTraining h z t) := by
    obtain ⟨B,hBc,hB⟩ := hSupport t
    refine ⟨{f : Fin n → Y | ∀ j, f j ∈ B},Set.countable_pi (fun _ => hBc),ae_all_iff.mpr (fun j => ?_)⟩
    have hf : MeasurePreserving (Prod.fst : (Fin n → X) × X → Fin n → X) ν σ := measurePreserving_fst
    exact ((measurePreserving_eval (fun _ : Fin n => D) j).comp hf).quasiMeasurePreserving.ae hB
  have hTestSupp (t : I) : HasCountableSupport ν (fun z => splitTest h z t) := by
    obtain ⟨B,hBc,hB⟩ := hSupport t
    have hf : MeasurePreserving (Prod.snd : (Fin n → X) × X → X) ν D := measurePreserving_snd
    exact ⟨B,hBc,hf.quasiMeasurePreserving.ae hB⟩
  have hRisk := iteratedMinimaxRisk_eq_targetwise_of_supported_paths σ D (splitTraining h) (splitTest h)
    (fun t a => (MeasurableSet.singleton a).preimage (hTrainMeas t))
    (fun t b => (MeasurableSet.singleton b).preimage (hTestMeas t)) hTrainSupp hTestSupp
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
  let e : ((Fin n → X) × X) ≃ᵐ (Fin (n+1) → X) := (e₀.trans MeasurableEquiv.prodComm).symm
  have h₀ : MeasurePreserving e₀ (Measure.pi (fun _ : Fin (n+1) => D)) (D.prod σ) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => D) 0
  have hSwap : MeasurePreserving (Prod.swap : X × (Fin n → X) → (Fin n → X) × X)
      (D.prod σ) ν := Measure.measurePreserving_swap
  have hE : MeasurePreserving e ν (Measure.pi (fun _ : Fin (n+1) => D)) :=
    (hSwap.comp h₀).symm
  have ht : (fun z t => trainingPath h (e z) t) = splitTraining h := by
    funext z t j
    change h t (Fin.insertNth (α := fun _ : Fin (n+1) => X) 0 z.2 z.1 j.succ) = h t (z.1 j)
    rw [Fin.insertNth_zero',Fin.cons_succ]
  have hp : (fun z t => testPath h (e z) t) = splitTest h := by
    funext z t
    change h t (Fin.insertNth (α := fun _ : Fin (n+1) => X) 0 z.2 z.1 0) = h t z.2
    rw [Fin.insertNth_apply_same]
  have hTransport := targetwiseMinimaxRisk_reindex e (Equiv.refl (Fin n → Y)) hE
    (trainingPath h) (testPath h)
  exact hRisk.trans (by simpa only [Equiv.refl_symm,Equiv.refl_apply,ht,hp] using hTransport)

/-- Proposition A.2 for countably supported label pushforwards in the
targetwise completed iterated iid model, with actual product examples. -/
theorem iid_iterated_directSum_of_countably_supported_labels
    {I X Y : Type*} [Nonempty I] [Nonempty Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (D : Measure X) [IsProbabilityMeasure D] (n r : ℕ) (h : I → X → Y)
    (hMeas : ∀ t, Measurable (h t)) (hSupport : ∀ t, HasCountableSupport D (h t)) :
    let P := Measure.pi (fun _ : Fin r => D)
    let e := iteratedMinimaxRisk (Measure.pi (fun _ : Fin n => D)) D (splitTraining h) (splitTest h)
    iteratedMinimaxRisk (Measure.pi (fun _ : Fin n => P)) P
      (splitTraining (productConcept r h)) (splitTest (productConcept r h)) = 1 - (1 - e) ^ r := by
  dsimp only
  let P := Measure.pi (fun _ : Fin r => D)
  have hMeasP (t : Fin r → I) : Measurable (productConcept r h t) :=
    measurable_pi_iff.mpr (fun i => (hMeas (t i)).comp (measurable_pi_apply i))
  have hSupportP (t : Fin r → I) : HasCountableSupport P (productConcept r h t) := by
    choose B hBc hB using fun i : Fin r => hSupport (t i)
    refine ⟨{f : Fin r → Y | ∀ i, f i ∈ B i},Set.countable_pi hBc, ae_all_iff.mpr (fun i => ?_)⟩
    exact (measurePreserving_eval (fun _ : Fin r => D) i).quasiMeasurePreserving.ae (hB i)
  rw [iid_iteratedMinimaxRisk_eq_path_of_supported_labels P n _ hMeasP hSupportP,
    iid_iteratedMinimaxRisk_eq_path_of_supported_labels D n h hMeas hSupport]
  let e : (Fin (n+1) → Fin r → X) ≃ᵐ (Fin r → Fin (n+1) → X) := transposePaths
  let b : (Fin n → Fin r → Y) ≃ (Fin r → Fin n → Y) := transposePaths.toEquiv
  have hTransport := targetwiseMinimaxRisk_reindex e b (measurePreserving_transpose_iid D)
    (productPath r (trainingPath h)) (productPath r (testPath h))
  exact hTransport.trans ((iid_targetwiseMinimax_of_countably_supported_labels D n h hMeas hSupport).2 r)

end LeanPapers.DirectSums.Risk.CountablySupported
