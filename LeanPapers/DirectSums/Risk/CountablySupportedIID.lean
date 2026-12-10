import LeanPapers.DirectSums.Risk.CountablySupportedMinimax
import LeanPapers.DirectSums.Risk.CountablySupportedModification
import LeanPapers.DirectSums.Risk.FinitePriorIID

/-! Exact targetwise randomized fixed-marginal direct sums for countably
supported label laws, with unrestricted label and target cardinalities. -/

open Set MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.CountablySupported

open FinitePrior

/-- For arbitrary measurable input paths with per-target countable support,
the finite-prior identity and exact randomized product risk hold without
any measurable pairwise agreement hypothesis. -/
theorem targetwiseMinimax_of_countably_supported_train_label
    {I X A Y : Type*} [Nonempty I] [Nonempty A] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (train : X → I → A) (label : X → I → Y)
    (hTf : ∀ i a, MeasurableSet {x | train x i = a})
    (hLf : ∀ i b, MeasurableSet {x | label x i = b})
    (hTSupp : ∀ i, HasCountableSupport μ (fun x => train x i))
    (hLSupp : ∀ i, HasCountableSupport μ (fun x => label x i)) :
    targetwiseMinimaxAccuracy μ train label = sInf (finitePriorValues μ train label) ∧
    ∀ r : ℕ,
      targetwiseMinimaxRisk (Measure.pi (fun _ : Fin r => μ))
          (productPath r train) (productPath r label) =
        1 - (1 - targetwiseMinimaxRisk μ train label) ^ r := by
  obtain ⟨train',hT,hTf',hTR⟩ :=
    exists_countableRange_modification μ (Classical.choice ‹Nonempty A›) train hTf hTSupp
  obtain ⟨label',hL,hLf',hLR⟩ :=
    exists_countableRange_modification μ (Classical.choice ‹Nonempty Y›) label hLf hLSupp
  have hT' := measurableAgreement_of_countable_range hTf' hTR
  have hL' := measurableAgreement_of_countable_range hLf' hLR
  have hSupport (i : I) : HasCountableSupport μ
      (pairedPath (fun i x => train' x i) (fun i x => label' x i) i) := by
    have ht : HasCountableSupport μ (fun x => train' x i) :=
      ⟨_,hTR i,ae_of_all μ (fun x => ⟨x,rfl⟩)⟩
    have hl : HasCountableSupport μ (fun x => label' x i) :=
      ⟨_,hLR i,ae_of_all μ (fun x => ⟨x,rfl⟩)⟩
    exact ht.prod hl
  have hPrim := targetwiseMinimax_eq_finitePriors_of_supported_paths μ
    (fun i x => train' x i) (fun i x => label' x i) hT' hL' hTf' hLf' hSupport
  have hA := achievable_congr_ae μ hT hL
  have hValues := finitePriorValues_congr_ae μ hT hL
  constructor
  · unfold targetwiseMinimaxAccuracy at hPrim ⊢
    rw [hA,hValues]
    exact hPrim
  · intro r
    have hPA := achievable_congr_ae (Measure.pi (fun _ : Fin r => μ))
      (productPath_congr_ae μ r hT) (productPath_congr_ae μ r hL)
    have hProd := targetwiseMinimaxRisk_power_of_finite_prior_identity r μ hT' hL' hPrim
    unfold targetwiseMinimaxRisk targetwiseMinimaxAccuracy at hProd ⊢
    rw [hPA,hA]
    exact hProd

/-- The iid fixed-marginal model in Proposition A.2, with each target's
label law supported on a countable set that may depend on the target.
The learned probabilities are measurable along each target separately.
The experiment uses `n` training inputs and one independent test input. -/
theorem iid_targetwiseMinimax_of_countably_supported_labels
    {I X Y : Type*} [Nonempty I] [Nonempty Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (D : Measure X) [IsProbabilityMeasure D] (n : ℕ) (h : I → X → Y)
    (hMeas : ∀ t, Measurable (h t)) (hSupport : ∀ t, HasCountableSupport D (h t)) :
    let μ := Measure.pi (fun _ : Fin (n+1) => D)
    let train := trainingPath (n := n) h
    let test := testPath (n := n) h
    targetwiseMinimaxAccuracy μ train test = sInf (finitePriorValues μ train test) ∧
    ∀ r : ℕ,
      targetwiseMinimaxRisk (Measure.pi (fun _ : Fin r => μ))
          (productPath r train) (productPath r test) =
        1 - (1 - targetwiseMinimaxRisk μ train test) ^ r := by
  dsimp only
  let μ := Measure.pi (fun _ : Fin (n+1) => D)
  have ht (t : I) : Measurable (fun s : Fin (n+1) → X => trainingPath h s t) :=
    measurable_pi_iff.mpr (fun j => (hMeas t).comp (measurable_pi_apply j.succ))
  have hp (t : I) : Measurable (fun s : Fin (n+1) → X => testPath h s t) :=
    (hMeas t).comp (measurable_pi_apply 0)
  have hi (t : I) {S : Set Y} (hS : ∀ᵐ x ∂D, h t x ∈ S) (k : Fin (n+1)) :
      ∀ᵐ s ∂μ, h t (s k) ∈ S :=
    (measurePreserving_eval (fun _ : Fin (n+1) => D) k).quasiMeasurePreserving.ae hS
  apply targetwiseMinimax_of_countably_supported_train_label μ
    (trainingPath h) (testPath h)
    (fun t a => (MeasurableSet.singleton a).preimage (ht t))
    (fun t b => (MeasurableSet.singleton b).preimage (hp t))
  · intro t
    obtain ⟨S,hSc,hS⟩ := hSupport t
    exact ⟨{f : Fin n → Y | ∀ j, f j ∈ S},Set.countable_pi (fun _ => hSc),
      ae_all_iff.mpr (fun j : Fin n => hi t hS j.succ)⟩
  · intro t
    obtain ⟨S,hSc,hS⟩ := hSupport t
    exact ⟨S,hSc,hi t hS 0⟩

end LeanPapers.DirectSums.Risk.CountablySupported
