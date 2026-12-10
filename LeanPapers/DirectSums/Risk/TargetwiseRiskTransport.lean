import LeanPapers.DirectSums.Risk.StandardBorelDirectSumCH

/-! Measure-preserving reindexing of paths and bijective recoding of
transcripts leave targetwise minimax unchanged. -/

open MeasureTheory
open scoped Classical Cardinal

noncomputable section

namespace LeanPapers.DirectSums.Risk.FinitePrior

variable {Θ Z Z' O O' Y : Type*} [MeasurableSpace Z] [MeasurableSpace Z'] [MeasurableSpace Y]

private theorem admissible_reindex (e : Z' ≃ᵐ Z) (b : O' ≃ O) {μ : Measure Z} {ν : Measure Z'}
    (hE : MeasurePreserving e ν μ) {obs : Z → Θ → O} {label : Z → Θ → Y} {K : Z → O → Measure Y}
    (h : Admissible μ obs label K) :
    Admissible ν (fun z t => b.symm (obs (e z) t)) (fun z t => label (e z) t)
      (fun z o => K (e z) (b o)) := by
  refine ⟨fun z o => h.1 (e z) (b o),fun t => ?_⟩
  simpa only [b.apply_symm_apply] using (h.2 t).comp_quasiMeasurePreserving hE.quasiMeasurePreserving

private theorem targetAccuracy_reindex (e : Z' ≃ᵐ Z) (b : O' ≃ O) {μ : Measure Z} {ν : Measure Z'}
    (hE : MeasurePreserving e ν μ) (obs : Z → Θ → O) (label : Z → Θ → Y)
    (K : Z → O → Measure Y) (t : Θ) :
    targetAccuracy ν (fun z i => b.symm (obs (e z) i)) (fun z i => label (e z) i)
      (fun z o => K (e z) (b o)) t = targetAccuracy μ obs label K t := by
  simpa only [targetAccuracy,b.apply_symm_apply] using
    hE.integral_comp e.measurableEmbedding (fun z => (K z (obs z t)).real {label z t})

private theorem deterministicAchievable_reindex_one_way (e : Z' ≃ᵐ Z) (b : O' ≃ O)
    {μ : Measure Z} {ν : Measure Z'} (hE : MeasurePreserving e ν μ)
    (obs : Z → Θ → O) (label : Z → Θ → Y) :
    deterministicAchievable μ obs label ⊆
      deterministicAchievable ν (fun z i => b.symm (obs (e z) i)) (fun z i => label (e z) i) := by
  rintro a ⟨d,hD,hA⟩
  refine ⟨fun z o => d (e z) (b o),admissible_reindex e b hE hD,fun i => ?_⟩
  exact (hA i).trans_eq (targetAccuracy_reindex e b hE obs label (diracRule d) i).symm

theorem deterministicTargetwiseRisk_reindex (e : Z' ≃ᵐ Z) (b : O' ≃ O)
    {μ : Measure Z} {ν : Measure Z'} (hE : MeasurePreserving e ν μ)
    (obs : Z → Θ → O) (label : Z → Θ → Y) :
    deterministicTargetwiseRisk ν (fun z i => b.symm (obs (e z) i)) (fun z i => label (e z) i) =
      deterministicTargetwiseRisk μ obs label := by
  unfold deterministicTargetwiseRisk
  congr 2
  apply Set.Subset.antisymm _ (deterministicAchievable_reindex_one_way e b hE obs label)
  simpa only [MeasurableEquiv.apply_symm_apply,Equiv.symm_symm,Equiv.apply_symm_apply] using
    deterministicAchievable_reindex_one_way e.symm b.symm hE.symm
      (fun z i => b.symm (obs (e z) i)) (fun z i => label (e z) i)

private theorem achievable_reindex_one_way (e : Z' ≃ᵐ Z) (b : O' ≃ O)
    {μ : Measure Z} {ν : Measure Z'} (hE : MeasurePreserving e ν μ)
    (obs : Z → Θ → O) (label : Z → Θ → Y) :
    achievable μ obs label ⊆ achievable ν (fun z i => b.symm (obs (e z) i)) (fun z i => label (e z) i) := by
  rintro a ⟨K,hK,hA⟩
  exact ⟨fun z o => K (e z) (b o),admissible_reindex e b hE hK,
    fun i => (hA i).trans_eq (targetAccuracy_reindex e b hE obs label K i).symm⟩

theorem targetwiseMinimaxRisk_reindex (e : Z' ≃ᵐ Z) (b : O' ≃ O)
    {μ : Measure Z} {ν : Measure Z'} (hE : MeasurePreserving e ν μ)
    (obs : Z → Θ → O) (label : Z → Θ → Y) :
    targetwiseMinimaxRisk ν (fun z i => b.symm (obs (e z) i)) (fun z i => label (e z) i) =
      targetwiseMinimaxRisk μ obs label := by
  unfold targetwiseMinimaxRisk targetwiseMinimaxAccuracy
  congr 2
  apply Set.Subset.antisymm _ (achievable_reindex_one_way e b hE obs label)
  simpa only [MeasurableEquiv.apply_symm_apply,Equiv.symm_symm,Equiv.apply_symm_apply] using
    achievable_reindex_one_way e.symm b.symm hE.symm
      (fun z i => b.symm (obs (e z) i)) (fun z i => label (e z) i)

def transposePaths {I J X : Type*} [MeasurableSpace X] : (I → J → X) ≃ᵐ (J → I → X) where
  toFun z j i := z i j
  invFun z i j := z j i
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr (fun j => measurable_pi_iff.mpr (fun i =>
    (measurable_pi_apply j).comp (measurable_pi_apply i)))
  measurable_invFun := measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j =>
    (measurable_pi_apply i).comp (measurable_pi_apply j)))

def productConcept {Θ X Y : Type*} (r : ℕ) (h : Θ → X → Y)
    (t : Fin r → Θ) (x : Fin r → X) : Fin r → Y := fun i => h (t i) (x i)

/-- Recode actual iid product observations as independent coordinate paths. -/
theorem iid_product_deterministicTargetwiseRisk_eq {Θ X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (h : Θ → X → Y) (D : Measure X)
    [IsProbabilityMeasure D] (n r : ℕ) :
    deterministicTargetwiseRisk (Measure.pi (fun _ : Fin (n+1) => Measure.pi (fun _ : Fin r => D)))
      (trainingPath (productConcept r h)) (testPath (productConcept r h)) =
    deterministicTargetwiseRisk (Measure.pi (fun _ : Fin r => Measure.pi (fun _ : Fin (n+1) => D)))
      (productPath r (trainingPath h)) (productPath r (testPath h)) := by
  let e : (Fin (n+1) → Fin r → X) ≃ᵐ (Fin r → Fin (n+1) → X) := transposePaths
  let b : (Fin n → Fin r → Y) ≃ (Fin r → Fin n → Y) := transposePaths.toEquiv
  exact deterministicTargetwiseRisk_reindex e b (measurePreserving_transpose_iid D)
    (productPath r (trainingPath h)) (productPath r (testPath h))

end LeanPapers.DirectSums.Risk.FinitePrior

namespace LeanPapers.DirectSums.Risk

open FinitePrior

universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]

/-- The deterministic CH comparison written for iid samples of product
observations, with training and test labels in their actual row layout. -/
theorem iid_row_deterministic_directSum_of_CH_uncountable_labels
    {H : Set {h : X → Y // Measurable h}} [Nonempty (BorelConcept H)]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁) (hY : ¬ Countable Y)
    (D : Measure X) [IsProbabilityMeasure D] (n r : ℕ) :
    let h (f : BorelConcept H) := f.val.val
    let μ := Measure.pi (fun _ : Fin (n+1) => D)
    let μᵣ := Measure.pi (fun _ : Fin (n+1) => Measure.pi (fun _ : Fin r => D))
    let e := deterministicTargetwiseRisk μ (trainingPath h) (testPath h)
    let eᵣ := deterministicTargetwiseRisk μᵣ (trainingPath (productConcept r h)) (testPath (productConcept r h))
    (1/4:ℝ)*min 1 ((r:ℝ)*e) ≤ eᵣ ∧ eᵣ ≤ min 1 ((r:ℝ)*e) := by
  dsimp only
  rw [iid_product_deterministicTargetwiseRisk_eq]
  exact iid_deterministicTargetwiseRisk_directSum_of_CH_uncountable_labels (H := H) hCH hY D n r

end LeanPapers.DirectSums.Risk
