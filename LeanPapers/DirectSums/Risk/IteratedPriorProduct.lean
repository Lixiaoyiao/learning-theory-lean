import LeanPapers.DirectSums.Risk.IteratedDeterministicProduct
import LeanPapers.DirectSums.Risk.FinitePriorIID

/-! The product finite prior bounds all test-first iterated randomized rules. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.FinitePrior

open CountablySupported

variable {I Z S X O A Y : Type*} [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Nonempty I]

private theorem value_recode_observation {J : Type*} [Fintype J]
    {W V B C L : Type*} (π : Law J) (e : W → V) (b : B ≃ C)
    (obs : V → J → C) (label : V → J → L) (z : W) :
    value π (fun z i => b.symm (obs (e z) i)) (fun z i => label (e z) i) z = value π obs label (e z) := by
  have h : matrix (fun z i => b.symm (obs (e z) i)) z = matrix obs (e z) := by
    funext i j
    simp [matrix,matchCode]
  simp only [value,experiment,h]
  rfl

private theorem finite_product_value_bound {J : Type*} [Fintype J] [Nonempty J]
    (r : ℕ) (μ : Measure Z) [IsProbabilityMeasure μ] (π : Law J)
    {obs : Z → J → O} {label : Z → J → Y}
    (hO : MeasurableAgreement obs) (hL : MeasurableAgreement label) :
    (∫ z, value (Law.pi (fun _ : Fin r => π)) (productPath r obs) (productPath r label) z
      ∂Measure.pi (fun _ : Fin r => μ)) ≤ (∫ z, value π obs label z ∂μ)^r := by
  have hA := finite_prior_measured_accuracy_attained (μ := Measure.pi (fun _ : Fin r => μ))
    (Law.pi (fun _ : Fin r => π)) (productAgreement r hO) (productAgreement r hL)
  rw [← hA.2]
  exact (finite_prior_tensorization_targetwise r μ π hO hL).1 _ hA.1

/-- A finite-prior identity for the single task yields the randomized
product lower bound even for test-first integration. The input equivalence
allows the product paths to be entered in training-and-test order. -/
theorem iterated_productRisk_lower_of_finite_prior_identity (r : ℕ)
    (μ : Measure Z) (σ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] [IsProbabilityMeasure D]
    (e : S × X ≃ᵐ (Fin r → Z)) (b : A ≃ (Fin r → O))
    (hE : MeasurePreserving e (σ.prod D) (Measure.pi (fun _ : Fin r => μ)))
    {obs : Z → I → O} {label : Z → I → Y}
    (hO : MeasurableAgreement obs) (hL : MeasurableAgreement label)
    (hPrior : targetwiseMinimaxAccuracy μ obs label = sInf (finitePriorValues μ obs label)) :
    1 - (1 - targetwiseMinimaxRisk μ obs label)^r ≤
      iteratedMinimaxRisk σ D (fun z t => b.symm (productPath r obs (e z) t))
        (fun z t => productPath r label (e z) t) := by
  let obsP (z : S × X) (t : Fin r → I) := b.symm (productPath r obs (e z) t)
  let labP (z : S × X) (t : Fin r → I) := productPath r label (e z) t
  let v := targetwiseMinimaxAccuracy μ obs label
  let w := iteratedMinimaxAccuracy σ D obsP labP
  have hv₀ : 0 ≤ v := le_csSup (achievable_bdd μ obs label) (zero_achievable μ obs hL)
  have hLabP : MeasurableAgreement labP := fun t u => (productAgreement r hL t u).preimage e.measurable
  have hW0 : 0 ∈ iteratedAchievable σ D obsP labP :=
    achievable_subset_iterated σ D obsP labP (zero_achievable (σ.prod D) obsP hLabP)
  have hBound {m : ℕ} (t : Fin (m+1) → I) (π : Law (Fin (m+1))) :
      w ≤ (∫ z, value π (fun z j => obs z (t j)) (fun z j => label z (t j)) z ∂μ)^r := by
    let obs' (z : Z) (j : Fin (m+1)) := obs z (t j)
    let lab' (z : Z) (j : Fin (m+1)) := label z (t j)
    let π' := Law.pi (fun _ : Fin r => π)
    let t' (s : Fin r → Fin (m+1)) (i : Fin r) := t (s i)
    have ho' : MeasurableAgreement obs' := fun i j => hO (t i) (t j)
    have hl' : MeasurableAgreement lab' := fun i j => hL (t i) (t j)
    have hp : value π' (fun z j => obsP z (t' j)) (fun z j => labP z (t' j)) =
        fun z => value π' (productPath r obs') (productPath r lab') (e z) := by
      funext z
      exact value_recode_observation π' e b (productPath r obs') (productPath r lab') z
    have hM : AEStronglyMeasurable
        (value π' (fun z j => obsP z (t' j)) (fun z j => labP z (t' j))) (σ.prod D) := by
      rw [hp]
      exact ((measurable_value π' (productAgreement r ho') (productAgreement r hl')).comp
        e.measurable).aestronglyMeasurable
    apply csSup_le ⟨0,hW0⟩
    rintro a ⟨K,hK,hAcc⟩
    have hA : a ≤ π'.expect (iteratedAccuracy σ D
        (fun z j => obsP z (t' j)) (fun z j => labP z (t' j)) K) :=
      (π'.expect_const a).symm.le.trans (π'.expect_mono (fun j => hAcc (t' j)))
    refine hA.trans ((iterated_averagedAccuracy_le_integral_value σ D π' hM
      ⟨hK.1,fun j => hK.2 (t' j)⟩).trans ?_)
    rw [hp,hE.integral_comp']
    exact finite_product_value_bound r μ π ho' hl'
  have hw : w ≤ v^r := by
    by_contra! h
    let δ := (w-v^r)/((r : ℝ)+1)
    have hr : 0 < (r : ℝ)+1 := by positivity
    have hδ : 0 < δ := div_pos (sub_pos.mpr h) hr
    have hinf : sInf (finitePriorValues μ obs label) < v+δ := by
      rw [← hPrior]
      exact lt_add_of_pos_right v hδ
    obtain ⟨_,⟨m,t,π,rfl⟩,hb⟩ := exists_lt_of_csInf_lt (finitePriorValues_nonempty μ obs label) hinf
    let obs' (z : Z) (j : Fin (m+1)) := obs z (t j)
    let lab' (z : Z) (j : Fin (m+1)) := label z (t j)
    let c := ∫ z, value π obs' lab' z ∂μ
    change c < v+δ at hb
    have hvc : v ≤ c :=
      (targetwiseMinimaxAccuracy_le_sInf_finitePriorValues μ hO hL).trans
        (csInf_le (finitePriorValues_bddBelow μ obs label) ⟨m,t,π,rfl⟩)
    have hc₁ : c ≤ 1 := by
      simpa only [integral_const,probReal_univ,one_smul] using
        (integral_mono_of_nonneg (μ := μ)
          (ae_of_all μ (fun z => (value_nonneg_le_one π obs' lab' z).1))
          (integrable_const (1 : ℝ))
          (ae_of_all μ (fun z => (value_nonneg_le_one π obs' lab' z).2)))
    have hwc : w ≤ c^r := hBound t π
    have hGap := unit_pow_gap v c hv₀ hvc hc₁ r
    have hδeq : δ*((r:ℝ)+1) = w-v^r := div_mul_cancel₀ _ hr.ne'
    have hErr := mul_le_mul_of_nonneg_left (show c-v ≤ δ by linarith) (show 0 ≤ (r:ℝ) by positivity)
    nlinarith
  change 1 - (1 - (1-v))^r ≤ 1-w
  simpa only [sub_sub_cancel] using sub_le_sub_left hw (1:ℝ)

end LeanPapers.DirectSums.Risk.FinitePrior
