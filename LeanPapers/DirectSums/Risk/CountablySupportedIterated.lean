import LeanPapers.DirectSums.Risk.TargetwiseMinimaxTensorization
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite-prior minimax also controls rules whose success is measurable
only for the two successive integrations over training and test inputs. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.CountablySupported

open FinitePrior

variable {I S X A Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- The inner test integral exists on almost every training row, and its
value is measurable in the completed training law. Each target has its
own exceptional sets. Joint measurability is not required. -/
def IteratedAdmissible (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) (K : S × X → A → Measure Y) : Prop :=
  (∀ z a, IsProbabilityMeasure (K z a)) ∧ ∀ t,
    (∀ᵐ s ∂μ, AEStronglyMeasurable (fun x => (K (s,x) (obs (s,x) t)).real {label (s,x) t}) D) ∧
    AEStronglyMeasurable (fun s => ∫ x, (K (s,x) (obs (s,x) t)).real {label (s,x) t} ∂D) μ

def iteratedAccuracy (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) (K : S × X → A → Measure Y) (t : I) : ℝ :=
  ∫ s, ∫ x, (K (s,x) (obs (s,x) t)).real {label (s,x) t} ∂D ∂μ

def iteratedAchievable (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) : Set ℝ :=
  {a | ∃ K, IteratedAdmissible μ D obs label K ∧ ∀ t, a ≤ iteratedAccuracy μ D obs label K t}

def iteratedMinimaxAccuracy (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) : ℝ :=
  sSup (iteratedAchievable μ D obs label)

def iteratedMinimaxRisk (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) : ℝ :=
  1 - iteratedMinimaxAccuracy μ D obs label

private theorem integral_unit_bounds {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → ℝ)
    (h : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : 0 ≤ (∫ z, f z ∂μ) ∧ (∫ z, f z ∂μ) ≤ 1 := by
  refine ⟨integral_nonneg (fun z => (h z).1),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_of_nonneg (μ := μ) (ae_of_all μ (fun z => (h z).1))
      (integrable_const (1 : ℝ)) (ae_of_all μ (fun z => (h z).2))

private theorem expect_integral {Z J : Type*} [Fintype J] [MeasurableSpace Z]
    (μ : Measure Z) (π : Law J) (f : Z → J → ℝ) (h : ∀ j, Integrable (fun z => f z j) μ) :
    π.expect (fun j => ∫ z, f z j ∂μ) = ∫ z, π.expect (f z) ∂μ := by
  unfold Law.expect
  rw [integral_finset_sum Finset.univ (fun j _ => (h j).const_mul (π.mass j))]
  simp only [integral_const_mul]

omit [MeasurableSingletonClass Y] in
/-- Fubini embeds all jointly measurable targetwise success rules into
the iterated model, preserving their payoff for every target. -/
theorem achievable_subset_iterated (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) (label : S × X → I → Y) :
    achievable (μ.prod D) obs label ⊆ iteratedAchievable μ D obs label := by
  rintro a ⟨K,hK,hAcc⟩
  have hInt (t : I) : Integrable (fun z => (K z (obs z t)).real {label z t}) (μ.prod D) := by
    apply integrable_unit_bounded (hK.2 t)
    intro z
    letI := hK.1 z (obs z t)
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  refine ⟨K,⟨hK.1,fun t => ⟨(hInt t).prod_right_ae.mono (fun _ hx => hx.aestronglyMeasurable),
    (hInt t).integral_prod_left.aestronglyMeasurable⟩⟩,fun t => ?_⟩
  exact (hAcc t).trans_eq (integral_prod _ (hInt t))

/-- A finite-prior pointwise Bayes upper bound can be integrated twice
even when the rule's success need not be jointly measurable. -/
theorem iterated_averagedAccuracy_le_integral_value [Fintype I] [Nonempty I]
    (μ : Measure S) (D : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (π : Law I) {obs : S × X → I → A} {label : S × X → I → Y} {K : S × X → A → Measure Y}
    (hValue : AEStronglyMeasurable (value π obs label) (μ.prod D))
    (hK : IteratedAdmissible μ D obs label K) :
    π.expect (iteratedAccuracy μ D obs label K) ≤ ∫ z, value π obs label z ∂μ.prod D := by
  let f (z : S × X) (t : I) := (K z (obs z t)).real {label z t}
  have hf (z : S × X) (t : I) : 0 ≤ f z t ∧ f z t ≤ 1 := by
    letI := hK.1 z (obs z t)
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have hOuter (t : I) : Integrable (fun s => ∫ x, f (s,x) t ∂D) μ :=
    integrable_unit_bounded (hK.2 t).2 (fun s => integral_unit_bounds D _ (fun x => hf (s,x) t))
  have hV := integrable_unit_bounded hValue (value_nonneg_le_one π obs label)
  unfold iteratedAccuracy
  change π.expect (fun t => ∫ s, ∫ x, f (s,x) t ∂D ∂μ) ≤ _
  rw [expect_integral μ π _ hOuter,integral_prod _ hV]
  apply integral_mono_of_nonneg
    (ae_of_all μ (fun s => π.expect_nonneg _
      (fun t => (integral_unit_bounds D _ (fun x => hf (s,x) t)).1))) hV.integral_prod_left
  filter_upwards [ae_all_iff.mpr (fun t => (hK.2 t).1),hV.prod_right_ae] with s hs hVs
  rw [expect_integral D π _ (fun t => integrable_unit_bounded (hs t) (fun x => hf (s,x) t))]
  apply integral_mono_of_nonneg
    (ae_of_all D (fun x => π.expect_nonneg _ (fun t => (hf (s,x) t).1))) hVs
  apply ae_of_all
  intro x
  let z := (s,x)
  exact pointwise_accuracy_le_bayes_of_codes π (obs z) (label z)
    (matchCode (obs z)) (matchCode (label z))
    (fun i j h => (matchCode_realized_iff (obs z) i (obs z j)).mp h)
    (matchCode_fiber (label z)) (measurable_matchCode (label z)) (K z) (hK.1 z)

variable [Nonempty I]

/-- Whenever the finite-prior identity is established in the joint path
model, it yields the same optimal risk under iterated measurability. The
finite-prior envelopes need only be jointly measurable almost everywhere. -/
theorem iteratedMinimaxRisk_eq_targetwise_of_finite_priors
    (μ : Measure S) (D : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    {obs : S × X → I → A} {label : S × X → I → Y}
    (hNonempty : (achievable (μ.prod D) obs label).Nonempty)
    (hMeas : ∀ (m : ℕ) (t : Fin (m+1) → I) (π : Law (Fin (m+1))),
      AEStronglyMeasurable (value π (fun z i => obs z (t i)) (fun z i => label z (t i))) (μ.prod D))
    (hIdentity : targetwiseMinimaxAccuracy (μ.prod D) obs label =
      sInf (finitePriorValues (μ.prod D) obs label)) :
    iteratedMinimaxRisk μ D obs label = targetwiseMinimaxRisk (μ.prod D) obs label := by
  have hSub := achievable_subset_iterated μ D obs label
  have hBdd : BddAbove (iteratedAchievable μ D obs label) := by
    refine ⟨1,?_⟩
    rintro a ⟨K,hK,hAcc⟩
    let t := Classical.choice ‹Nonempty I›
    apply (hAcc t).trans
    apply (integral_unit_bounds μ _ (fun s => integral_unit_bounds D _ (fun x => ?_))).2
    letI := hK.1 (s,x) (obs (s,x) t)
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  unfold iteratedMinimaxRisk targetwiseMinimaxRisk
  congr 1
  refine le_antisymm ?_ (csSup_le_csSup hBdd hNonempty hSub)
  rw [hIdentity]
  apply le_csInf (finitePriorValues_nonempty (μ.prod D) obs label)
  rintro _ ⟨m,t,π,rfl⟩
  apply csSup_le (hNonempty.mono hSub)
  rintro a ⟨K,hK,hAcc⟩
  have h := (π.expect_const a).symm.le.trans (π.expect_mono (fun i => hAcc (t i)))
  exact h.trans (iterated_averagedAccuracy_le_integral_value μ D π (hMeas m t π)
    ⟨hK.1,fun i => hK.2 (t i)⟩)

/-- The same comparison in the case of directly measurable agreements. -/
theorem iteratedMinimaxRisk_eq_targetwise_of_agreement
    (μ : Measure S) (D : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    {obs : S × X → I → A} {label : S × X → I → Y}
    (hT : MeasurableAgreement obs) (hL : MeasurableAgreement label)
    (hIdentity : targetwiseMinimaxAccuracy (μ.prod D) obs label =
      sInf (finitePriorValues (μ.prod D) obs label)) :
    iteratedMinimaxRisk μ D obs label = targetwiseMinimaxRisk (μ.prod D) obs label :=
  iteratedMinimaxRisk_eq_targetwise_of_finite_priors μ D
    ⟨0,zero_achievable (μ.prod D) obs hL⟩
    (fun _ t π => (measurable_value π (fun i j => hT (t i) (t j))
      (fun i j => hL (t i) (t j))).aestronglyMeasurable) hIdentity

end LeanPapers.DirectSums.Risk.CountablySupported
