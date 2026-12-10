import LeanPapers.DirectSums.Risk.IteratedPriorProduct
import LeanPapers.DirectSums.Risk.IteratedDeterministicTransport
import LeanPapers.DirectSums.Risk.StandardBorelDirectSumAllLabels

/-! A.4's deterministic comparison in the targetwise completed,
test-first iid model. -/

open Set MeasureTheory
open scoped Cardinal Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

open FinitePrior CountablySupported

section Iid

variable {I X Y : Type*} [Nonempty I] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]

private def joinTrainingTest (W : Type*) [MeasurableSpace W] (n : ℕ) :
    ((Fin n → W) × W) ≃ᵐ (Fin (n+1) → W) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => W) 0).trans MeasurableEquiv.prodComm).symm

private theorem joinTrainingTest_preserving (D : Measure X) [IsProbabilityMeasure D] (n : ℕ) :
    MeasurePreserving (joinTrainingTest X n) ((Measure.pi (fun _ : Fin n => D)).prod D)
      (Measure.pi (fun _ : Fin (n+1) => D)) := by
  let σ := Measure.pi (fun _ : Fin n => D)
  have h₀ : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0)
      (Measure.pi (fun _ : Fin (n+1) => D)) (D.prod σ) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => D) 0
  have hSwap : MeasurePreserving (Prod.swap : X × (Fin n → X) → (Fin n → X) × X)
      (D.prod σ) (σ.prod D) := Measure.measurePreserving_swap
  exact (hSwap.comp h₀).symm

private theorem joinTrainingTest_succ {W : Type*} [MeasurableSpace W] {n : ℕ}
    (z : (Fin n → W) × W) (j : Fin n) : joinTrainingTest W n z j.succ = z.1 j := by
  change Fin.insertNth (α := fun _ : Fin (n+1) => W) 0 z.2 z.1 j.succ = z.1 j
  rw [Fin.insertNth_zero',Fin.cons_succ]

private theorem joinTrainingTest_zero {W : Type*} [MeasurableSpace W] {n : ℕ}
    (z : (Fin n → W) × W) : joinTrainingTest W n z 0 = z.2 := by
  change Fin.insertNth (α := fun _ : Fin (n+1) => W) 0 z.2 z.1 0 = z.2
  rw [Fin.insertNth_apply_same]

private theorem one_sub_unit_pow_ge (r : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    (1/2:ℝ)*min 1 ((r:ℝ)*a) ≤ 1-(1-a)^r := by
  have hNon : 0 ≤ (1-a)^r := pow_nonneg (sub_nonneg.mpr ha₁) _
  have hBa : 1+(r:ℝ)*a ≤ (1+a)^r := one_add_mul_le_pow (show (-2:ℝ) ≤ a by linarith) r
  have hprod : (1-a)^r*(1+(r:ℝ)*a) ≤ 1 := by
    calc
      _ ≤ (1-a)^r*(1+a)^r := mul_le_mul_of_nonneg_left hBa hNon
      _ ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr ha₁) (by linarith)) (by nlinarith [sq_nonneg a])
  have hPos : 0 < 1+(r:ℝ)*a := by positivity
  have hRat : (1-a)^r ≤ 1/(1+(r:ℝ)*a) := (le_div_iff₀ hPos).mpr hprod
  have hLower : (1/2:ℝ)*min 1 ((r:ℝ)*a) ≤ 1-1/(1+(r:ℝ)*a) := by
    have hEq : 1-1/(1+(r:ℝ)*a) = ((r:ℝ)*a)/(1+(r:ℝ)*a) := by field_simp; ring
    rw [hEq,le_div_iff₀ hPos]
    by_cases h : (r:ℝ)*a ≤ 1
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg r) ha) (sub_nonneg.mpr h)]
    · rw [min_eq_left (le_of_not_ge h)]
      linarith
  linarith

/-- The deterministic iid direct-sum comparison in the iterated model
follows from single-task finite-prior minimax and deterministic rounding.
Both rules and their product integrate test loss before training loss. -/
theorem iid_iterated_deterministic_directSum_of_finite_prior_identity (h : I → X → Y)
    (hEq : ∀ t u, MeasurableSet {x | h t x = h u x})
    (D : Measure X) [IsProbabilityMeasure D] (n r : ℕ)
    (hPrior : targetwiseMinimaxAccuracy (Measure.pi (fun _ : Fin (n+1) => D))
      (trainingPath h) (testPath h) = sInf (finitePriorValues
        (Measure.pi (fun _ : Fin (n+1) => D)) (trainingPath h) (testPath h)))
    (hRound : deterministicTargetwiseRisk (Measure.pi (fun _ : Fin (n+1) => D))
      (trainingPath h) (testPath h) ≤
        2*targetwiseMinimaxRisk (Measure.pi (fun _ : Fin (n+1) => D)) (trainingPath h) (testPath h)) :
    let P := Measure.pi (fun _ : Fin r => D)
    let e := deterministicIteratedRisk (Measure.pi (fun _ : Fin n => D)) D
      (splitTraining h) (splitTest h)
    let eᵣ := deterministicIteratedRisk (Measure.pi (fun _ : Fin n => P)) P
      (splitTraining (productConcept r h)) (splitTest (productConcept r h))
    (1/4:ℝ)*min 1 ((r:ℝ)*e) ≤ eᵣ ∧ eᵣ ≤ min 1 ((r:ℝ)*e) := by
  let P := Measure.pi (fun _ : Fin r => D)
  let σ := Measure.pi (fun _ : Fin n => D)
  let σ' := Measure.pi (fun _ : Fin n => P)
  let μ := Measure.pi (fun _ : Fin (n+1) => D)
  let e := deterministicIteratedRisk σ D (splitTraining h) (splitTest h)
  let eᵣ := deterministicIteratedRisk σ' P (splitTraining (productConcept r h)) (splitTest (productConcept r h))
  let a := targetwiseMinimaxRisk μ (trainingPath h) (testPath h)
  let b : (Fin n → Fin r → Y) ≃ (Fin r → Fin n → Y) := transposePaths.toEquiv
  have hSplitL : MeasurableAgreement (splitTest (n := n) h) := fun t u => (hEq t u).preimage measurable_snd
  obtain ⟨hO,hL⟩ := iid_measurable_agreement (n := n) h hEq
  have hUpper : eᵣ ≤ min 1 ((r:ℝ)*e) := by
    let eS : (Fin n → Fin r → X) ≃ᵐ (Fin r → Fin n → X) := transposePaths
    have hT : eᵣ = deterministicIteratedRisk (Measure.pi (fun _ : Fin r => σ)) P
        (splitProductPath r (splitTraining h)) (splitProductPath r (splitTest h)) :=
      deterministicIteratedRisk_reindex eS (MeasurableEquiv.refl _) b
        (measurePreserving_transpose_iid D) (MeasurePreserving.id P)
        (splitProductPath r (splitTraining h)) (splitProductPath r (splitTest h))
    exact hT.le.trans (deterministicIteratedRisk_product_le r σ D (splitTraining h) hSplitL)
  refine ⟨?_,hUpper⟩
  have hE : e ≤ 2*a := by
    let e₁ := joinTrainingTest X n
    have ht : (fun z t => trainingPath h (e₁ z) t) = splitTraining h := by
      funext z t j
      exact congrArg (h t) (joinTrainingTest_succ z j)
    have hp : (fun z t => testPath h (e₁ z) t) = splitTest h := by
      funext z t
      exact congrArg (h t) (joinTrainingTest_zero z)
    have hT := deterministicTargetwiseRisk_reindex e₁ (Equiv.refl (Fin n → Y))
      (joinTrainingTest_preserving D n) (trainingPath h) (testPath h)
    rw [Equiv.refl_symm] at hT
    simp only [Equiv.refl_apply,ht,hp] at hT
    exact (deterministicIteratedRisk_le_joint σ D (splitTraining h) hSplitL).trans (hT.le.trans hRound)
  have hLower : 1-(1-a)^r ≤ eᵣ := by
    let e₂ : ((Fin n → Fin r → X) × (Fin r → X)) ≃ᵐ (Fin r → Fin (n+1) → X) :=
      (joinTrainingTest (Fin r → X) n).trans transposePaths
    have hEP : MeasurePreserving e₂ (σ'.prod P) (Measure.pi (fun _ : Fin r => μ)) :=
      (measurePreserving_transpose_iid D).comp (joinTrainingTest_preserving P n)
    have ht : (fun z t => b.symm (productPath r (trainingPath h) (e₂ z) t)) =
        splitTraining (productConcept r h) := by
      funext z t j i
      change h (t i) (joinTrainingTest (Fin r → X) n z j.succ i) = h (t i) (z.1 j i)
      rw [joinTrainingTest_succ]
    have hp : (fun z t => productPath r (testPath h) (e₂ z) t) = splitTest (productConcept r h) := by
      funext z t i
      change h (t i) (joinTrainingTest (Fin r → X) n z 0 i) = h (t i) (z.2 i)
      rw [joinTrainingTest_zero]
    have hLP : MeasurableAgreement (splitTest (n := n) (productConcept r h)) := by
      rw [← hp]
      exact fun t u => (productAgreement r hL t u).preimage e₂.measurable
    have hR := iterated_productRisk_lower_of_finite_prior_identity r μ σ' P e₂ b hEP hO hL hPrior
    rw [ht,hp] at hR
    exact hR.trans (iteratedMinimaxRisk_le_deterministicIterated σ' P (splitTraining (productConcept r h)) hLP)
  have ha : 0 ≤ a := by
    have h₁ : targetwiseMinimaxAccuracy μ (trainingPath h) (testPath h) ≤ 1 := by
      apply csSup_le ⟨0,zero_achievable μ _ hL⟩
      rintro c ⟨K,hK,hAcc⟩
      let t : I := Classical.choice inferInstance
      exact (hAcc t).trans (targetAccuracy_le_one μ hK t)
    exact sub_nonneg.mpr h₁
  have ha₁ : a ≤ 1 := (targetwiseMinimaxRisk_le_deterministic μ _ hL).trans
    (deterministicTargetwiseRisk_nonneg_le_one μ _ hL).2
  have hMul : (r:ℝ)*e ≤ 2*((r:ℝ)*a) := by
    have hh := mul_le_mul_of_nonneg_left hE (show 0 ≤ (r:ℝ) by positivity)
    nlinarith
  have hMin : min 1 ((r:ℝ)*e) ≤ 2*min 1 ((r:ℝ)*a) := by
    by_cases hh : (r:ℝ)*a ≤ 1
    · rw [min_eq_right hh]
      exact (min_le_right _ _).trans hMul
    · rw [min_eq_left (le_of_not_ge hh)]
      exact (min_le_left _ _).trans (by norm_num)
  have hPow := one_sub_unit_pow_ge r ha ha₁
  exact (by linarith : (1/4:ℝ)*min 1 ((r:ℝ)*e) ≤ 1-(1-a)^r).trans hLower

end Iid

/-- The test-first deterministic comparison for countable labels is a
theorem of ZFC and permits arbitrary independently drawn inputs. -/
theorem iid_iterated_deterministic_directSum_countable_labels {I X Y : Type*}
    [Nonempty I] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    (h : I → X → Y) (hM : ∀ i, Measurable (h i)) (default : Y)
    (D : Measure X) [IsProbabilityMeasure D] (n r : ℕ) :
    let P := Measure.pi (fun _ : Fin r => D)
    let e := deterministicIteratedRisk (Measure.pi (fun _ : Fin n => D)) D
      (splitTraining h) (splitTest h)
    let eᵣ := deterministicIteratedRisk (Measure.pi (fun _ : Fin n => P)) P
      (splitTraining (productConcept r h)) (splitTest (productConcept r h))
    (1/4:ℝ)*min 1 ((r:ℝ)*e) ≤ eᵣ ∧ eᵣ ≤ min 1 ((r:ℝ)*e) := by
  letI : Nonempty Y := ⟨default⟩
  let μ := Measure.pi (fun _ : Fin (n+1) => D)
  have hEq (i j : I) := measurableSet_eq_fun (hM i) (hM j)
  obtain ⟨_,hL⟩ := iid_measurable_agreement (n := n) h hEq
  have hPrior := (iid_targetwiseMinimax_of_countably_supported_labels D n h hM
    (fun _ => ⟨univ,Set.to_countable _,ae_of_all _ (fun _ => mem_univ _)⟩)).1
  apply iid_iterated_deterministic_directSum_of_finite_prior_identity h hEq D n r hPrior
  have hOne : targetwiseMinimaxAccuracy μ (trainingPath h) (testPath h) ≤ 1 := by
    apply csSup_le ⟨0,zero_achievable μ _ hL⟩
    rintro a ⟨K,hK,hA⟩
    let t : I := Classical.choice inferInstance
    exact (hA t).trans (targetAccuracy_le_one μ hK t)
  apply deterministicTargetwiseRisk_le_twice_of_rounding μ _ hL
  intro a ha hAv
  obtain ⟨d,hD⟩ := iid_exists_targetwise_majority_countable_labels D n h hM default (hAv.trans_eq hPrior)
  exact deterministicAchievable_of_error_bound μ _ _ (fun z o => d o z)
    ha (hAv.le.trans hOne) (fun i => (hD i).1) (fun i => (hD i).2)

universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]

/-- The positive CH implication of Theorem A.4 in the targetwise completed
test-first model, with both countable and uncountable standard Borel labels. -/
theorem iid_iterated_deterministic_directSum_of_CH
    {H : Set {h : X → Y // Measurable h}} [Nonempty (BorelConcept H)] [Nonempty Y]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁)
    (D : Measure X) [IsProbabilityMeasure D] (n r : ℕ) :
    let h (f : BorelConcept H) := f.val.val
    let P := Measure.pi (fun _ : Fin r => D)
    let e := deterministicIteratedRisk (Measure.pi (fun _ : Fin n => D)) D
      (splitTraining h) (splitTest h)
    let eᵣ := deterministicIteratedRisk (Measure.pi (fun _ : Fin n => P)) P
      (splitTraining (productConcept r h)) (splitTest (productConcept r h))
    (1/4:ℝ)*min 1 ((r:ℝ)*e) ≤ eᵣ ∧ eᵣ ≤ min 1 ((r:ℝ)*e) := by
  by_cases hY : Countable Y
  · letI := hY
    exact iid_iterated_deterministic_directSum_countable_labels (fun f : BorelConcept H => f.val.val)
      (fun f => f.val.property) (Classical.choice ‹Nonempty Y›) D n r
  · exact iid_iterated_deterministic_directSum_of_finite_prior_identity (fun f : BorelConcept H => f.val.val)
      measurableSet_borelConcept_eq D n r
      (iid_targetwiseMinimax_of_CH_uncountable_labels (H := H) hCH hY D n)
      (iid_deterministicTargetwiseRisk_le_twice_of_CH_uncountable_labels (H := H) hCH hY D n)

end LeanPapers.DirectSums.Risk
