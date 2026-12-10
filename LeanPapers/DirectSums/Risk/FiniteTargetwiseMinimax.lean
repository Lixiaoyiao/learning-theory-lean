import LeanPapers.DirectSums.Risk.TargetwiseMinimaxTensorization
import LeanPapers.DirectSums.Risk.FiniteMinimax

/-! Finite-target minimax on general measurable input paths. -/

open Set MeasureTheory
open scoped ENNReal Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk.FinitePrior

variable {Z Θ O Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [MeasurableSingletonClass Y] in
private theorem convex_accuracyVectors {μ : Measure Z} [IsProbabilityMeasure μ]
    (obs : Z → Θ → O) (label : Z → Θ → Y) :
    Convex ℝ (Set.range (fun K : {K : Z → O → Measure Y // Admissible μ obs label K} =>
      targetAccuracy μ obs label K.val)) := by
  rw [convex_iff_add_mem]
  rintro _ ⟨K,rfl⟩ _ ⟨L,rfl⟩ a b ha hb hab
  let M (z : Z) (o : O) := ENNReal.ofReal a • K.val z o + ENNReal.ofReal b • L.val z o
  have hProb (z o) : IsProbabilityMeasure (M z o) := by
    letI := K.property.1 z o
    letI := L.property.1 z o
    constructor
    simp only [M,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,
      ← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]
  have hRow (t : Θ) (z) : (M z (obs z t)).real {label z t} =
      a*(K.val z (obs z t)).real {label z t}+b*(L.val z (obs z t)).real {label z t} := by
    letI := K.property.1 z (obs z t)
    letI := L.property.1 z (obs z t)
    dsimp only [M]
    have haFin : (ENNReal.ofReal a • K.val z (obs z t)) {label z t} ≠ ⊤ := by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hbFin : (ENNReal.ofReal b • L.val z (obs z t)) {label z t} ≠ ⊤ := by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [measureReal_add_apply haFin hbFin,measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  have hM : Admissible μ obs label M := by
    refine ⟨hProb,fun t => ?_⟩
    simp only [hRow]
    exact ((K.property.2 t).const_mul a).add ((L.property.2 t).const_mul b)
  refine ⟨⟨M,hM⟩,?_⟩
  funext t
  have hInt (S : {K : Z → O → Measure Y // Admissible μ obs label K}) :
      Integrable (fun z => (S.val z (obs z t)).real {label z t}) μ :=
    integrable_unit_bounded (S.property.2 t) (fun z => by
      letI := S.property.1 z (obs z t)
      exact ⟨measureReal_nonneg,measureReal_le_one⟩)
  change (∫ z, (M z (obs z t)).real {label z t} ∂μ) =
    a*targetAccuracy μ obs label K.val t+b*targetAccuracy μ obs label L.val t
  dsimp only [targetAccuracy]
  simp_rw [hRow]
  rw [integral_add ((hInt K).const_mul a) ((hInt L).const_mul b),integral_const_mul,integral_const_mul]

/-- Finite target minimax holds in the measurable targetwise model under
pairwise equality-event measurability, for arbitrary input path spaces. -/
theorem finite_targetwise_minimax_identity [Fintype Θ] [Nonempty Θ] (μ : Measure Z)
    [IsProbabilityMeasure μ] {obs : Z → Θ → O} {label : Z → Θ → Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label) :
    targetwiseMinimaxAccuracy μ obs label =
      sInf (Set.range (fun π : Law Θ => ∫ z, value π obs label z ∂μ)) := by
  let t₀ := Classical.choice ‹Nonempty Θ›
  let π₀ := Law.point t₀
  let opt (π : Law Θ) := ∫ z, value π obs label z ∂μ
  let R : Set (Θ → ℝ) := Set.range (fun K : {K // Admissible μ obs label K} =>
    targetAccuracy μ obs label K.val)
  have hK₀ := (finite_prior_measured_accuracy_attained (μ := μ) π₀ hObs hLabel).1
  have hR : R.Nonempty := ⟨_,⟨⟨_,hK₀⟩,rfl⟩⟩
  have hZero : 0 ∈ achievable μ obs label :=
    ⟨_,hK₀,fun _ => integral_nonneg (fun _ => measureReal_nonneg)⟩
  have hOpt : BddBelow (Set.range opt) := by
    refine ⟨0,?_⟩
    rintro _ ⟨π,rfl⟩
    exact integral_nonneg (fun z => (value_nonneg_le_one π obs label z).1)
  apply le_antisymm
  · apply le_csInf ⟨_,mem_range_self π₀⟩
    rintro _ ⟨π,rfl⟩
    apply csSup_le ⟨0,hZero⟩
    rintro a ⟨K,hK,hA⟩
    have ht : a ≤ averagedAccuracy μ π obs label K :=
      (π.expect_const a).symm ▸ π.expect_mono hA
    exact ht.trans (averagedAccuracy_le_integral_value π hObs hLabel hK)
  · by_contra! h
    obtain ⟨t,ht,ht'⟩ := exists_between h
    have hDis : Disjoint {x : Θ → ℝ | ∀ θ, t < x θ} R := by
      apply Set.disjoint_left.mpr
      rintro _ hx ⟨K,rfl⟩
      have he : t ∈ achievable μ obs label := ⟨K.val,K.property,fun i => (hx i).le⟩
      exact (not_lt_of_ge (le_csSup (achievable_bdd μ obs label) he)) ht
    obtain ⟨π,hπ⟩ := exists_prior_expect_le_of_convex_disjoint R (convex_accuracyVectors obs label) hR t hDis
    obtain ⟨hK,hAcc⟩ := finite_prior_measured_accuracy_attained (μ := μ) π hObs hLabel
    have hu : opt π ≤ t := by
      change (∫ z, value π obs label z ∂μ) ≤ t
      rw [← hAcc]
      exact hπ _ ⟨⟨_,hK⟩,rfl⟩
    exact (not_le_of_gt ht') ((csInf_le hOpt (mem_range_self π)).trans hu)

/-- The all-finite-prior formulation of finite-target minimax, allowing
duplicate targets in the finite-prior parametrization. -/
theorem finite_targetwise_minimax_eq_finitePriors [Fintype Θ] [Nonempty Θ] (μ : Measure Z)
    [IsProbabilityMeasure μ] {obs : Z → Θ → O} {label : Z → Θ → Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label) :
    targetwiseMinimaxAccuracy μ obs label = sInf (finitePriorValues μ obs label) := by
  apply le_antisymm (targetwiseMinimaxAccuracy_le_sInf_finitePriorValues μ hObs hLabel)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card Θ ≠ 0)
  let e : Fin (m+1) ≃ Θ := (Fintype.equivFinOfCardEq hm).symm
  let o (z : Z) (i : Fin (m+1)) := obs z (e i)
  let y (z : Z) (i : Fin (m+1)) := label z (e i)
  have hAch : achievable μ obs label = achievable μ o y := by
    ext a
    constructor
    · rintro ⟨K,hK,hAcc⟩
      exact ⟨K,⟨hK.1,fun i => hK.2 (e i)⟩,fun i => hAcc (e i)⟩
    · rintro ⟨K,hK,hAcc⟩
      have hs (i : Θ) : e (e.symm i) = i := e.apply_symm_apply i
      refine ⟨K,⟨hK.1,fun i => ?_⟩,fun i => ?_⟩
      · simpa only [o,y,hs] using hK.2 (e.symm i)
      · simpa only [targetAccuracy,o,y,hs] using hAcc (e.symm i)
  rw [show targetwiseMinimaxAccuracy μ obs label = targetwiseMinimaxAccuracy μ o y from
    congrArg sSup hAch,finite_targetwise_minimax_identity μ (fun i j => hObs (e i) (e j))
      (fun i j => hLabel (e i) (e j))]
  apply le_csInf ⟨_,mem_range_self (Law.point (0 : Fin (m+1)))⟩
  rintro _ ⟨π,rfl⟩
  exact csInf_le (finitePriorValues_bddBelow μ obs label) ⟨m,e,π,rfl⟩

theorem finite_targetwiseMinimaxRisk_power [Fintype Θ] [Nonempty Θ] (r : ℕ) (μ : Measure Z)
    [IsProbabilityMeasure μ] {obs : Z → Θ → O} {label : Z → Θ → Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label) :
    targetwiseMinimaxRisk (Measure.pi (fun _ : Fin r => μ)) (productPath r obs) (productPath r label) =
      1-(1-targetwiseMinimaxRisk μ obs label)^r :=
  targetwiseMinimaxRisk_power_of_finite_prior_identity r μ hObs hLabel
    (finite_targetwise_minimax_eq_finitePriors μ hObs hLabel)

end LeanPapers.DirectSums.Risk.FinitePrior
