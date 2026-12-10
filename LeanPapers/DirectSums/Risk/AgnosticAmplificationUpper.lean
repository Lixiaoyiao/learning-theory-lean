import LeanPapers.DirectSums.Risk.AgnosticAmplificationDimensions
import LeanPapers.DirectSums.Risk.DSPower
import LeanPapers.DirectSums.Risk.MeasuredMulticlassAgnosticRate
import LeanPapers.DirectSums.Risk.CountableInfiniteDS

/-! Uniform upper bound for the agnostic amplification ratio in the
measurable model of Theorem 3.2. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The finite-menu and ordered-pool choices used by the log-free learner
for each positive finite DS dimension. -/
def AgnosticPACChoices (H : Set (X → Y)) : Prop :=
  ∀ d, DS.Exact H 1 d →
    HasMeasurableFiniteMenuTrace H ∧ HasMeasurableOrderedOneInclusion H d (menuCandidateSize (2*d))

theorem AgnosticPACChoices.of_countable [Countable X] [Countable Y] [Nonempty Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableEq Y]
    {H : Set (X → Y)} (hH : H.Nonempty) : AgnosticPACChoices H := by
  have hMeas : ∀ f ∈ H, Measurable f := fun f _ => measurable_of_countable f
  have hCore := hasCountableLossCore_of_countable H
  intro d hD
  exact ⟨hCore.hasMeasurableFiniteMenuTrace hMeas,
    exists_measurable_ordered_oneInclusion hH hMeas hCore hD.2⟩

theorem conceptPower_measurable {H : Set (X → Y)} (hH : ∀ h ∈ H, Measurable h)
    {r : ℕ} {f : (Fin r → X) → Fin r → Y} (hf : f ∈ conceptPower H r) : Measurable f := by
  obtain ⟨g,hg,rfl⟩ := hf
  exact measurable_pi_lambda _ fun i => (hH _ (hg i)).comp (measurable_pi_apply i)

theorem measuredAgnosticRisk_le_one_of_label {H : Set (X → Y)} (y : Y) (n : ℕ)
    (hb : BddBelow {b : ℝ | ∃ A : Learner X Y n, Measurable
      (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ b}) :
    measuredAgnosticRisk H n ≤ 1 :=
  csInf_le hb ⟨fun _ _ => y,measurable_const,constantLearner_measuredAgnosticExcess_le_one H n y⟩

private theorem sqrt_one_inv_sqrt (n : ℝ) :
    Real.sqrt (1/n) = 1/Real.sqrt n := by
  rw [Real.sqrt_div (by norm_num),Real.sqrt_one]

variable [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableEq Y]

theorem measuredAgnosticAmplification_upper {H : Set (X → Y)} {f g : X → Y}
    (hf : f ∈ H) (hg : g ∈ H) (hfg : f ≠ g) (hMeas : ∀ h ∈ H, Measurable h)
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hA : AgnosticPACChoices (conceptPower H r)) :
    measuredAgnosticRisk H n > 0 ∧
      measuredAgnosticRisk (conceptPower H r) n / measuredAgnosticRisk H n ≤
        max 8 (max (2*measuredAgnosticUpperConstant/(1/64)) 64) *
          min (r:ℝ) (Real.sqrt n) := by
  letI : MeasurableEq (Fin r → Y) := ⟨by
    have he : Set.diagonal (Fin r → Y) =
        ⋂ i : Fin r, {p : (Fin r → Y) × (Fin r → Y) | p.1 i = p.2 i} := by
      ext p
      simp only [Set.mem_diagonal_iff,Set.mem_iInter,Set.mem_setOf_eq,funext_iff]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)⟩
  let F := conceptPower H r
  let f' (x : Fin r → X) (i : Fin r) := f (x i)
  let g' (x : Fin r → X) (i : Fin r) := g (x i)
  have hf' : f' ∈ F := ⟨fun _ => f,fun _ => hf,rfl⟩
  have hg' : g' ∈ F := ⟨fun _ => g,fun _ => hg,rfl⟩
  have hne' : f' ≠ g' := by
    intro e
    apply hfg
    funext x
    exact congrFun (congrFun e (fun _ => x)) ⟨0,hr⟩
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnP : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrR : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hroot : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hnR
  have hmin : 1 ≤ min (r:ℝ) (Real.sqrt n) := le_min hrR hroot
  obtain ⟨x,_⟩ := Function.ne_iff.mp hne'
  have hUpP : measuredAgnosticRisk F n ≤ 1 := by
    apply measuredAgnosticRisk_le_one_of_label (f' x)
    refine ⟨0,?_⟩
    rintro u ⟨A,_,hU⟩
    have hpt := hU (Measure.dirac (x, f' x)) (by infer_instance)
    refine le_trans ?_ hpt
    unfold measuredAgnosticExcess
    apply sub_nonneg.mpr
    have hzero : sInf ((fun h : (Fin r → X) → Fin r → Y =>
        ∫ z, error (h z.1) z.2 ∂Measure.dirac (x,f' x)) '' F) ≤ 0 := by
      apply csInf_le
      · refine ⟨0,?_⟩
        rintro v ⟨h,_,rfl⟩
        exact integral_nonneg (fun z => error_nonneg _ _)
      · refine ⟨f',hf',?_⟩
        change (∫ z, error (f' z.1) z.2 ∂Measure.dirac (x,f' x)) = 0
        rw [integral_dirac]
        simp [error]
    exact hzero.trans (integral_nonneg (fun z => error_nonneg _ _))
  by_cases hBound : ∃ d, DS.AtMost H 1 d
  · obtain ⟨d,hd⟩ := hBound
    obtain ⟨d',_,hD⟩ := DS.exists_exact_of_atMost ⟨f,hf⟩ hd
    obtain ⟨v,_,hv⟩ := exists_exact_natarajan_of_le ⟨f,hf⟩
      (fun m x hx => hD.2 m hx.hasDim)
    obtain ⟨dp,hdp,hDP⟩ := conceptPower_exists_exactDS ⟨f,hf⟩ hD.2 r
    obtain ⟨vp,hvp,hVP⟩ := exists_exact_natarajan_of_le ⟨f',hf'⟩
      (fun _ _ hx => conceptPower_natarajanAtMost hv.2 hx)
    have hBase := measuredAgnosticRisk_logFree_lower_of_singletons hD hv hf hg hfg hn
    have hvpos : 1 ≤ v := by
      obtain ⟨_,x,hvOne⟩ := singlePoint_witnesses_of_ne hf hg hfg
      exact hv.2 1 x hvOne
    have hFloor : (1/64 : ℝ)/Real.sqrt n ≤ measuredAgnosticRisk H n := by
      refine le_trans ?_ hBase
      rw [div_eq_mul_one_div,← sqrt_one_inv_sqrt (n:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_min
      · exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using (div_le_one hnP).mpr hnR)
      · exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast hvpos) hnP.le)).trans
          (le_add_of_nonneg_left (by positivity))
    have hPos := (div_pos (by norm_num : (0:ℝ) < 1/64) (Real.sqrt_pos.2 hnP)).trans_le hFloor
    have ⟨hTrace,hOne⟩ := hA dp hDP
    have hE := (measuredAgnosticRisk_logFree_two_sided_of_measurableChoices
      (fun _ h => conceptPower_measurable hMeas h) hTrace hDP hVP hOne hf' hg' hne' hn).2
    have hConst : 0 ≤ measuredAgnosticUpperConstant := by
      unfold measuredAgnosticUpperConstant finiteAgnosticUpperConstant
      positivity
    refine ⟨hPos,(agnosticAmplification_upper_of_estimates hnP hrR (by norm_num) hConst
      (by exact_mod_cast hdp) (by exact_mod_cast hvp) hBase hFloor hE hUpP).trans ?_⟩
    have hCoef : max (2*measuredAgnosticUpperConstant/(1/64)) (1/(1/64:ℝ)) ≤
        max 8 (max (2*measuredAgnosticUpperConstant/(1/64)) 64) := by
      rw [show (1/(1/64:ℝ)) = 64 by norm_num]
      exact le_max_right _ _
    exact mul_le_mul_of_nonneg_right hCoef (by positivity)
  · simp only [DS.AtMost] at hBound
    push Not at hBound
    have hinf (k : ℕ) : DS.HasDim H 1 k := by
      obtain ⟨m,hm,h⟩ := hBound k
      exact hm.lowerLength (le_of_lt h)
    have hLower := (measuredAgnosticRisk_infiniteDS hn hinf).1
    have hPos : 0 < measuredAgnosticRisk H n := (by norm_num : (0:ℝ) < 1/8).trans_le hLower
    refine ⟨hPos,?_⟩
    calc
      _ ≤ 8 := (div_le_iff₀ hPos).mpr (hUpP.trans (by linarith))
      _ ≤ _ := by
        have h := le_max_left (8:ℝ) (max (2*measuredAgnosticUpperConstant/(1/64)) 64)
        calc
          8 = 8*1 := by ring
          _ ≤ _ := mul_le_mul h hmin zero_le_one ((by norm_num : (0:ℝ) ≤ 8).trans h)

end LeanPapers.DirectSums.Risk
