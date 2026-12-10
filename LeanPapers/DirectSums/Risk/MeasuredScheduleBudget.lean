import LeanPapers.DirectSums.Risk.MeasuredLearnerTrim
import LeanPapers.DirectSums.Risk.CountableLogFreeLower

/-! Calibrate the measured three-block learner within an arbitrary positive
sample size. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

def measuredAgnosticUpperConstant : ℝ := 2*finiteAgnosticUpperConstant

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

set_option maxHeartbeats 900000 in
/-- Choose a dyadic menu schedule and trim the unused coordinates. Doubling
the candidate sample size costs at most a factor two in the final envelope. -/
theorem exists_measurable_logFree_agnosticUpper_of_schedule {H : Set (X → Y)}
    (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f) {d v N : ℕ}
    (hd : 0 < d) (hv : 0 < v) (hN : 0 < N)
    (hSchedule : ∀ n : ℕ, v < n+1 → ∀ J reserve : ℕ,
      ∃ A : Learner X Y ((reserve+1)+(menuScheduleSize (2*d) J+n)),
        Measurable (fun q : LabeledSample X Y ((reserve+1)+(menuScheduleSize (2*d) J+n)) × X => A q.1 q.2) ∧
        ∀ μ : Measure (X×Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤
          (poolGameRegretConstant+finiteMenuMomentConstant)*Real.sqrt ((v : ℝ)/((n : ℝ)+1)) +
            5*(1/2:ℝ)^J + 2/((reserve : ℝ)+1)) :
    ∃ A : Learner X Y N, Measurable (fun q : LabeledSample X Y N × X => A q.1 q.2) ∧
      ∀ μ : Measure (X×Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤
        measuredAgnosticUpperConstant*agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
  let d' := 2*d
  let t := (N-1)/3
  let m := (t : ℝ)+1
  let γ := Real.sqrt ((v : ℝ)/m)
  let D := (d' : ℝ)/(N : ℝ)
  let S := Real.sqrt ((v : ℝ)/(N : ℝ))
  let K := finiteAgnosticUpperConstant
  let C := |poolGameRegretConstant+finiteMenuMomentConstant|
  have hd' : 0 < d' := by unfold d'; omega
  have hK : 4 ≤ K := by unfold K finiteAgnosticUpperConstant; linarith [abs_nonneg (poolGameRegretConstant+finiteMenuMomentConstant)]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hv' : 1 ≤ (v : ℝ) := by exact_mod_cast hv
  have hd₁ : 1 ≤ (d' : ℝ) := by exact_mod_cast hd'
  have hm : 0 < m := by unfold m; positivity
  have hD₀ : 0 ≤ D := by unfold D; positivity
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hTrivial (hsmall : (1/4 : ℝ) ≤ S) :
      ∃ A : Learner X Y N, Measurable (fun q : LabeledSample X Y N × X => A q.1 q.2) ∧
        ∀ μ : Measure (X×Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ K*min 1 (D+S) := by
    obtain ⟨f,hf⟩ := hH
    refine ⟨fun _ => f,(hMeas f hf).comp measurable_snd,fun μ hμ => ?_⟩
    letI := hμ
    refine (measuredAgnosticExcess_le_one H μ _).trans ?_
    have hmin : (1/4 : ℝ) ≤ min 1 (D+S) := le_min (by norm_num) (by linarith)
    exact (show (1 : ℝ) = 4*(1/4 : ℝ) by norm_num).le.trans
      (mul_le_mul hK hmin (by norm_num) (by linarith))
  have hMain : ∃ A : Learner X Y N, Measurable (fun q : LabeledSample X Y N × X => A q.1 q.2) ∧
      ∀ μ : Measure (X×Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ K*min 1 (D+S) := by
    by_cases ht : 0 < t
    · have hbudget : N ≤ 6*t := by unfold t at ht ⊢; omega
      have hbudget' : (N : ℝ) ≤ 6*(t : ℝ) := by exact_mod_cast hbudget
      have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
      by_cases hvn : v < t+1
      · obtain ⟨J,hJ,hMax⟩ := exists_menuSchedule_le_budget hd' t
        obtain ⟨B,hB,hBnd⟩ := hSchedule t hvn J t
        have hsplit : (t+1)+(menuScheduleSize d' J+t) ≤ N := by unfold t at hJ ⊢; omega
        refine ⟨trimLearner hsplit B,measurable_trimLearner hsplit hB,fun μ hμ => ?_⟩
        letI := hμ
        rw [measuredAgnosticExcess_trimLearner hsplit H μ hB]
        have hO := menuSchedule_omission_le_of_budget hd' ht hMax
        have hO' : 5*(1/2 : ℝ)^J ≤ 491520*D := by
          apply hO.trans
          unfold menuCandidateSize D
          push_cast
          rw [← mul_div_assoc, div_le_div_iff₀ ht' hN']
          nlinarith only [mul_le_mul_of_nonneg_left hbudget' (show 0 ≤ (d' : ℝ) by positivity)]
        have hG : γ ≤ 3*S := by
          have harg : (v : ℝ)/m ≤ 9*((v : ℝ)/(N : ℝ)) := by
            rw [← mul_div_assoc, div_le_div_iff₀ hm hN']
            have hle : (N : ℝ) ≤ 9*m := by unfold m; linarith
            nlinarith only [hle,mul_le_mul_of_nonneg_right hle (show 0 ≤ (v : ℝ) by positivity)]
          have he := Real.sqrt_le_sqrt harg
          rw [Real.sqrt_mul (by norm_num : 0 ≤ (9 : ℝ)), show Real.sqrt 9 = 3 by
            rw [show (9 : ℝ)=3^2 by norm_num,Real.sqrt_sq (by norm_num)]] at he
          exact he
        have hR : 2/m ≤ 12*D := by
          unfold D
          rw [← mul_div_assoc,div_le_div_iff₀ hm hN']
          have hl : (N : ℝ) ≤ 6*m := by unfold m; linarith
          nlinarith only [hl,mul_le_mul_of_nonneg_right hd₁ hm.le]
        have hB' : measuredAgnosticExcess H μ B ≤
            (poolGameRegretConstant+finiteMenuMomentConstant)*γ + 5*(1/2 : ℝ)^J + 2/m := hBnd μ hμ
        have hCG : (poolGameRegretConstant+finiteMenuMomentConstant)*γ ≤ C*(3*S) :=
          mul_le_mul (le_abs_self _) hG (Real.sqrt_nonneg _) (abs_nonneg _)
        by_cases hS : D+S ≤ 1
        · rw [min_eq_right hS]
          have hKD : 491532*D ≤ K*D := mul_le_mul_of_nonneg_right
            (by unfold K finiteAgnosticUpperConstant; linarith [abs_nonneg (poolGameRegretConstant+finiteMenuMomentConstant)]) hD₀
          have hKS : C*(3*S) ≤ K*S := by
            rw [← mul_assoc,mul_comm C 3]
            apply mul_le_mul_of_nonneg_right _ hS₀
            unfold K finiteAgnosticUpperConstant C
            linarith
          linarith only [hB',hO',hR,hCG,hKD,hKS]
        · rw [min_eq_left (le_of_not_ge hS),mul_one]
          exact (measuredAgnosticExcess_le_one H μ B).trans (by linarith)
      · apply hTrivial
        apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
        apply (le_div_iff₀ hN').mpr
        have hle : (t : ℝ)+1 ≤ v := by exact_mod_cast (le_of_not_gt hvn)
        linarith
    · apply hTrivial
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      apply (le_div_iff₀ hN').mpr
      have hsmall : N ≤ 3 := by unfold t at ht; omega
      have hsmall' : (N : ℝ) ≤ 3 := by exact_mod_cast hsmall
      linarith
  obtain ⟨A,hA,hBound⟩ := hMain
  refine ⟨A,hA,fun μ hμ => (hBound μ hμ).trans ?_⟩
  let D₀ := (d : ℝ)/(N : ℝ)
  have hD : D = 2*D₀ := by unfold D D₀ d'; push_cast; ring
  change K*min 1 (D+S) ≤ (2*K)*min 1 (D₀+S)
  rw [hD,mul_comm (2:ℝ) K,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  by_cases hs : D₀+S ≤ 1
  · rw [min_eq_right hs]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge hs)]
    exact (min_le_left _ _).trans (by norm_num)

/-- The original lower bound and a measured schedule with the stated
moment bounds give the two-sided measured minimax rate. -/
theorem measuredAgnosticRisk_logFree_two_sided_of_schedule
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {H : Set (X → Y)} (hMeas : ∀ f ∈ H, Measurable f) {d v N : ℕ}
    (hd : 0 < d) (hv : 0 < v) (hN : 0 < N) (hD : DS.Exact H 1 d) (hNar : HasNatarajanDim H v)
    {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g)
    (hSchedule : ∀ n : ℕ, v < n+1 → ∀ J reserve : ℕ,
      ∃ A : Learner X Y ((reserve+1)+(menuScheduleSize (2*d) J+n)),
        Measurable (fun q : LabeledSample X Y ((reserve+1)+(menuScheduleSize (2*d) J+n)) × X => A q.1 q.2) ∧
        ∀ μ : Measure (X×Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤
          (poolGameRegretConstant+finiteMenuMomentConstant)*Real.sqrt ((v : ℝ)/((n : ℝ)+1)) +
            5*(1/2:ℝ)^J + 2/((reserve : ℝ)+1)) :
    (1/64:ℝ)*agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) ≤ measuredAgnosticRisk H N ∧
      measuredAgnosticRisk H N ≤ measuredAgnosticUpperConstant*agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
  have hLow := measuredAgnosticRisk_logFree_lower_of_singletons hD hNar hf hg hne hN
  refine ⟨hLow,?_⟩
  have hUp := exists_measurable_logFree_agnosticUpper_of_schedule ⟨f,hf⟩ hMeas hd hv hN hSchedule
  let S := {r : ℝ | ∃ A : Learner X Y N, Measurable (fun q : LabeledSample X Y N × X => A q.1 q.2) ∧
    ∀ μ : Measure (X×Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ r}
  have hB : BddBelow S := by
    by_contra hb
    change _ ≤ sInf S at hLow
    rw [Real.sInf_of_not_bddBelow hb] at hLow
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hn' : 0 < (N : ℝ) := by exact_mod_cast hN
    have hpos : 0 < agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
      unfold agnosticEnvelope
      positivity
    linarith
  exact csInf_le hB hUp

end LeanPapers.DirectSums.Risk
