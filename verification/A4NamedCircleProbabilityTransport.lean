import A4RationalNullCovers
import LeanPapers.DirectSums.Risk.StandardCircleLebesgueGap

/-! Decode a fair binary stream as a draw from the paper's fixed marked-circle
marginal, with positive dyadic weights. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open MeasureTheory Set
open scoped ENNReal NNReal Classical

noncomputable section

namespace A4MarkedCircle

/-- The common marginal assigns one half to the anchor and one quarter each
to the marker and the ordinary circle. -/
def dyadicWeights : Weights where
  w := 1 / 2
  p := 1 / 4
  v := 1 / 4
  w_pos := by norm_num
  p_pos := by norm_num
  v_pos := by norm_num
  total := by
    have h : (1 / 2 : ℝ≥0) + 1 / 4 + 1 / 4 = 1 := by norm_num
    have he := congrArg (fun a : ℝ≥0 => (a : ℝ≥0∞)) h
    simpa only [ENNReal.coe_add,ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0),ENNReal.coe_one,ENNReal.coe_ofNat] using he

/-- Decode a uniform number in `[0,1]` according to the three requested
branches. The last branch maps its interval affinely to the unit circle. -/
def markedCircleOfReal (u : ℝ) : Input :=
  if u ≤ 1 / 2 then anchor
  else if u ≤ 3 / 4 then marker
  else ordinary ((4*u-3 : ℝ) : G)

theorem markedCircleOfReal_measurable : Measurable markedCircleOfReal := by
  unfold markedCircleOfReal
  apply Measurable.ite measurableSet_Iic measurable_const
  apply Measurable.ite measurableSet_Iic measurable_const
  exact ordinary_embedding.measurable.comp (AddCircle.measurable_mk'.comp (by fun_prop))

private theorem zoomVolume (S : Set ℝ) :
    volume ((fun u : ℝ => 4*u-3) ⁻¹' S) = (1/4 : ℝ≥0∞) * volume S := by
  have he : (fun u : ℝ => 4*u-3) = (fun u : ℝ => u + (-3)) ∘ (fun u : ℝ => 4*u) := by
    funext u
    simp only [Function.comp_apply,sub_eq_add_neg]
  rw [he,preimage_comp,Real.volume_preimage_mul_left (by norm_num : (4:ℝ) ≠ 0),
    measure_preimage_add_right]
  norm_num [ENNReal.ofReal_div_of_pos]

private theorem haar_preimage (S : Set G) (hS : MeasurableSet S) :
    volume (((fun x : ℝ => (x : G)) ⁻¹' S) ∩ Ioc 0 1) = haar S := by
  have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [← Measure.restrict_apply' (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1)),
    ← Measure.map_apply h.measurable hS]
  simpa only [zero_add] using congrArg (fun m : Measure G => m S) h.map_eq

private theorem volume_of_markedCircle_preimage (S : Set Input) (hS : MeasurableSet S) :
    (volume.restrict (Icc (0 : ℝ) 1)) (markedCircleOfReal ⁻¹' S) = inputLaw dyadicWeights S := by
  let A : Set ℝ := if anchor ∈ S then Icc 0 (1/2) else ∅
  let M : Set ℝ := if marker ∈ S then Ioc (1/2) (3/4) else ∅
  let C : Set ℝ := (fun x : ℝ => (x : G)) ⁻¹' (ordinary ⁻¹' S) ∩ Ioc 0 1
  let O : Set ℝ := (fun u : ℝ => 4*u-3) ⁻¹' C
  have hM : MeasurableSet M := by unfold M; split <;> simp
  have hC : MeasurableSet C := ((hS.preimage ordinary_embedding.measurable).preimage AddCircle.measurable_mk').inter measurableSet_Ioc
  have hO : MeasurableSet O := by apply hC.preimage; fun_prop
  have hAs : A ⊆ Icc (0 : ℝ) (1/2) := by unfold A; split <;> simp
  have hMs : M ⊆ Ioc (1/2 : ℝ) (3/4) := by unfold M; split <;> simp
  have hOs : O ⊆ Ioc (3/4 : ℝ) 1 := by
    intro u hu
    have hu' : (4*u-3) ∈ Ioc (0 : ℝ) 1 := hu.2
    exact ⟨by linarith [hu'.1],by linarith [hu'.2]⟩
  have hDisAM : Disjoint A M := Set.disjoint_left.mpr (fun u ha hm => (not_lt_of_ge (hAs ha).2) (hMs hm).1)
  have hDisO : Disjoint (A ∪ M) O := Set.disjoint_left.mpr fun u h₁ h₂ => by
    rcases h₁ with ha | hm
    · exact (not_lt_of_ge (show u ≤ (3/4 : ℝ) by linarith [(hAs ha).2])) (hOs h₂).1
    · exact (not_lt_of_ge (hMs hm).2) (hOs h₂).1
  have hPartition : markedCircleOfReal ⁻¹' S ∩ Icc (0 : ℝ) 1 = A ∪ M ∪ O := by
    ext u
    constructor
    · rintro ⟨hIn,hu⟩
      change markedCircleOfReal u ∈ S at hIn
      by_cases ha : u ≤ (1/2 : ℝ)
      · have h : anchor ∈ S := by simpa only [markedCircleOfReal,if_pos ha] using hIn
        exact Or.inl (Or.inl (by simp only [A,if_pos h]; exact ⟨hu.1,ha⟩))
      · by_cases hm : u ≤ (3/4 : ℝ)
        · have h : marker ∈ S := by simpa only [markedCircleOfReal,if_neg ha,if_pos hm] using hIn
          exact Or.inl (Or.inr (by simp only [M,if_pos h]; exact ⟨lt_of_not_ge ha,hm⟩))
        · exact Or.inr ⟨by simpa only [markedCircleOfReal,if_neg ha,if_neg hm] using hIn,
            ⟨by linarith [lt_of_not_ge hm],by linarith [hu.2]⟩⟩
    · rintro ((ha | hm) | ho)
      · have h : anchor ∈ S := by
          by_contra hn
          simp only [A,if_neg hn,mem_empty_iff_false] at ha
        exact ⟨by simpa only [mem_preimage,markedCircleOfReal,if_pos (hAs ha).2] using h,
          ⟨(hAs ha).1,by linarith [(hAs ha).2]⟩⟩
      · have h : marker ∈ S := by
          by_contra hn
          simp only [M,if_neg hn,mem_empty_iff_false] at hm
        refine ⟨?_,⟨by linarith [(hMs hm).1],by linarith [(hMs hm).2]⟩⟩
        change markedCircleOfReal u ∈ S
        rwa [markedCircleOfReal,if_neg (not_le_of_gt (hMs hm).1),if_pos (hMs hm).2]
      · have h₁ : ¬ u ≤ (1/2 : ℝ) := by linarith [(hOs ho).1]
        have h₂ : ¬ u ≤ (3/4 : ℝ) := not_le_of_gt (hOs ho).1
        exact ⟨by simpa only [mem_preimage,markedCircleOfReal,if_neg h₁,if_neg h₂] using ho.1,
          ⟨by linarith [(hOs ho).1],(hOs ho).2⟩⟩
  have hvA : volume A = (1/2 : ℝ≥0∞) * Measure.dirac anchor S := by
    by_cases h : anchor ∈ S <;> simp [A,h,Measure.dirac_apply' _ hS,Real.volume_Icc]
  have hvM : volume M = (1/4 : ℝ≥0∞) * Measure.dirac marker S := by
    by_cases h : marker ∈ S
    · simp [M,h,Measure.dirac_apply' _ hS]
      norm_num [ENNReal.ofReal_div_of_pos]
    · simp [M,h,Measure.dirac_apply' _ hS]
  have hvO : volume O = (1/4 : ℝ≥0∞) * (Measure.map ordinary haar) S := by
    rw [show volume O = (1/4 : ℝ≥0∞) * volume C from zoomVolume C,Measure.map_apply ordinary_embedding.measurable hS]
    rw [show volume C = haar (ordinary ⁻¹' S) from haar_preimage _ (hS.preimage ordinary_embedding.measurable)]
  rw [Measure.restrict_apply' measurableSet_Icc,hPartition,measure_union hDisO hO,measure_union hDisAM hM,
    hvA,hvM,hvO,inputLaw,Measure.add_apply,Measure.add_apply]
  simp only [Measure.smul_apply,dyadicWeights,smul_eq_mul]

/-- The exact marked marginal is the pushforward of uniform `(0,1)` volume. -/
theorem markedCircleOfReal_measurePreserving : MeasurePreserving markedCircleOfReal
    ((volume : Measure ℝ).restrict (Icc 0 1)) (inputLaw dyadicWeights) := by
  refine ⟨markedCircleOfReal_measurable,?_⟩
  ext S hS
  rw [Measure.map_apply markedCircleOfReal_measurable hS]
  exact volume_of_markedCircle_preimage S hS

/-- One fair stream gives exactly one draw of the shared marked-circle law. -/
def fairMarkedCircle (a : ℕ → Bool) : Input := markedCircleOfReal (fairRationalPoint a)

theorem fairMarkedCircle_measurePreserving :
    MeasurePreserving fairMarkedCircle fairBinaryRealMeasure (inputLaw dyadicWeights) :=
  markedCircleOfReal_measurePreserving.comp fairRationalPoint_measurePreserving

#print axioms fairMarkedCircle_measurePreserving

end A4MarkedCircle
