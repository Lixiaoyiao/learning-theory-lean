import A4RandomModel
import LeanPapers.DirectSums.Risk.BinaryNullCoverBooleanValues

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Filter
open scoped bSet Flypitch Classical ENNReal

noncomputable section

/-- The finite budget tests evaluated on a Boolean-valued subset of the naturals. -/
def randomNullCodeValid {I : Type} (name : bSet (RandomRealProbabilityAlgebra I)) :
    RandomRealProbabilityAlgebra I :=
  binaryCoverValidValue (fun n => bSet.of_nat n ∈ᴮ name)

/-- Coverage evaluated on membership bits of the code name and the real name. -/
def randomNullCodeCovers {I : Type} (name real : bSet (RandomRealProbabilityAlgebra I)) :
    RandomRealProbabilityAlgebra I :=
  binaryCoveredValue (fun n => bSet.of_nat n ∈ᴮ name) (fun n => bSet.of_nat n ∈ᴮ real)

theorem randomNullCodeValid_congr {I : Type} : bSet.B_ext (@randomNullCodeValid I) := by
  unfold randomNullCodeValid binaryCoverValidValue
  apply bSet.B_ext_iInf
  intro k
  apply bSet.B_ext_iInf
  intro F
  by_cases h : (1/2:ℝ≥0∞)^k < binaryCoverCost F
  · simp only [h,if_true]
    exact bSet.B_ext_neg (h := bSet.B_ext_iInf (h := fun _ => bSet.B_ext_mem_right))
  · simp only [h,if_false]
    exact bSet.B_ext_const

theorem randomNullCodeCovers_congr {I : Type} (real : bSet (RandomRealProbabilityAlgebra I)) :
    bSet.B_ext (fun name => randomNullCodeCovers name real) := by
  unfold randomNullCodeCovers binaryCoveredValue
  exact bSet.B_ext_iInf (h := fun _ =>
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_mem_right bSet.B_ext_const))

theorem randomNullCodeCovers_real_congr {I : Type} (name : bSet (RandomRealProbabilityAlgebra I)) :
    bSet.B_ext (fun real => randomNullCodeCovers name real) := by
  unfold randomNullCodeCovers binaryCoveredValue
  apply bSet.B_ext_iInf
  intro k
  apply bSet.B_ext_iSup
  intro p
  apply bSet.B_ext_inf bSet.B_ext_const
  unfold binaryWordValue
  apply bSet.B_ext_iInf
  intro i
  cases h : p.get i
  · simpa only [h,Bool.false_eq_true,if_false] using
      (bSet.B_ext_neg (h := bSet.B_ext_mem_right (x := bSet.of_nat i.val)))
  · simpa only [h,if_true] using (bSet.B_ext_mem_right (x := bSet.of_nat i.val))

/-- Any Boolean code picks a countable coordinate support. A fresh random-real
name has zero Boolean value of belonging to its covered set while the code is valid. -/
theorem randomNullCode_fresh {I : Type} (name : bSet (RandomRealProbabilityAlgebra I)) :
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S,
      randomNullCodeValid name ⊓ randomNullCodeCovers name (randomRealName j) = ⊥ := by
  obtain ⟨S,hS,A,hA,hRead⟩ := randomSubsetName_has_countable_support name
  let decode (v : S → ℕ → Bool) (k : ℕ) : Bool := decide (v ∈ A k)
  have hDecode : Measurable decode :=
    measurable_pi_iff.mpr fun k => Measurable.ite (hA k) measurable_const measurable_const
  let C := (fun p : (S → ℕ → Bool) × (ℕ → Bool) => (decode p.1,p.2)) ⁻¹' binaryNullCoverRelation
  have hC : MeasurableSet C :=
    measurableSet_binaryNullCoverRelation.preimage ((hDecode.comp measurable_fst).prodMk measurable_snd)
  have hSections : ∀ᵐ v ∂randomRealProductMeasure S, fairBinaryRealMeasure (Prod.mk v ⁻¹' C) = 0 :=
    ae_of_all _ (fun v => measure_binaryNullCoverRelation_section (decode v))
  let code (ω : I → ℕ → Bool) := decode (S.restrict ω)
  have hCodeM : Measurable code :=
    hDecode.comp (measurable_pi_iff.mpr fun i : S => measurable_pi_apply i.val)
  have hCode : ReadsBinaryValues code hCodeM (fun k => bSet.of_nat k ∈ᴮ name) := by
    intro k
    have he : {ω | code ω k = true} = S.restrict ⁻¹' A k := by
      ext ω
      simp [code,decode]
    exact (ofSet_congr he _ _).trans (hRead k)
  refine ⟨S,hS,fun j hj => ?_⟩
  have hRealM : Measurable (fun ω : I → ℕ → Bool => ω j) := measurable_pi_apply j
  have hReal : ReadsBinaryValues (fun ω : I → ℕ → Bool => ω j) hRealM
      (fun k => bSet.of_nat k ∈ᴮ randomRealName j) := by
    intro k
    exact (randomRealName_bit j k).symm
  have hFresh := randomRealFresh_null_event_eq_bot S j hj hC hSections
  exact (ofSet_binaryNullCoverValues code _ hCodeM hRealM hCode hReal).symm.trans hFresh

#print axioms randomNullCodeValid_congr
#print axioms randomNullCodeCovers_congr
#print axioms randomNullCodeCovers_real_congr
#print axioms randomNullCode_fresh

end
