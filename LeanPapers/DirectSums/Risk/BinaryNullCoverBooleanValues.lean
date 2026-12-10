import LeanPapers.DirectSums.Risk.BinaryNullCoverCode
import LeanPapers.DirectSums.Risk.MeasureBooleanOperations

/-! Countable Boolean formulas for the cylinder cover code and their measurable semantics. -/

namespace LeanPapers.DirectSums.Risk

open Set MeasureTheory MeasurableEventGerm
open scoped Classical ENNReal

noncomputable section

variable {B : Type*} [CompleteBooleanAlgebra B]

/-- Boolean value of a finite prefix match. -/
def binaryWordValue (real : ℕ → B) (p : List Bool) : B :=
  ⨅ i : Fin p.length, if p.get i = true then real i.val else (real i.val)ᶜ

/-- Boolean value of passing every finite budget test. -/
def binaryCoverValidValue (code : ℕ → B) : B :=
  ⨅ (k : ℕ) (F : Finset (List Bool)),
    if (1/2:ℝ≥0∞)^k < binaryCoverCost F then
      (⨅ p : F, code (binaryCoverBitIndex k p.val))ᶜ else ⊤

/-- Boolean value of coverage at every level. -/
def binaryCoveredValue (code real : ℕ → B) : B :=
  ⨅ k : ℕ, ⨆ p : List Bool, code (binaryCoverBitIndex k p) ⊓ binaryWordValue real p

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

def ReadsBinaryValues (f : Ω → ℕ → Bool) (hf : Measurable f) (b : ℕ → MeasurableEventGerm μ) : Prop :=
  ∀ k, ofSet {x | f x k = true}
    ((measurableSet_singleton true).preimage ((measurable_pi_apply k).comp hf)) = b k

omit [SFinite μ] in
private theorem ofSet_bit_eq (f : Ω → ℕ → Bool) (hf : Measurable f) {b : ℕ → MeasurableEventGerm μ}
    (hRead : ReadsBinaryValues f hf b) (i : ℕ) (v : Bool) :
    ofSet {x | f x i = v} ((measurableSet_singleton v).preimage ((measurable_pi_apply i).comp hf)) =
      if v = true then b i else (b i)ᶜ := by
  cases v
  · simp only [Bool.false_eq_true,if_false]
    have H : {x | f x i = false} = {x | f x i = true}ᶜ := by
      ext x
      cases f x i <;> simp
    exact (ofSet_congr H _ _).trans ((ofSet_compl _).trans (congrArg Compl.compl (hRead i)))
  · simpa only [if_true] using hRead i

theorem ofSet_binaryWordValue (f : Ω → ℕ → Bool) (hf : Measurable f) {b : ℕ → MeasurableEventGerm μ}
    (hRead : ReadsBinaryValues f hf b) (p : List Bool) :
    ofSet (f ⁻¹' binaryWordCylinder p) ((measurableSet_binaryWordCylinder p).preimage hf) =
      binaryWordValue b p := by
  have h (i : Fin p.length) : MeasurableSet {x | f x i.val = p.get i} :=
    (measurableSet_singleton _).preimage ((measurable_pi_apply i.val).comp hf)
  have H : f ⁻¹' binaryWordCylinder p = ⋂ i : Fin p.length, {x | f x i.val = p.get i} := by
    ext x
    simp [binaryWordCylinder]
  refine (ofSet_congr H _ (MeasurableSet.iInter h)).trans ?_
  rw [ofSet_iInter _ h]
  exact iInf_congr (fun i => ofSet_bit_eq f hf hRead i.val (p.get i))

theorem ofSet_binaryCoverValidValue (c : Ω → ℕ → Bool) (hc : Measurable c)
    {b : ℕ → MeasurableEventGerm μ} (hRead : ReadsBinaryValues c hc b) :
    ofSet (c ⁻¹' {a | BinaryCoverValid a}) (measurableSet_binaryCoverValid.preimage hc) =
      binaryCoverValidValue b := by
  let A (k : ℕ) (F : Finset (List Bool)) :=
    {x | (1/2:ℝ≥0∞)^k < binaryCoverCost F → ¬ (∀ p ∈ F, binaryCoverActive (c x) k p)}
  let W (k : ℕ) (F : Finset (List Bool)) := ⋂ p : F, {x | c x (binaryCoverBitIndex k p.val) = true}
  have hW (k F) : MeasurableSet (W k F) :=
    MeasurableSet.iInter (fun p : F => (measurableSet_binaryCoverActive k p.val).preimage hc)
  have hAc {k F} (h : (1/2:ℝ≥0∞)^k < binaryCoverCost F) : A k F = (W k F)ᶜ := by
    ext x
    simp only [A,mem_setOf_eq,h,true_implies,W,mem_compl_iff,mem_iInter,Subtype.forall,binaryCoverActive]
  have hAu {k F} (h : ¬ (1/2:ℝ≥0∞)^k < binaryCoverCost F) : A k F = univ := by
    ext x
    exact iff_true_intro (fun hFalse => (h hFalse).elim)
  have hA (k F) : MeasurableSet (A k F) := by
    by_cases h : (1/2:ℝ≥0∞)^k < binaryCoverCost F
    · rw [hAc h]
      exact (hW k F).compl
    · rw [hAu h]
      exact MeasurableSet.univ
  have H : c ⁻¹' {a | BinaryCoverValid a} = ⋂ k, ⋂ F, A k F := by
    ext x
    simp [A,BinaryCoverValid]
  refine (ofSet_congr H _ (MeasurableSet.iInter (fun k => MeasurableSet.iInter (hA k)))).trans ?_
  rw [ofSet_iInter _ (fun k => MeasurableSet.iInter (hA k))]
  apply iInf_congr
  intro k
  rw [ofSet_iInter _ (hA k)]
  apply iInf_congr
  intro F
  by_cases h : (1/2:ℝ≥0∞)^k < binaryCoverCost F
  · simp only [h,if_true]
    refine (ofSet_congr (hAc h) (hA k F) (hW k F).compl).trans ((ofSet_compl (hW k F)).trans ?_)
    apply congrArg Compl.compl
    unfold W
    refine (ofSet_iInter _ (fun p : F => (measurableSet_binaryCoverActive k p.val).preimage hc)).trans ?_
    exact iInf_congr (fun p : F => hRead (binaryCoverBitIndex k p.val))
  · simp only [h,if_false]
    exact (ofSet_congr (hAu h) _ MeasurableSet.univ).trans ofSet_univ

theorem ofSet_binaryCoveredValue (c f : Ω → ℕ → Bool) (hc : Measurable c) (hf : Measurable f)
    {b r : ℕ → MeasurableEventGerm μ} (hCode : ReadsBinaryValues c hc b) (hReal : ReadsBinaryValues f hf r) :
    ofSet {x | f x ∈ binaryCoveredSet (c x)}
      (measurableSet_binaryCoveredSet_joint.preimage (hc.prodMk hf)) = binaryCoveredValue b r := by
  let A (k : ℕ) (p : List Bool) :=
    {x | binaryCoverActive (c x) k p} ∩ (f ⁻¹' binaryWordCylinder p)
  have hA (k p) : MeasurableSet (A k p) :=
    ((measurableSet_binaryCoverActive k p).preimage hc).inter ((measurableSet_binaryWordCylinder p).preimage hf)
  have H : {x | f x ∈ binaryCoveredSet (c x)} = ⋂ k, ⋃ p, A k p := by
    ext x
    simp [A,binaryCoveredSet,binaryCoverLevel]
  refine (ofSet_congr H _ (MeasurableSet.iInter (fun k => MeasurableSet.iUnion (hA k)))).trans ?_
  rw [ofSet_iInter _ (fun k => MeasurableSet.iUnion (hA k))]
  apply iInf_congr
  intro k
  rw [ofSet_iUnion _ (hA k)]
  apply iSup_congr
  intro p
  change ofSet ({x | c x (binaryCoverBitIndex k p) = true} ∩ (f ⁻¹' binaryWordCylinder p)) _ = _
  refine (ofSet_inter ((measurableSet_binaryCoverActive k p).preimage hc)
    ((measurableSet_binaryWordCylinder p).preimage hf)).trans ?_
  exact congrArg₂ (· ⊓ ·) (hCode (binaryCoverBitIndex k p)) (ofSet_binaryWordValue f hf hReal p)

/-- The Boolean conjunction of validity and coverage agrees with the
measurable event obtained by decoding the same families of bits. -/
theorem ofSet_binaryNullCoverValues (c f : Ω → ℕ → Bool) (hc : Measurable c) (hf : Measurable f)
    {b r : ℕ → MeasurableEventGerm μ} (hCode : ReadsBinaryValues c hc b) (hReal : ReadsBinaryValues f hf r) :
    ofSet ((fun x => (c x,f x)) ⁻¹' binaryNullCoverRelation)
      (measurableSet_binaryNullCoverRelation.preimage (hc.prodMk hf)) =
      binaryCoverValidValue b ⊓ binaryCoveredValue b r := by
  change ofSet ((c ⁻¹' {a | BinaryCoverValid a}) ∩ {x | f x ∈ binaryCoveredSet (c x)}) _ = _
  refine (ofSet_inter (measurableSet_binaryCoverValid.preimage hc)
    (measurableSet_binaryCoveredSet_joint.preimage (hc.prodMk hf))).trans ?_
  exact congrArg₂ (· ⊓ ·) (ofSet_binaryCoverValidValue c hc hCode)
    (ofSet_binaryCoveredValue c f hc hf hCode hReal)

end
end LeanPapers.DirectSums.Risk
