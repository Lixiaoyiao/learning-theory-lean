import A4NamedCircleBorelMarginal
import A4MeasuredCutArithmetic

/-! The random model's existing Dedekind real names use the same
checked rational lower cuts as the model-independent probability law. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4BooleanReal A4RationalCovers A4CH Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4Probability

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem rationalDedekindCutValue_eq_roundedCutValue {I : Type} (C : Name I) :
    rationalDedekindCutValue C = roundedCutValue C := by
  let Q := rationalNameCarrier I
  have hNon : (⨆ q : Name I, (q ∈ᴮ Q) ⊓ (q ∈ᴮ C)) =
      ⨆ q : ℚ, (rationalTag q ∈ᴮ C) :=
    rationalNameCarrier_exists _ bSet.B_ext_mem_left
  have hProper : (⨆ q : Name I, (q ∈ᴮ Q) ⊓ (q ∈ᴮ C)ᶜ) =
      ⨆ q : ℚ, (rationalTag q ∈ᴮ C)ᶜ :=
    rationalNameCarrier_exists _ (bSet.B_ext_neg (h := bSet.B_ext_mem_left))
  have hDown : (⨅ p : Name I, (p ∈ᴮ Q) ⟹
      ⨅ q : Name I, (q ∈ᴮ Q) ⟹ ((rationalNameLess p q ⊓ (q ∈ᴮ C)) ⟹ (p ∈ᴮ C))) =
      ⨅ ab : {ab : ℚ × ℚ // ab.1 < ab.2},
        (rationalTag ab.val.2 ∈ᴮ C) ⟹ (rationalTag ab.val.1 ∈ᴮ C) := by
    have hOuter : bSet.B_ext (fun p => ⨅ q : Name I, (q ∈ᴮ Q) ⟹
        ((rationalNameLess p q ⊓ (q ∈ᴮ C)) ⟹ (p ∈ᴮ C))) :=
      bSet.B_ext_iInf (h := fun q => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
        (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_inf (rationalNameLess_congr_left q) bSet.B_ext_const)
          (h₂ := bSet.B_ext_mem_left)))
    have hInner (p : Name I) : bSet.B_ext (fun q => (rationalNameLess p q ⊓ (q ∈ᴮ C)) ⟹ (p ∈ᴮ C)) :=
      bSet.B_ext_imp (h₁ := bSet.B_ext_inf (rationalNameLess_congr_right p) bSet.B_ext_mem_left) (h₂ := bSet.B_ext_const)
    have hInnerEq (p : ℚ) : (⨅ q : Name I, (q ∈ᴮ Q) ⟹
        ((rationalNameLess (rationalNameTag p) q ⊓ (q ∈ᴮ C)) ⟹ (rationalNameTag p ∈ᴮ C))) =
        ⨅ q : ℚ, ((rationalNameLess (rationalNameTag p) (rationalNameTag q) ⊓ (rationalNameTag q ∈ᴮ C)) ⟹
          (rationalNameTag p ∈ᴮ C)) :=
      rationalNameCarrier_all _ (hInner (rationalNameTag p))
    rw [rationalNameCarrier_all _ hOuter]
    simp only [hInnerEq,rationalNameLess_tags]
    apply le_antisymm
    · apply le_iInf
      intro w
      exact (iInf_le_of_le w.val.1 (iInf_le _ w.val.2)).trans_eq
        (by rw [if_pos w.property,top_inf_eq]; rfl)
    · apply le_iInf
      intro p
      apply le_iInf
      intro q
      by_cases h : p<q
      · rw [if_pos h,top_inf_eq]
        exact iInf_le _ (⟨(p,q),h⟩ : {ab : ℚ × ℚ // ab.1 < ab.2})
      · rw [if_neg h,bot_inf_eq]
        apply _root_.deduction.mp
        rw [inf_bot_eq]
        exact bot_le
  have hRound : (⨅ p : Name I, (p ∈ᴮ Q) ⟹ ((p ∈ᴮ C) ⟹
      ⨆ q : Name I, (q ∈ᴮ Q) ⊓ (rationalNameLess p q ⊓ (q ∈ᴮ C)))) =
      ⨅ p : ℚ, (rationalTag p ∈ᴮ C) ⟹ (⨆ q : {q : ℚ // p < q}, rationalTag q.val ∈ᴮ C) := by
    have hOuter : bSet.B_ext (fun p => (p ∈ᴮ C) ⟹
      ⨆ q : Name I, (q ∈ᴮ Q) ⊓ (rationalNameLess p q ⊓ (q ∈ᴮ C))) :=
      bSet.B_ext_imp (h₁ := bSet.B_ext_mem_left) (h₂ :=
        bSet.B_ext_iSup (h := fun q => bSet.B_ext_inf bSet.B_ext_const
          (bSet.B_ext_inf (rationalNameLess_congr_left q) bSet.B_ext_const)))
    have hInner (p : Name I) : bSet.B_ext (fun q => rationalNameLess p q ⊓ (q ∈ᴮ C)) :=
      bSet.B_ext_inf (rationalNameLess_congr_right p) bSet.B_ext_mem_left
    rw [rationalNameCarrier_all _ hOuter]
    apply iInf_congr
    intro p
    rw [rationalNameCarrier_exists _ (hInner _)]
    simp only [rationalNameLess_tags]
    congr 1
    apply le_antisymm
    · apply iSup_le
      intro q
      by_cases h : p<q
      · rw [if_pos h,top_inf_eq]
        exact le_iSup (fun a : {a : ℚ // p < a} => rationalTag a.val ∈ᴮ C) ⟨q,h⟩
      · rw [if_neg h,bot_inf_eq]
        exact bot_le
    · apply iSup_le
      intro q
      exact le_iSup_of_le q.val (by rw [if_pos q.property,top_inf_eq]; rfl)
  unfold rationalDedekindCutValue roundedCutValue
  rw [hNon,hProper,hDown,hRound]
  rfl

theorem dedekindCutSpace_eq_roundedCutCarrier (I : Type) :
    (⊤ : B I) ≤ dedekindCutSpace I =ᴮ roundedCutCarrier (B I) := by
  apply namedSet_eq_of_pointwise_iff
  intro C
  rw [dedekindCutSpace_mem,roundedCutCarrier_mem,rationalDedekindCutValue_eq_roundedCutValue]

theorem measurableRationalCut_typed_rounded {I : Type} (f : Sample I → ℝ) (hf : Measurable f) :
    (⊤ : B I) ≤ measurableRationalCutName f hf ∈ᴮ roundedCutCarrier (B I) := by
  rw [roundedCutCarrier_mem,← rationalDedekindCutValue_eq_roundedCutValue,measurableRationalCut_isDedekind]

theorem measurableRationalCut_subset_of_le {I : Type} (f g : Sample I → ℝ)
    (hf : Measurable f) (hg : Measurable g) {A : Set (Sample I)} (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → f ω ≤ g ω) :
    (ofSet A hA : B I) ≤ measurableRationalCutName f hf ⊆ᴮ measurableRationalCutName g hg := by
  apply cutSubset_of_checked (le_top.trans (measurableRationalCutName_subset f hf))
  intro q
  change (ofSet A hA : B I) ⊓ (rationalNameTag q ∈ᴮ measurableRationalCutName f hf) ≤
    rationalNameTag q ∈ᴮ measurableRationalCutName g hg
  rw [measurableRationalCutName_mem_tag,measurableRationalCutName_mem_tag,← ofSet_inter]
  exact (ofSet_le_iff _ _).mpr (h.mono (fun _ hw hm => lt_of_lt_of_le hm.2 (hw hm.1)))

#print axioms dedekindCutSpace_eq_roundedCutCarrier
#print axioms measurableRationalCut_subset_of_le

end A4Probability

