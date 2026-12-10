import A4MeasuredCutArithmetic
import A4CHNamedIidMeasureGraph

/-! Nonnegative Dedekind multiplication of named measurable real
readings is their pointwise product, including in finite IID products. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4BooleanReal A4CH
open MeasureTheory Set Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4Probability

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Sample (I : Type) := I → ℕ → Bool

set_option maxHeartbeats 1050000 in
theorem measurableRationalCut_nonnegativeMulCut {I : Type} (f g : Sample I → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω) :
    (⊤ : B I) ≤ nonnegativeMulCut (measurableRationalCutName f hf) (measurableRationalCutName g hg) =ᴮ
      measurableRationalCutName (fun ω => f ω * g ω) (hf.mul hg) := by
  have he (q : ℚ) :
      (rationalTag q ∈ᴮ nonnegativeMulCut (measurableRationalCutName f hf) (measurableRationalCutName g hg)) =
        (rationalTag q ∈ᴮ measurableRationalCutName (fun ω => f ω*g ω) (hf.mul hg)) := by
    rw [nonnegativeMulCut_mem]
    change _ = (rationalNameTag q ∈ᴮ measurableRationalCutName (fun ω => f ω*g ω) (hf.mul hg))
    rw [measurableRationalCutName_mem_tag]
    by_cases hq : q < 0
    · rw [if_pos hq]
      have hqR : (q : ℝ) < 0 := by exact_mod_cast hq
      have hSet : {ω : Sample I | (q : ℝ) < f ω*g ω} = univ :=
        eq_univ_of_forall fun ω => hqR.trans_le (mul_nonneg (hf₀ ω) (hg₀ ω))
      exact ofSet_univ.symm.trans (ofSet_congr hSet.symm MeasurableSet.univ _)
    · rw [if_neg hq]
      let P := {ab : ℚ × ℚ // 0 < ab.1 ∧ 0 < ab.2 ∧ q < ab.1*ab.2}
      let E (p : P) : Set (Sample I) :=
        {ω | (p.val.1 : ℝ) < f ω} ∩ {ω | (p.val.2 : ℝ) < g ω}
      have hE (p : P) : MeasurableSet (E p) :=
        (measurableSet_lt measurable_const hf).inter (measurableSet_lt measurable_const hg)
      have hCell (p : P) :
          (rationalTag p.val.1 ∈ᴮ measurableRationalCutName f hf) ⊓
            (rationalTag p.val.2 ∈ᴮ measurableRationalCutName g hg) = ofSet (E p) (hE p) := by
        change (rationalNameTag p.val.1 ∈ᴮ measurableRationalCutName f hf) ⊓
          (rationalNameTag p.val.2 ∈ᴮ measurableRationalCutName g hg) = _
        rw [measurableRationalCutName_mem_tag,measurableRationalCutName_mem_tag,← ofSet_inter]
        rfl
      simp only [hCell]
      rw [← ofSet_iUnion E hE]
      apply ofSet_congr _ _ _
      ext ω
      constructor
      · intro h
        obtain ⟨a,ha⟩ := mem_iUnion.mp h
        have hA : (0 : ℝ) < (a.val.1 : ℝ) := by exact_mod_cast a.property.1
        have hB : (0 : ℝ) < (a.val.2 : ℝ) := by exact_mod_cast a.property.2.1
        have hq' : (q : ℝ) < (a.val.1 : ℝ)*(a.val.2 : ℝ) := by exact_mod_cast a.property.2.2
        exact hq'.trans ((mul_lt_mul_of_pos_right ha.1 hB).trans
          (mul_lt_mul_of_pos_left ha.2 (hA.trans ha.1)))
      · intro h
        change (q : ℝ) < f ω*g ω at h
        have hq₀ : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_of_not_gt hq)
        have hgP : 0 < g ω := by
          by_contra! hn
          have hz := le_antisymm hn (hg₀ ω)
          rw [hz,mul_zero] at h
          exact (not_lt_of_ge hq₀) h
        obtain ⟨a,ha₁,ha₂⟩ := exists_rat_btwn ((div_lt_iff₀ hgP).mpr h)
        have haP : (0 : ℝ) < (a : ℝ) := (div_nonneg hq₀ hgP.le).trans_lt ha₁
        obtain ⟨b,hb₁,hb₂⟩ := exists_rat_btwn (show (q : ℝ)/(a : ℝ) < g ω from
          (div_lt_iff₀ haP).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hgP).mp ha₁))
        have hbP : (0 : ℝ) < (b : ℝ) := (div_nonneg hq₀ haP.le).trans_lt hb₁
        have hProd : (q : ℝ) < (a : ℝ)*(b : ℝ) := by
          rw [mul_comm]; exact (div_lt_iff₀ haP).mp hb₁
        exact mem_iUnion.mpr ⟨⟨(a,b),by exact_mod_cast haP,by exact_mod_cast hbP,by exact_mod_cast hProd⟩,
          ha₂,hb₂⟩
  exact bSet.subset_ext
    (cutSubset_of_checked (cutName_subset _) (fun q => inf_le_right.trans_eq (he q)))
    (cutSubset_of_checked (le_top.trans (measurableRationalCutName_subset _ _))
      (fun q => inf_le_right.trans_eq (he q).symm))

theorem measurableRationalCut_namedIidProduct {I : Type} (n : ℕ) (f : Fin n → Sample I → ℝ)
    (hf : ∀ i, Measurable (f i)) (hf₀ : ∀ i ω, 0 ≤ f i ω) :
    (⊤ : B I) ≤ namedIidCutProduct n (fun i => measurableRationalCutName (f i) (hf i)) =ᴮ
      measurableRationalCutName (fun ω => ∏ i, f i ω) (Finset.measurable_fun_prod _ (fun i _ => hf i)) := by
  induction n with
  | zero =>
    simpa only [namedIidCutProduct,Finset.univ_eq_empty,Finset.prod_empty,Rat.cast_one] using
      (bSet.bv_symm (measurableRationalCut_const_rat (I := I) 1))
  | succ n ih =>
    simp only [namedIidCutProduct,Fin.prod_univ_succ]
    have hRest := ih (f ∘ Fin.succ) (fun i => hf i.succ) (fun i ω => hf₀ i.succ ω)
    exact bSet.bv_trans (nonnegativeMulCut_congr_on bSet.bv_refl hRest)
      (measurableRationalCut_nonnegativeMulCut _ _ (hf 0)
        (Finset.measurable_fun_prod _ (fun i _ => hf i.succ)) (hf₀ 0)
        (fun ω => Finset.prod_nonneg (fun i _ => hf₀ i.succ ω)))

#print axioms measurableRationalCut_nonnegativeMulCut
#print axioms measurableRationalCut_namedIidProduct

end A4Probability
