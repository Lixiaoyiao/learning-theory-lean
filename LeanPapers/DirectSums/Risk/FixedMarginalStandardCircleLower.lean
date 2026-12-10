import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircle
import Mathlib.SetTheory.Ordinal.Basic

/-! Apply the null-ideal gap to actual Haar-circle observation losses. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure haar := ⟨by simp [haar]⟩

/-- Expected test error when the one ordinary training input and its realized
label are supplied to the conditional rule. -/
def observedTestError (a : Weights) {T : Set G} (r : ConditionalRule)
    (h : Target T) (x : G) : ℝ≥0∞ :=
  testError a r x (ordinaryLabel h x) h

/-- Only measurability relative to each fixed target is imposed. -/
def ConditionalAdmissible (a : Weights) (T : Set G) (r : ConditionalRule) : Prop :=
  ∀ h : Target T, AEMeasurable (observedTestError a r h) haar

private theorem fixedMarginal_positive_observed_risk (a : Weights) {T : Set G}
    (hT : haar T ≠ 0)
    (hNoCover : ∀ N : T → Set G, (∀ t, haar (N t) = 0) → ∃ s, ∀ t, s ∉ N t) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ (r : ConditionalRule), ConditionalAdmissible a T r →
      ∃ h : Target T, c ≤ ∫⁻ x, observedTestError a r h x ∂haar := by
  let R := {r : ConditionalRule // ConditionalAdmissible a T r}
  let lc (r : R) (t : T) (s : G) := observedTestError a r.val (.inl t) (t.val-s)
  let lt (r : R) (s t : G) := observedTestError a r.val (T := T) (.inr s) (t-s)
  have hp (r : R) (t : T) (s : G) : a.p + a.v ≤ lc r t s + lt r s t.val := by
    have h := testError_pair a r.val t s
    simpa only [lc,lt,observedTestError,ordinaryLabel,sub_add_cancel] using h
  have hc (r : R) (t : T) : AEMeasurable (lc r t) haar :=
    (r.property (.inl t)).comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left haar t.val).quasiMeasurePreserving
  have ht (r : R) (s : G) : AEMeasurable (lt r s) haar :=
    (r.property (.inr s)).comp_quasiMeasurePreserving
      (measurePreserving_sub_right haar s).quasiMeasurePreserving
  have hpos : 0 < a.p + a.v := a.p_pos.trans_le le_self_add
  have hfin : a.p + a.v ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (calc
    a.p + a.v ≤ a.w + (a.p+a.v) := le_add_self
    _ = 1 := (add_assoc _ _ _).symm.trans a.total)
  obtain ⟨c,hcpos,hcLower⟩ :=
    fixedMarginal_positive_conditional_risk_of_null_cover haar hT hNoCover hpos hfin lc lt hc ht hp
  refine ⟨c,hcpos,fun r hr => ?_⟩
  rcases hcLower ⟨r,hr⟩ with ⟨t,ht⟩ | ⟨s,hs⟩
  · refine ⟨.inl t,ht.trans_eq ?_⟩
    exact (Measure.measurePreserving_sub_left haar t.val).lintegral_comp_emb
      (MeasurableEquiv.subLeft t.val).measurableEmbedding (observedTestError a r (.inl t))
  · refine ⟨.inr s,hs.trans_eq ?_⟩
    exact (measurePreserving_sub_right haar s).lintegral_comp_emb
      (MeasurableEquiv.subRight s).measurableEmbedding (observedTestError a r (T := T) (.inr s))

private theorem haar_null_of_card_lt_uniformity {S : Set G}
    (h : Cardinal.mk S < nullIdealUniformity haar) : haar S = 0 := by
  by_contra hn
  exact h.not_ge (csInf_le (OrderBot.bddBelow _) ⟨S,rfl,hn⟩)

def orderedPrefix {T : Set G} (e : T ≃ (nullIdealUniformity haar).ord.ToType)
    (t : T) : Set G :=
  (fun u => (e.symm u).val) '' Set.Iic (e t)

/-- The whole closed initial segment through each distinguished target has
Haar outer measure zero. This is a consequence of minimal positive outer
cardinality, including the endpoint. -/
theorem null_ordered_prefixes_of_minimal_cardinal {T : Set G}
    (hCard : Cardinal.mk T = nullIdealUniformity haar) :
    ∃ e : T ≃ (nullIdealUniformity haar).ord.ToType,
      ∀ t : T, haar (orderedPrefix e t) = 0 := by
  classical
  let κ := nullIdealUniformity haar
  have hEquiv : Cardinal.mk T = Cardinal.mk κ.ord.ToType := by
    simpa only [Cardinal.mk_toType,Cardinal.card_ord] using hCard
  obtain ⟨e⟩ := Cardinal.eq.mp hEquiv
  refine ⟨e,fun t => ?_⟩
  let smaller : Set G := (fun u => (e.symm u).val) '' Set.Iio (e t)
  have hCardlt : Cardinal.mk smaller < κ :=
    Cardinal.mk_image_le.trans_lt (Cardinal.mk_Iio_toType_ord_lt (e t))
  have hSmall := haar_null_of_card_lt_uniformity hCardlt
  have hOne : haar {t.val} = 0 := by
    rw [← (Metric.closedBall_zero : Metric.closedBall t.val 0 = {t.val}),AddCircle.volume_closedBall]
    norm_num
  apply measure_mono_null _ (measure_union_null hSmall hOne)
  rintro z ⟨u,hu,rfl⟩
  change u ≤ e t at hu
  rcases lt_or_eq_of_le hu with hu | rfl
  · exact Or.inl ⟨u,hu,rfl⟩
  · exact Or.inr (by simp)

/-- Under the cardinal gap, the marked standard-Borel circle experiment
has a strictly positive conditional minimax error with one ordinary record.
The selected target set also has null closed prefixes. -/
theorem fixedMarginal_standardCircle_null_gap (a : Weights)
    (hGap : nullIdealUniformity haar < nullIdealCovering haar) :
    ∃ (T : Set G) (e : T ≃ (nullIdealUniformity haar).ord.ToType) (c : ℝ≥0∞),
      haar T ≠ 0 ∧ (∀ t : T, haar (orderedPrefix e t) = 0) ∧ 0 < c ∧
      ∀ (r : ConditionalRule), ConditionalAdmissible a T r →
        ∃ h : Target T, c ≤ ∫⁻ x, observedTestError a r h x ∂haar := by
  obtain ⟨T,hT,hCard,hCover⟩ := exists_positive_set_of_nullIdeal_cardinal_gap haar (by simp) hGap
  obtain ⟨e,he⟩ := null_ordered_prefixes_of_minimal_cardinal hCard
  obtain ⟨c,hpos,hbound⟩ := fixedMarginal_positive_observed_risk a hT hCover
  exact ⟨T,e,c,hT,he,hpos,hbound⟩

end

end LeanPapers.DirectSums.Risk.StandardCircle

