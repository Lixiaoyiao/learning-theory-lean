import LeanPapers.DirectSums.Risk.FixedMarginalStandardSectionObstruction
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The marked circle experiment for the negative direction of Appendix A.4. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable section

abbrev G := AddCircle (1 : ℝ)

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The uniform Haar probability on the unit circle. -/
abbrev haar : Measure G := volume

local instance : IsProbabilityMeasure haar :=
  ⟨by simp only [AddCircle.measure_univ,ENNReal.ofReal_one]⟩

private theorem haar_singleton (x : G) : haar {x} = 0 := by
  rw [← (Metric.closedBall_zero : Metric.closedBall x 0 = {x}), AddCircle.volume_closedBall]
  norm_num

abbrev Input := Fin 3 × G
abbrev Label := Fin 4 × G
abbrev Target (T : Set G) := T ⊕ G

theorem standardBorel_input : StandardBorelSpace Input := inferInstance
theorem standardBorel_label : StandardBorelSpace Label := inferInstance

def anchor : Input := (0,0)
def marker : Input := (1,0)
def ordinary (x : G) : Input := (2,x)

theorem ordinary_embedding : MeasurableEmbedding ordinary :=
  MeasurableEmbedding.prodMk_left (2 : Fin 3) MeasurableEmbedding.id

/-- The unused copies of the anchor and marker positions carry zero mass. -/
structure Weights where
  w : ℝ≥0∞
  p : ℝ≥0∞
  v : ℝ≥0∞
  w_pos : 0 < w
  p_pos : 0 < p
  v_pos : 0 < v
  total : w + p + v = 1

def inputLaw (a : Weights) : Measure Input :=
  a.w • Measure.dirac anchor + a.p • Measure.dirac marker + a.v • Measure.map ordinary haar

instance (a : Weights) : IsProbabilityMeasure (inputLaw a) := by
  constructor
  rw [inputLaw,Measure.add_apply,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.smul_apply,Measure.map_apply ordinary_embedding.measurable MeasurableSet.univ]
  simp only [Measure.dirac_apply_of_mem (mem_univ _),preimage_univ,measure_univ,smul_eq_mul,mul_one]
  exact a.total

private theorem p_add_v_le_one (a : Weights) : a.p + a.v ≤ 1 := calc
  a.p + a.v ≤ a.w + (a.p+a.v) := le_add_self
  _ = 1 := (add_assoc _ _ _).symm.trans a.total

def ordinaryLabel {T : Set G} : Target T → G → G
  | .inl t, _ => t.val
  | .inr s, x => x+s

def markerLabel {T : Set G} : Target T → Label
  | .inl t => (1,t.val)
  | .inr s => (2,s)

/-- Constant and translated circle labels are distinguished at the marker,
and both types agree at the anchor. -/
def targetLabel {T : Set G} (h : Target T) (x : Input) : Label :=
  if x.1 = 0 then (0,0)
  else if x.1 = 1 then markerLabel h else (3,ordinaryLabel h x.2)

@[simp] theorem targetLabel_anchor {T : Set G} (h : Target T) : targetLabel h anchor = (0,0) := by
  simp [anchor,targetLabel]

@[simp] theorem targetLabel_marker {T : Set G} (h : Target T) : targetLabel h marker = markerLabel h := by
  simp [marker,targetLabel]

@[simp] theorem targetLabel_ordinary {T : Set G} (h : Target T) (x : G) :
    targetLabel h (ordinary x) = (3,ordinaryLabel h x) := by
  simp [ordinary,targetLabel]

theorem targetLabel_measurable {T : Set G} (h : Target T) : Measurable (targetLabel h) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
  apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
  apply Measurable.prodMk measurable_const
  cases h
  · exact measurable_const
  · exact measurable_snd.add measurable_const

theorem markerLabel_injective {T : Set G} : Function.Injective (markerLabel (T := T)) := by
  intro a b h
  cases a <;> cases b
  all_goals simp only [markerLabel,Prod.mk.injEq] at h
  · exact congrArg Sum.inl (Subtype.ext h.2)
  · exact False.elim ((by decide : (1 : Fin 4) ≠ 2) h.1)
  · exact False.elim ((by decide : (2 : Fin 4) ≠ 1) h.1)
  · exact congrArg Sum.inr h.2

theorem ordinaryLabel_translation_agrees {T : Set G} (t : T) (s : G) :
    ordinaryLabel (.inl t) (t.val-s) = ordinaryLabel (T := T) (.inr s) (t.val-s) := by
  change t.val = t.val-s+s
  simp

theorem two_ordinary_values_identify {T : Set G} {a b : Target T} {x y : G} (hxy : x ≠ y)
    (hx : ordinaryLabel a x = ordinaryLabel b x) (hy : ordinaryLabel a y = ordinaryLabel b y) :
    a = b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Subtype.ext hx)
    | inr b =>
      exact False.elim (hxy (add_right_cancel (hx.symm.trans hy)))
  | inr a =>
    cases b with
    | inl b =>
      exact False.elim (hxy (add_right_cancel (hx.trans hy.symm)))
    | inr b => exact congrArg Sum.inr (add_left_cancel hx)

/-- The expected error at each proposed label, after seeing one ordinary
record (x,y). This includes deterministic rules and averaged randomized
rules. A prediction cannot be simultaneously correct for two distinct labels. -/
structure ConditionalRule where
  loss : G → G → Input → Label → ℝ≥0∞
  bounded : ∀ x y z l, loss x y z l ≤ 1
  separates : ∀ x y z {l k}, l ≠ k → 1 ≤ loss x y z l + loss x y z k

def ConditionalRule.deterministic (A : G → G → Input → Label) : ConditionalRule := by
  classical
  refine ⟨(fun x y z l => if A x y z = l then 0 else 1),?_,?_⟩
  · intro x y z l
    change (if A x y z = l then 0 else 1) ≤ 1
    split <;> simp
  · intro x y z l k h
    by_cases hl : A x y z = l
    · simp [hl,h]
    · simp [hl]

/-- Completed iterated error for the one-record experiment. An undefined
test section is assigned maximal loss. -/
def testError (a : Weights) {T : Set G} (r : ConditionalRule) (x y : G)
    (h : Target T) : ℝ≥0∞ := by
  classical
  let L := fun z => r.loss x y z (targetLabel h z)
  exact if AEMeasurable (L ∘ ordinary) haar then ∫⁻ z, L z ∂inputLaw a else 1

private theorem lintegral_inputLaw (a : Weights) (L : Input → ℝ≥0∞) :
    (∫⁻ z, L z ∂inputLaw a) =
      a.w * L anchor + a.p * L marker + a.v * ∫⁻ z, L (ordinary z) ∂haar := by
  rw [inputLaw,lintegral_add_measure,lintegral_add_measure,lintegral_smul_measure,
    lintegral_smul_measure,lintegral_smul_measure,lintegral_dirac,lintegral_dirac,
    ordinary_embedding.lintegral_map]
  rfl

theorem testError_pair (a : Weights) {T : Set G} (r : ConditionalRule) (t : T) (s : G) :
    a.p + a.v ≤ testError a r (t.val-s) t.val (.inl t) +
      testError (T := T) a r (t.val-s) t.val (.inr s) := by
  classical
  let L (h : Target T) (z : Input) := r.loss (t.val-s) t.val z (targetLabel h z)
  change _ ≤ (if AEMeasurable (L (.inl t) ∘ ordinary) haar then
    ∫⁻ z, L (.inl t) z ∂inputLaw a else 1) +
    (if AEMeasurable (L (.inr s) ∘ ordinary) haar then
    ∫⁻ z, L (.inr s) z ∂inputLaw a else 1)
  by_cases hl : AEMeasurable (L (.inl t) ∘ ordinary) haar
  · by_cases hr : AEMeasurable (L (.inr s) ∘ ordinary) haar
    · rw [if_pos hl,if_pos hr,lintegral_inputLaw,lintegral_inputLaw]
      have hMarker : 1 ≤ L (.inl t) marker + L (.inr s) marker := by
        apply r.separates
        rw [targetLabel_marker,targetLabel_marker]
        exact fun he => (by decide : (1:Fin 4) ≠ 2) (congrArg Prod.fst he)
      have hAe : ∀ᵐ z ∂haar, z ≠ t.val-s := by
        apply ae_iff.mpr
        have he : {z : G | ¬z ≠ t.val-s} = {t.val-s} := by
          ext z
          simp
        rw [he,haar_singleton]
      have hCircle : 1 ≤
          (∫⁻ z, L (.inl t) (ordinary z) ∂haar) + (∫⁻ z, L (.inr s) (ordinary z) ∂haar) := by
        have hl' : AEMeasurable (fun z => L (.inl t) (ordinary z)) haar := hl
        rw [← lintegral_add_left' hl']
        calc
          1 = ∫⁻ _ : G, (1 : ℝ≥0∞) ∂haar := by simp
          _ ≤ _ := lintegral_mono_ae (hAe.mono (fun z hz => by
            apply r.separates
            rw [targetLabel_ordinary,targetLabel_ordinary]
            intro he
            have h : t.val = z+s := congrArg Prod.snd he
            exact hz ((eq_sub_iff_add_eq).mpr h.symm)))
      calc
        a.p + a.v = a.p * 1 + a.v * 1 := by simp
        _ ≤ a.p * (L (.inl t) marker + L (.inr s) marker) +
            a.v * ((∫⁻ z, L (.inl t) (ordinary z) ∂haar) + (∫⁻ z, L (.inr s) (ordinary z) ∂haar)) :=
          add_le_add (mul_le_mul_right hMarker _) (mul_le_mul_right hCircle _)
        _ ≤ _ := by
          simp only [mul_add]
          rw [show (a.w * L (.inl t) anchor + a.p * L (.inl t) marker +
                a.v * (∫⁻ z, L (.inl t) (ordinary z) ∂haar)) +
              (a.w * L (.inr s) anchor + a.p * L (.inr s) marker +
                a.v * (∫⁻ z, L (.inr s) (ordinary z) ∂haar)) =
              (a.p * L (.inl t) marker + a.p * L (.inr s) marker +
              (a.v * (∫⁻ z, L (.inl t) (ordinary z) ∂haar) +
                a.v * (∫⁻ z, L (.inr s) (ordinary z) ∂haar))) +
              (a.w * L (.inl t) anchor + a.w * L (.inr s) anchor) by abel]
          exact le_self_add
    · rw [if_neg hr]
      exact (p_add_v_le_one a).trans le_add_self
  · rw [if_neg hl]
    exact (p_add_v_le_one a).trans le_self_add

end

end LeanPapers.DirectSums.Risk.StandardCircle

