import LeanPapers.DirectSums.Risk.CofullProduct
import LeanPapers.DirectSums.Risk.FixedMarginalCofullSections
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Constant conditional losses and the same-transcript comparison. -/

namespace LeanPapers.DirectSums.Risk

open Set MeasureTheory Filter

namespace CofullIdeal

variable {α ι : Type*} [Fintype ι] (I : CofullIdeal α)

/-- Every real function measurable in the completed finite product is
almost everywhere constant. -/
theorem ae_const_real_of_product_aemeasurable {f : (ι → α) → ℝ}
    (hf : letI := I.space; AEMeasurable f (I.productMeasure ι)) :
    ∃ c : ℝ, f =ᵐ[I.productMeasure ι] fun _ => c := by
  letI := I.space
  let μ := I.productMeasure ι
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  let event (q : ℚ) := {x : ι → α | g x < (q : ℝ)}
  have he (q : ℚ) : MeasurableSet (event q) := hg measurableSet_Iio
  have hp (q : ℚ) : ∀ᵐ x ∂μ, g x < (q : ℝ) ↔ μ (event q) = 1 := by
    rcases I.productMeasure_eq_zero_or_one (he q).nullMeasurableSet with h | h
    · have ha : ∀ᵐ x ∂μ, x ∉ event q := (measure_eq_zero_iff_ae_notMem).mp h
      filter_upwards [ha] with x hx
      change ¬g x < (q : ℝ) at hx
      simp [hx,μ,h]
    · have ha : ∀ᵐ x ∂μ, x ∈ event q := (mem_ae_iff_prob_eq_one (he q)).mpr h
      filter_upwards [ha] with x hx
      change g x < (q : ℝ) at hx
      simp [hx,μ,h]
  have hAll : ∀ᵐ x ∂μ, ∀ q : ℚ, g x < (q : ℝ) ↔ μ (event q) = 1 := ae_all_iff.mpr hp
  obtain ⟨x₀,hx₀⟩ := hAll.exists
  refine ⟨g x₀,hf.ae_eq_mk.trans ?_⟩
  filter_upwards [hAll] with x hx
  change g x = g x₀
  apply le_antisymm
  · by_contra! h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact (not_lt_of_ge hq'.le) ((hx q).mpr ((hx₀ q).mp hq))
  · by_contra! h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact (not_lt_of_ge hq'.le) ((hx₀ q).mpr ((hx q).mp hq))

/-- An essentially constant completed-measurable loss attains its value
on an actual conull rectangle. -/
theorem const_real_on_full_rectangle {f : (ι → α) → ℝ}
    (hf : letI := I.space; AEMeasurable f (I.productMeasure ι)) :
    ∃ (c : ℝ) (U : ι → Set α), (∀ i, I.null (U i)ᶜ) ∧
      (∀ x ∈ univ.pi U, f x = c) ∧ f =ᵐ[I.productMeasure ι] fun _ => c := by
  letI := I.space
  obtain ⟨c,hc⟩ := I.ae_const_real_of_product_aemeasurable hf
  let S := {x | f x = c}
  have hzero : I.productMeasure ι Sᶜ = 0 := mem_ae_iff.mp hc
  have hSm : NullMeasurableSet S (I.productMeasure ι) := .of_compl (.of_null hzero)
  have hOne : I.productMeasure ι S = 1 := (prob_compl_eq_zero_iff₀ hSm).mp hzero
  obtain ⟨U,hU,hUS⟩ := I.full_product_contains_rectangle hSm hOne
  exact ⟨c,U,hU,hUS,hc⟩

end CofullIdeal

/-- The lower-bound comparison on the marker-free conditional training
law. If the two losses sum to at least one on identical repeated
transcripts, some constant or translation target has conditional
expected loss at least one half. -/
theorem fixedMarginal_cofull_conditional_loss
    {K L ι : Type} [AddCommGroup K] [AddCommGroup L] [Fintype ι]
    (hKlo : Cardinal.aleph0 < Cardinal.mk K) (hKhi : Cardinal.mk K ≤ Cardinal.aleph 1)
    (hL : Cardinal.aleph 1 < Cardinal.mk L)
    (lossConst : cofullConstantTargets K L → (ι → K × L) → ℝ)
    (lossTranslate : (K × L) → (ι → K × L) → ℝ) :
    let I := cofullSectionIdeal K L hL
    letI := I.space
    let μ := I.productMeasure ι
    (∀ t, AEMeasurable (lossConst t) μ) →
    (∀ s, AEMeasurable (lossTranslate s) μ) →
    (∀ t s x, x+s = t.val → 1 ≤ lossConst t (fun _ => x) + lossTranslate s (fun _ => x)) →
    (∃ t, (1 : ℝ)/2 ≤ ∫ z, lossConst t z ∂μ) ∨
      (∃ s, (1 : ℝ)/2 ≤ ∫ z, lossTranslate s z ∂μ) := by
  intro I μ hConst hTrans hSum
  letI := I.space
  choose u U hU hUval hUae using fun t => I.const_real_on_full_rectangle (hConst t)
  choose v V hV hVval hVae using fun s => I.const_real_on_full_rectangle (hTrans s)
  let Q t := ⋂ i, U t i
  let P s := ⋂ i, V s i
  have hInter (W : ι → Set (K × L)) (hW : ∀ i, I.null (W i)ᶜ) :
      CofullSmall (⋂ i, W i)ᶜ := by
    change I.null (⋂ i, W i)ᶜ
    apply (I.measure_eq_zero_iff _).mp
    rw [compl_iInter]
    exact measure_iUnion_null (fun i => (I.measure_eq_zero_iff _).mpr (hW i))
  obtain ⟨t,s,x,hQ,hP,he⟩ :=
    exists_cofull_same_transcript hKlo hKhi hL Q P
      (fun t => hInter _ (hU t)) (fun s => hInter _ (hV s))
  have hh := hSum t s x he
  rw [hUval t _ (fun i _ => mem_iInter.mp hQ i),
    hVval s _ (fun i _ => mem_iInter.mp hP i)] at hh
  by_cases h : (1 : ℝ)/2 ≤ u t
  · refine Or.inl ⟨t,?_⟩
    rw [integral_congr_ae (hUae t)]
    simpa using h
  · refine Or.inr ⟨s,?_⟩
    rw [integral_congr_ae (hVae s)]
    have hl : (1 : ℝ)/2 ≤ v s := by linarith
    simpa using hl

/-- A constant target and a translation target disagree off a singleton.
Consequently the two errors of any shared prediction sum to at least one
under the cofull measure. -/
theorem cofull_constant_translation_error_sum {K L : Type}
    [AddCommGroup K] [AddCommGroup L] (hL : Cardinal.aleph 1 < Cardinal.mk L)
    (predict : K × L → K × L) (t s : K × L) :
    let I := cofullSectionIdeal K L hL
    (1 : ℝ) ≤ (I.measure {x | predict x ≠ t}).toReal +
      (I.measure {x | predict x ≠ x+s}).toReal := by
  intro I
  letI := I.space
  let A := {x | predict x ≠ t}
  let B := {x | predict x ≠ x+s}
  have hSub : ({t-s} : Set (K × L))ᶜ ⊆ A ∪ B := by
    intro x hx
    by_cases h : predict x = t
    · refine Or.inr (fun he => hx ?_)
      change x = t-s
      rw [← h,he,add_sub_cancel_right]
    · exact Or.inl h
  have hOne : I.measure ({t-s} : Set (K × L))ᶜ = 1 := by
    apply I.measure_eq_one_of_compl_null
    rw [compl_compl]
    exact cofullSmall_singleton _
  have h := (measure_mono (μ := I.measure) hSub).trans (measure_union_le A B)
  rw [hOne] at h
  have hA : I.measure A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hB : I.measure B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hReal := (ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.add_ne_top.mpr ⟨hA,hB⟩)).mpr h
  rw [ENNReal.toReal_one,ENNReal.toReal_add hA hB] at hReal
  exact hReal

/-- For any admissible predictor on marker-free labeled samples, some
constant or translation target has expected ordinary-input error at
least one half. The two measurability assumptions are targetwise. -/
theorem fixedMarginal_cofull_marker_free_lower {K L ι : Type}
    [AddCommGroup K] [AddCommGroup L] [Fintype ι]
    (hKlo : Cardinal.aleph0 < Cardinal.mk K) (hKhi : Cardinal.mk K ≤ Cardinal.aleph 1)
    (hL : Cardinal.aleph 1 < Cardinal.mk L)
    (predict : (ι → (K × L) × (K × L)) → K × L → K × L) :
    let I := cofullSectionIdeal K L hL
    letI := I.space
    let μ := I.productMeasure ι
    let C (t : cofullConstantTargets K L) (z : ι → K × L) :=
      (I.measure {x | predict (fun i => (z i,t.val)) x ≠ t.val}).toReal
    let R (s : K × L) (z : ι → K × L) :=
      (I.measure {x | predict (fun i => (z i,z i+s)) x ≠ x+s}).toReal
    (∀ t, AEMeasurable (C t) μ) → (∀ s, AEMeasurable (R s) μ) →
    (∃ t, (1 : ℝ)/2 ≤ ∫ z, C t z ∂μ) ∨ (∃ s, (1 : ℝ)/2 ≤ ∫ z, R s z ∂μ) := by
  intro I μ C R hC hR
  refine fixedMarginal_cofull_conditional_loss hKlo hKhi hL C R hC hR (fun t s x he => ?_)
  dsimp only [C,R]
  rw [he]
  exact cofull_constant_translation_error_sum hL _ t.val s


end LeanPapers.DirectSums.Risk
