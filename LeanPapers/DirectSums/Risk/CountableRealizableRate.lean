import LeanPapers.DirectSums.Risk.MeasurableRealizableOneInclusion
import LeanPapers.DirectSums.Risk.CountableDomainLossCore
import LeanPapers.DirectSums.Risk.MeasureRiskRestriction
import LeanPapers.DirectSums.Risk.RealizableRate

/-! The realizable direct sum for countable discrete spaces. Each distribution
is an arbitrary probability measure on whole input rows. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [MeasurableSpace X]

/-- Actual iid realizable loss, with draw zero held out for testing. -/
def measuredRealizableLoss {n : ℕ} (μ : Measure X) (h : X → Y) (A : Learner X Y n) : ℝ :=
  ∫ x : Fin (n+1) → X, error (A (fun i => (x i.succ,h (x i.succ))) (x 0)) (h (x 0))
    ∂Measure.pi (fun _ => μ)

/-- Attainable distribution-free risk bounds with deterministic measurable learners. -/
def measuredRealizableBounds [MeasurableSpace Y] (H : Set (X → Y)) (n : ℕ) : Set ℝ :=
  {v | ∃ A : Learner X Y n, Measurable (fun z : LabeledSample X Y n × X => A z.1 z.2) ∧
    ∀ (μ : Measure X), IsProbabilityMeasure μ → ∀ h ∈ H, measuredRealizableLoss μ h A ≤ v}

def measuredRealizableRisk [MeasurableSpace Y] (H : Set (X → Y)) (n : ℕ) : ℝ :=
  sInf (measuredRealizableBounds H n)

private theorem measuredRealizableLoss_nonneg {n : ℕ} (μ : Measure X) (h : X → Y) (A : Learner X Y n) :
    0 ≤ measuredRealizableLoss μ h A :=
  integral_nonneg (fun _ => error_nonneg _ _)

private theorem measuredRealizableLoss_le_one {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (h : X → Y) (A : Learner X Y n) : measuredRealizableLoss μ h A ≤ 1 := by
  unfold measuredRealizableLoss
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_mono_of_nonneg (μ := Measure.pi (fun _ : Fin (n+1) => μ))
      (ae_of_all _ (fun _ => error_nonneg _ _)) (integrable_const (1 : ℝ))
      (ae_of_all _ (fun _ => error_le_one _ _)))

variable [MeasurableSpace Y]

private theorem measuredRealizableBounds_one [Nonempty Y] (H : Set (X → Y)) (n : ℕ) :
    1 ∈ measuredRealizableBounds H n := by
  refine ⟨fun _ _ => Classical.choice ‹Nonempty Y›, measurable_const, fun μ hμ h _ => ?_⟩
  letI := hμ
  exact measuredRealizableLoss_le_one μ h _

private theorem measuredRealizableBounds_nonneg [Nonempty X] {H : Set (X → Y)} (hH : H.Nonempty)
    {n : ℕ} {v : ℝ} (hv : v ∈ measuredRealizableBounds H n) : 0 ≤ v := by
  obtain ⟨h,hh⟩ := hH
  obtain ⟨A,_,hA⟩ := hv
  exact (measuredRealizableLoss_nonneg _ h A).trans (hA (Measure.dirac (Classical.choice ‹Nonempty X›)) inferInstance h hh)

private theorem measuredRealizableBounds_bddBelow [Nonempty X] {H : Set (X → Y)} (hH : H.Nonempty) (n : ℕ) :
    BddBelow (measuredRealizableBounds H n) :=
  ⟨0,fun _ h => measuredRealizableBounds_nonneg hH h⟩

private theorem measuredRealizableRisk_le_one [Nonempty X] [Nonempty Y] {H : Set (X → Y)}
    (hH : H.Nonempty) (n : ℕ) : measuredRealizableRisk H n ≤ 1 :=
  csInf_le (measuredRealizableBounds_bddBelow hH n) (measuredRealizableBounds_one H n)

variable [Countable X] [Countable Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

private theorem countable_nonneg_le_integrable {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Countable Z] (μ : Measure Z) [IsFiniteMeasure μ] (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_of_countable f).aestronglyMeasurable
    (ae_of_all μ (fun z => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hf z).1] using (hf z).2))

omit [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y] in
/-- The product learner applies one marginal learner to each coordinate. The
joint distribution within a row need not be a product. -/
theorem measuredRealizableLoss_power_le {n r : ℕ} (μ : Measure (Fin r → X))
    [IsProbabilityMeasure μ] (h : Fin r → X → Y) (A : Learner X Y n) :
    measuredRealizableLoss μ (fun x i => h i (x i))
      (fun s x i => A (fun t => ((s t).1 i,(s t).2 i)) (x i)) ≤
    ∑ i, measuredRealizableLoss (μ.map fun x => x i) (h i) A := by
  let p := Measure.pi (fun _ : Fin (n+1) => μ)
  let loss (i : Fin r) (a : Fin (n+1) → Fin r → X) :=
    error (A (fun t => (a t.succ i,h i (a t.succ i))) (a 0 i)) (h i (a 0 i))
  have hI (i : Fin r) : Integrable (loss i) p :=
    countable_nonneg_le_integrable p _ (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩)
  have hbound :
      measuredRealizableLoss μ (fun x i => h i (x i))
        (fun s x i => A (fun t => ((s t).1 i,(s t).2 i)) (x i)) ≤
        ∫ a, ∑ i, loss i a ∂p := by
    apply integral_mono
    · exact countable_nonneg_le_integrable p _ (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩)
    · exact integrable_finset_sum Finset.univ (fun i _ => hI i)
    · intro a
      change error (fun i => A (fun t => (a t.succ i, h i (a t.succ i))) (a 0 i))
        (fun i => h i (a 0 i)) ≤ ∑ i, loss i a
      exact error_pi_le_sum _ _
  rw [integral_finset_sum Finset.univ (fun i _ => hI i)] at hbound
  refine hbound.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
  let f : (Fin (n+1) → X) → ℝ := fun a =>
    error (A (fun t => (a t.succ,h i (a t.succ))) (a 0)) (h i (a 0))
  let projection (a : Fin (n+1) → Fin r → X) (j : Fin (n+1)) := a j i
  have hproj : Measurable projection := measurable_of_countable _
  have hmap : p.map projection = Measure.pi (fun _ : Fin (n+1) => μ.map fun x => x i) :=
    Measure.pi_map_pi (fun _ => (measurable_pi_apply i).aemeasurable)
  change (∫ a, f (projection a) ∂p) = ∫ a, f a ∂Measure.pi (fun _ : Fin (n+1) => μ.map fun x => x i)
  rw [← hmap, integral_map hproj.aemeasurable (measurable_of_countable f).aestronglyMeasurable]

theorem countableRealizableRisk_power_upper [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} (hH : H.Nonempty) (n r : ℕ) :
    measuredRealizableRisk (conceptPower H r) n ≤ min 1 ((r : ℝ) * measuredRealizableRisk H n) := by
  let w := measuredRealizableRisk H n
  let v := measuredRealizableRisk (conceptPower H r) n
  have hv (a : ℝ) (ha : a ∈ measuredRealizableBounds (conceptPower H r) n) : v ≤ a :=
    csInf_le (measuredRealizableBounds_bddBelow (conceptPower_nonempty hH r) n) ha
  apply le_min (measuredRealizableRisk_le_one (conceptPower_nonempty hH r) _)
  by_contra! hstrict
  have hr : 0 < (r : ℝ)+1 := by positivity
  let δ := (v-(r:ℝ)*w)/((r:ℝ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hstrict) hr
  have ht : sInf (measuredRealizableBounds H n) < w+δ := by change w < w+δ; linarith
  obtain ⟨a, ⟨A,_,hA⟩, ha⟩ := exists_lt_of_csInf_lt ⟨1,measuredRealizableBounds_one H n⟩ ht
  have hpower : (r:ℝ)*a ∈ measuredRealizableBounds (conceptPower H r) n := by
    refine ⟨fun s x i => A (fun t => ((s t).1 i,(s t).2 i)) (x i), measurable_of_countable _, ?_⟩
    rintro μ hμ _ ⟨h,hh,rfl⟩
    letI := hμ
    refine (measuredRealizableLoss_power_le μ h A).trans ?_
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
      (f := fun i => measuredRealizableLoss (μ.map fun x => x i) (h i) A) (g := fun _ => a)
      (fun i _ => hA _ (Measure.isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable) _ (hh i)))
  have hm := mul_le_mul_of_nonneg_left ha.le (show 0 ≤ (r : ℝ) by positivity)
  have he : δ*((r : ℝ)+1) = v-(r : ℝ)*w := div_mul_cancel₀ _ hr.ne'
  linarith [hv _ hpower]

/-- The exceptional identification rule is jointly measurable on countable
inputs and labels, and predicts any realized label after one example. -/
theorem countableRealizableRisk_eq_zero_of_identifiable [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} (hH : H.Nonempty) (n : ℕ)
    (hid : ∀ {f g : X → Y}, f ∈ H → g ∈ H → ∀ x, f x = g x → f = g) :
    measuredRealizableRisk H (n+1) = 0 := by
  let A : Learner X Y (n+1) := fun s =>
    if h : ∃ g ∈ H, g (s 0).1 = (s 0).2 then h.choose else fun _ => Classical.choice ‹Nonempty Y›
  have hz : 0 ∈ measuredRealizableBounds H (n+1) := by
    refine ⟨A,measurable_of_countable _,fun μ _ h hh => ?_⟩
    have he (x : Fin (n+2) → X) : A (fun i => (x i.succ,h (x i.succ))) = h := by
      unfold A
      split
      · rename_i h'
        exact hid h'.choose_spec.1 hh _ h'.choose_spec.2
      · rename_i h'
        exact (h' ⟨h,hh,rfl⟩).elim
    simp [measuredRealizableLoss,he,error]
  exact le_antisymm (csInf_le (measuredRealizableBounds_bddBelow hH _) hz)
    (le_csInf ⟨0,hz⟩ (fun _ ha => measuredRealizableBounds_nonneg hH ha))

/-- The unrestricted discrete PMF formulation gives the same attainable
bounds as the formulation with actual iid probability measures. -/
theorem measuredRealizableBounds_iff_pmf {H : Set (X → Y)} {v : ℝ} (n : ℕ) :
    v ∈ measuredRealizableBounds H n ↔
      ∃ A : Learner X Y n, ∀ p : PMF X, ∀ h ∈ H, measuredRealizableLoss p.toMeasure h A ≤ v := by
  constructor
  · rintro ⟨A,_,hA⟩
    exact ⟨A,fun p => hA p.toMeasure inferInstance⟩
  · rintro ⟨A,hA⟩
    refine ⟨A,measurable_of_countable _,fun μ hμ h hh => ?_⟩
    letI := hμ
    simpa only [Measure.toPMF_toMeasure] using hA μ.toPMF h hh

theorem countableRealizableRisk_identifiable_power [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} (hH : H.Nonempty) (n r : ℕ)
    (hid : ∀ {f g : X → Y}, f ∈ H → g ∈ H → ∀ x, f x = g x → f = g) :
    measuredRealizableRisk (conceptPower H r) (n+1) = 0 :=
  countableRealizableRisk_eq_zero_of_identifiable (conceptPower_nonempty hH r) n
    (conceptPower_identifiable H r hid)

theorem countableRealizableRisk_le_twice_ds_div_succ [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} (hH : H.Nonempty) {d : ℕ} (hD : DS.AtMost H 1 d) (n : ℕ) :
    measuredRealizableRisk H n ≤ 2*(d : ℝ)/((n : ℝ)+1) := by
  letI : MeasurableEq Y := ⟨(Set.to_countable _).measurableSet⟩
  obtain ⟨A,hmeas,hA⟩ := exists_measurable_realizableLearner_le_twice_ds_div_succ
    hH (fun f _ => measurable_of_countable f) (hasCountableLossCore_of_countable H) hD n
  exact csInf_le (measuredRealizableBounds_bddBelow hH _) ⟨A,hmeas,hA⟩

omit [Countable X] [Countable Y] [MeasurableSingletonClass Y] in
/-- Restrict any ambient learner to a finite realized trace. Each finite
training law is pushed forward to an actual iid ambient training law. -/
private theorem finiteRealizableRisk_le_measured {U V : Type*} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    {T : Set (U → V)} {H : Set (X → Y)} [Nonempty X] [Nonempty Y] (hT : T.Nonempty)
    (ix : U → X) (iy : V ↪ Y) (hfit : ∀ t ∈ T, ∃ h ∈ H, ∀ a : U, iy (t a) = h (ix a)) (n : ℕ) :
    distributionFreeRealizableRisk T n ≤ measuredRealizableRisk H n := by
  letI : MeasurableSpace U := ⊤
  letI : MeasurableSingletonClass U := ⟨fun _ => trivial⟩
  apply le_csInf ⟨1,measuredRealizableBounds_one H n⟩
  rintro v ⟨A,_,hA⟩
  let B : Learner U V n := fun s x => Function.invFun iy (A (fun i => (ix (s i).1,iy (s i).2)) (ix x))
  have hproj (y : Y) (a : V) : error (Function.invFun iy y) a ≤ error y (iy a) := by
    by_cases he : y = iy a
    · rw [he,Function.leftInverse_invFun iy.injective a]
      simp [error]
    · simpa [error,he] using error_le_one (Function.invFun iy y) a
  apply csInf_le
  · obtain ⟨t,ht⟩ := hT
    let p := Law.point (Classical.choice ‹Nonempty U›)
    refine ⟨0,?_⟩
    rintro v ⟨A,hA⟩
    exact ((Law.pi _).expect_nonneg _ (fun _ => (graphLaw p t).expect_nonneg _ (fun _ => error_nonneg _ _))).trans
      (hA p t ht)
  · refine ⟨B,fun p t ht => ?_⟩
    obtain ⟨h,hh,hmatch⟩ := hfit t ht
    let μ₀ := (finiteLawPMF p).toMeasure
    let μ := μ₀.map ix
    have hix : Measurable ix := measurable_of_countable _
    have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hix.aemeasurable
    let F (a : Fin (n+1) → X) :=
      error (A (fun j => (a j.succ,h (a j.succ))) (a 0)) (h (a 0))
    let incPath (a : Fin (n+1) → U) := fun i => ix (a i)
    have hmap : (Measure.pi (fun _ : Fin (n+1) => μ₀)).map incPath = Measure.pi (fun _ : Fin (n+1) => μ) :=
      Measure.pi_map_pi (fun _ => hix.aemeasurable)
    let range : Set (Fin (n+1) → X) := Set.range incPath
    have hrange : range.Countable := Set.countable_range _
    have hF : Measurable (range.indicator F) :=
      measurable_const.measurable_of_countable_ne (hrange.mono (fun a ha => by
        by_contra hn
        exact ha (Set.indicator_of_notMem hn _).symm))
    have hAE : ∀ᵐ a ∂(Measure.pi (fun _ : Fin (n+1) => μ₀)).map incPath, a ∈ range :=
      (ae_map_iff (measurable_of_countable incPath).aemeasurable hrange.measurableSet).2
        (ae_of_all _ fun a => ⟨a,rfl⟩)
    have hFM : AEStronglyMeasurable F ((Measure.pi (fun _ : Fin (n+1) => μ₀)).map incPath) :=
      hF.aestronglyMeasurable.congr (hAE.mono (fun a ha => Set.indicator_of_mem ha _))
    have hle : realizableLoss p t B ≤ measuredRealizableLoss μ h A := by
      change realizableLoss p t B ≤ ∫ a, F a ∂Measure.pi (fun _ : Fin (n+1) => μ)
      rw [← hmap, integral_map (measurable_of_countable incPath).aemeasurable hFM,
        finiteLaw_iid_integral p (n+1)]
      rw [Law.expect_iid_insert p 0, realizableLoss_eq]
      apply (Law.pi _).expect_mono
      intro s
      apply p.expect_mono
      intro x
      simp only [incPath,F,B,Fin.insertNth_zero',Fin.cons_zero,Fin.cons_succ,← hmatch]
      exact hproj _ _
    exact hle.trans (hA μ hμ h hh)

omit [Countable X] [Countable Y] [MeasurableSingletonClass Y] in
/-- The finite anchored trace lower bound transfers to all countable
discrete input distributions and their pushforwards into measurable spaces. -/
theorem measuredRealizableRisk_anchored_cube_lower [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} {m n : ℕ} {C : Finset (Fin m → Y)} (hC : DS.Cube 1 C)
    (hm : 0 < m) (point : Option (Fin m) → X) (anchorLabel : Y)
    (hreal : ∀ a ∈ C, ∃ h ∈ H, h (point none) = anchorLabel ∧ ∀ i, h (point (some i)) = a i) :
    (m : ℝ)/(8*(max m n : ℕ)) ≤ measuredRealizableRisk H n := by
  let labels := insert anchorLabel (C.biUnion (fun a => Finset.univ.image a))
  let V := ↥labels
  let y₀ : V := ⟨anchorLabel, Finset.mem_insert_self _ _⟩
  letI : Nonempty V := ⟨y₀⟩
  let row (a : ↥C) (i : Fin m) : V :=
    ⟨a.val i, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨a.val,a.property,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)⟩
  let rows := Finset.univ.image row
  have hrow (a : ↥C) : row a ∈ rows := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hinj : Function.Injective row := fun a b he =>
    Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun he i)))
  have hc : DS.Cube 1 rows := by
    obtain ⟨a,ha⟩ := hC.nonempty
    refine ⟨⟨row ⟨a,ha⟩,hrow _⟩,?_⟩
    intro q hq i
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v,hv,hs⟩ := hC.fiber c.val c.property i
    let lift (j : Fin 2) : ↥C := ⟨v j,(hs j).1⟩
    exact ⟨row ∘ lift,hinj.comp (fun a b he => hv (congrArg Subtype.val he)),
      fun j => ⟨hrow _,fun k hk => Subtype.ext ((hs j).2 k hk)⟩⟩
  let T : Set (Option (Fin m) → V) := Set.range (fun a : ↥C => fun i => i.elim y₀ (row a))
  have hfit (t : Option (Fin m) → V) (ht : t ∈ T) : ∃ h ∈ H, ∀ i, (t i).val = h (point i) := by
    obtain ⟨a,rfl⟩ := ht
    obtain ⟨h,hh,hzero,haxis⟩ := hreal a.val a.property
    exact ⟨h,hh,fun i => Option.casesOn i hzero.symm (fun j => (haxis j).symm)⟩
  have hT : T.Nonempty := by obtain ⟨a,ha⟩ := hC.nonempty; exact ⟨_,⟨⟨a,ha⟩,rfl⟩⟩
  refine (distributionFreeRealizableRisk_anchored_cube_lower (H := T) (n := n) hc hm id y₀ ?_).trans
    (finiteRealizableRisk_le_measured hT point ⟨Subtype.val,Subtype.val_injective⟩ hfit n)
  intro a ha
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨fun i => i.elim y₀ (row c),⟨c,rfl⟩,rfl,fun _ => rfl⟩

omit [Countable X] [Countable Y] [MeasurableSingletonClass Y] in
theorem measuredRealizableRisk_power_anchored_cube_lower [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} {m n r : ℕ} {C : Finset (Fin m → Y)} (hC : DS.Cube 1 C)
    (hm : 0 < m) (hr : 0 < r) (point : Option (Fin m) → X) (anchorLabel : Y)
    (hreal : ∀ a ∈ C, ∃ h ∈ H, h (point none) = anchorLabel ∧ ∀ i, h (point (some i)) = a i) :
    ((r*m : ℕ) : ℝ)/(8*(max (r*m) n : ℕ)) ≤ measuredRealizableRisk (conceptPower H r) n := by
  obtain ⟨_,p,hcube,hlift⟩ := exists_anchoredCube_power (r := r) hC point anchorLabel hreal
  exact measuredRealizableRisk_anchored_cube_lower hcube (Nat.mul_pos hr hm) p (fun _ => anchorLabel) hlift

omit [Countable X] [Countable Y] [MeasurableSingletonClass Y] in
theorem measuredRealizableRisk_power_lower_of_hasDim [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} {m n r : ℕ} (hm : 0 < m) (hr : 0 < r) (hd : DS.HasDim H 1 (m+1)) :
    ((r*m : ℕ) : ℝ)/(8*(max (r*m) n : ℕ)) ≤ measuredRealizableRisk (conceptPower H r) n := by
  obtain ⟨x₀,y₀,x,C,hC,hreal⟩ := hd.pin
  exact measuredRealizableRisk_power_anchored_cube_lower hC hm hr (fun q => q.elim x₀ x) y₀ (by
    intro a ha
    obtain ⟨f,⟨hf,hanchor⟩,haxis⟩ := hreal a ha
    exact ⟨f,hf,hanchor,fun i => (haxis i).symm⟩)

omit [Countable X] [Countable Y] [MeasurableSingletonClass Y] in
theorem measuredRealizableRisk_power_lower_of_agree_disagree [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H)
    (anchor varied : X) (hEq : f anchor = g anchor) (hNe : f varied ≠ g varied)
    (n r : ℕ) (hr : 0 < r) :
    (r : ℝ)/(8*(max r n : ℕ)) ≤ measuredRealizableRisk (conceptPower H r) n := by
  let row (i : Fin 2) : Fin 1 → Y := fun _ => if i = 0 then f varied else g varied
  let C := Finset.univ.image row
  have hrow : Function.Injective row := by
    intro i j h
    have he := congrFun h 0
    fin_cases i <;> fin_cases j <;> simp_all [row]
  have hcube : DS.Cube 1 C := by
    refine ⟨⟨row 0,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,?_⟩
    intro a _ i
    refine ⟨row,hrow,fun t => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩⟩
    intro j hj
    exact (hj (Subsingleton.elim j i)).elim
  let point (i : Option (Fin 1)) : X := i.elim anchor (fun _ => varied)
  have hreal : ∀ a ∈ C, ∃ h ∈ H, h (point none) = f anchor ∧ ∀ i, h (point (some i)) = a i := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    fin_cases i
    · exact ⟨f,hf,rfl,fun _ => by simp [point,row]⟩
    · exact ⟨g,hg,hEq.symm,fun _ => by simp [point,row]⟩
  simpa only [Nat.mul_one] using
    measuredRealizableRisk_power_anchored_cube_lower hcube (by decide) hr point (f anchor) hreal

omit [Countable X] [Countable Y] [MeasurableSingletonClass Y] in
/-- In a measurable input space the finite anchored witnesses give the same
positive-DS lower rate. -/
theorem measuredRealizableRisk_power_rate_lower_of_agree_disagree [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} {d n r : ℕ} (hD : DS.Exact H 1 d)
    {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (anchor varied : X)
    (hEq : f anchor = g anchor) (hNe : f varied ≠ g varied) (hn : 0 < n) (hr : 0 < r) :
    (1/16 : ℝ)*min 1 ((r:ℝ)*(d:ℝ)/(n:ℝ)) ≤ measuredRealizableRisk (conceptPower H r) n := by
  have hn' : 0 < (n:ℝ) := by positivity
  by_cases hd : 2 ≤ d
  · let m := d-1
    have hm : 0 < m := by dsimp [m]; omega
    have he : m+1 = d := by dsimp [m]; omega
    have hc : DS.HasDim H 1 (m+1) := he ▸ hD.1
    have hlow := measuredRealizableRisk_power_lower_of_hasDim (n := n) hm hr hc
    have hScaled : (1/8 : ℝ)*min 1 (((r*m : ℕ):ℝ)/(n:ℝ)) ≤
        measuredRealizableRisk (conceptPower H r) n := by
      rw [← ratio_max_eq_min (m := r*m) hn]
      convert hlow using 1
      ring
    have hdbl : (d:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show d ≤ 2*m by omega)
    have hArg : (r:ℝ)*(d:ℝ)/(n:ℝ) ≤ 2*(((r*m : ℕ):ℝ)/(n:ℝ)) := by
      rw [← mul_div_assoc,Nat.cast_mul]
      exact div_le_div_of_nonneg_right
        (by simpa [mul_left_comm] using mul_le_mul_of_nonneg_left hdbl (show 0 ≤ (r:ℝ) by positivity)) hn'.le
    have hdblMin := truncation_double_le _ _ hArg
    linarith
  · have hlow := measuredRealizableRisk_power_lower_of_agree_disagree hf hg anchor varied hEq hNe n r hr
    have hScaled : (1/8 : ℝ)*min 1 ((r:ℝ)/(n:ℝ)) ≤
        measuredRealizableRisk (conceptPower H r) n := by
      rw [← ratio_max_eq_min (m := r) hn]
      convert hlow using 1
      ring
    have hd' : (d:ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd' (show 0 ≤ (r:ℝ) by positivity)) hn'.le
    have hc := min_le_min_left (1 : ℝ) h
    rw [mul_one] at hc
    have hnonneg : 0 ≤ min 1 ((r:ℝ)/(n:ℝ)) := le_min zero_le_one (by positivity)
    linarith

/-- Finite positive DS dimension gives the saturated repeated-risk rate
unless one example identifies every target. -/
theorem countableRealizableRisk_power_rate_of_agree_disagree [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} {d n r : ℕ} (hD : DS.Exact H 1 d)
    {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (anchor varied : X)
    (hEq : f anchor = g anchor) (hNe : f varied ≠ g varied) (hn : 0 < n) (hr : 0 < r) :
    (1/16 : ℝ)*min 1 ((r:ℝ)*(d:ℝ)/(n:ℝ)) ≤ measuredRealizableRisk (conceptPower H r) n ∧
    measuredRealizableRisk (conceptPower H r) n ≤ 2*min 1 ((r:ℝ)*(d:ℝ)/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hbase : measuredRealizableRisk H n ≤ 2*(d:ℝ)/(n:ℝ) :=
    (countableRealizableRisk_le_twice_ds_div_succ ⟨f,hf⟩ hD.2 n).trans
      (div_le_div_of_nonneg_left (by positivity) hn' (by linarith))
  constructor
  · exact measuredRealizableRisk_power_rate_lower_of_agree_disagree hD hf hg anchor varied hEq hNe hn hr
  · refine (countableRealizableRisk_power_upper ⟨f,hf⟩ n r).trans (truncation_double_le _ _ ?_)
    calc
      (r:ℝ)*measuredRealizableRisk H n ≤ (r:ℝ)*(2*(d:ℝ)/(n:ℝ)) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = 2*((r:ℝ)*(d:ℝ)/(n:ℝ)) := by ring

omit [Countable X] [Countable Y] [MeasurableSingletonClass Y] in
/-- Infinite ordinary DS dimension forces constant realizable risk for all
positive sample sizes and nonempty repetitions. -/
theorem countableRealizableRisk_power_infiniteDS [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} (hH : H.Nonempty) {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hInf : ∀ m, DS.HasDim H 1 m) :
    (1/8 : ℝ) ≤ measuredRealizableRisk (conceptPower H r) n ∧
    measuredRealizableRisk (conceptPower H r) n ≤ 1 := by
  have h := measuredRealizableRisk_power_lower_of_hasDim (n := n) hn hr (hInf (n+1))
  have he : max (r*n) n = r*n := max_eq_left (by nlinarith only [Nat.mul_le_mul_right n hr])
  rw [he] at h
  have hpos : ((r*n : ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hr hn).ne'
  refine ⟨?_,measuredRealizableRisk_le_one (conceptPower_nonempty hH r) n⟩
  convert h using 1
  field_simp

omit [MeasurableSpace X] [MeasurableSpace Y] [Countable X] [Countable Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
theorem hasDim_all_of_no_finite_exact {H : Set (X → Y)} (hH : H.Nonempty)
    (hFin : ¬ ∃ d, DS.Exact H 1 d) (m : ℕ) : DS.HasDim H 1 m := by
  by_contra hm
  have hb (j : ℕ) (hj : DS.HasDim H 1 j) : j ≤ m := by
    by_contra! h
    exact hm (hj.lowerLength (by omega))
  obtain ⟨f,hf⟩ := hH
  let row : Fin 0 → Y := Fin.elim0
  have hz : DS.HasDim H 1 0 := by
    refine ⟨⟨Fin.elim0,fun i => i.elim0⟩,{row},⟨⟨row,Finset.mem_singleton_self row⟩,?_⟩,?_⟩
    · intro _ _ i
      exact i.elim0
    · intro _ _
      exact ⟨f,hf,fun i => i.elim0⟩
  let d := Nat.findGreatest (DS.HasDim H 1) m
  exact hFin ⟨d,Nat.findGreatest_spec (Nat.zero_le _) hz,fun j hj => Nat.le_findGreatest (hb j hj) hj⟩

/-- Theorem 2.1 in the countable discrete model. The upper bound uses
arbitrary within-row dependence. The lower bound holds uniformly in the
sample size and number of tasks, including infinite DS dimension. -/
theorem countableRealizableRisk_power_comparison [Nonempty X] [Nonempty Y]
    {H : Set (X → Y)} (hH : H.Nonempty) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (1/32 : ℝ)*min 1 ((r:ℝ)*measuredRealizableRisk H n) ≤ measuredRealizableRisk (conceptPower H r) n ∧
    measuredRealizableRisk (conceptPower H r) n ≤ min 1 ((r:ℝ)*measuredRealizableRisk H n) := by
  refine ⟨?_,countableRealizableRisk_power_upper hH n r⟩
  by_cases hFin : ∃ d, DS.Exact H 1 d
  · obtain ⟨d,hd⟩ := hFin
    by_cases h : ∃ f ∈ H, ∃ g ∈ H, ∃ x, f x = g x ∧ f ≠ g
    · obtain ⟨f,hf,g,hg,x,hx,hne⟩ := h
      have hy : ∃ y, f y ≠ g y := by by_contra! he; exact hne (funext he)
      obtain ⟨y,hy⟩ := hy
      have hbound := (countableRealizableRisk_power_rate_of_agree_disagree hd hf hg x y hx hy hn hr).1
      have hbase := (countableRealizableRisk_le_twice_ds_div_succ hH hd.2 n).trans
        (div_le_div_of_nonneg_left (by positivity) (show 0 < (n:ℝ) by positivity) (by linarith))
      have hmul := mul_le_mul_of_nonneg_left hbase (show 0 ≤ (r:ℝ) by positivity)
      have hc := truncation_double_le ((r:ℝ)*measuredRealizableRisk H n) ((r:ℝ)*(d:ℝ)/(n:ℝ)) (by
        calc
          _ ≤ (r:ℝ)*(2*(d:ℝ)/(n:ℝ)) := hmul
          _ = _ := by ring)
      linarith
    · have hid : ∀ {f g : X → Y}, f ∈ H → g ∈ H → ∀ x, f x = g x → f = g := by
        intro f g hf hg x hx
        by_contra hne
        exact h ⟨f,hf,g,hg,x,hx,hne⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [countableRealizableRisk_eq_zero_of_identifiable hH j hid,
        countableRealizableRisk_identifiable_power hH j r hid]
      norm_num
  · have hs := (countableRealizableRisk_power_infiniteDS hH hn hr (hasDim_all_of_no_finite_exact hH hFin)).1
    have hm := min_le_left (1:ℝ) ((r:ℝ)*measuredRealizableRisk H n)
    linarith

end LeanPapers.DirectSums.Risk
