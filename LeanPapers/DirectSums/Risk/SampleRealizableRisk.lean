import LeanPapers.DirectSums.Risk.CountableRealizableRate
import LeanPapers.DirectSums.Risk.EmpiricalLawExtension

/-! The realizable direct sum for labeled laws whose finite IID samples
can be fitted almost surely. The realizing concept may depend on the sample. -/

open MeasureTheory Filter
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def FinSampleRealizable (H : Set (X → Y)) (μ : Measure (X × Y)) : Prop :=
  ∀ m : ℕ, ∀ᵐ s : Fin m → X × Y ∂Measure.pi (fun _ => μ),
    ∃ f ∈ H, ∀ i, (s i).2 = f (s i).1

private def sampleLoss {n : ℕ} (A : Learner X Y n) (s : Fin (n+1) → X × Y) : ℝ :=
  error (A (fun i => s i.succ) (s 0).1) (s 0).2

def sampleRealizableLoss {n : ℕ} (μ : Measure (X × Y)) (A : Learner X Y n) : ℝ :=
  ∫ s, sampleLoss A s ∂Measure.pi (fun _ : Fin (n+1) => μ)

def sampleRealizableBounds (H : Set (X → Y)) (n : ℕ) : Set ℝ :=
  {v | ∃ A : Learner X Y n, Measurable (fun z : LabeledSample X Y n × X => A z.1 z.2) ∧
    ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → FinSampleRealizable H μ → sampleRealizableLoss μ A ≤ v}

def sampleRealizableRisk (H : Set (X → Y)) (n : ℕ) : ℝ := sInf (sampleRealizableBounds H n)

theorem sampleRealizableBounds_one [Nonempty Y] (H : Set (X → Y)) (n : ℕ) :
    1 ∈ sampleRealizableBounds H n := by
  refine ⟨fun _ _ => Classical.choice ‹Nonempty Y›,measurable_const,fun μ hμ _ => ?_⟩
  letI := hμ
  unfold sampleRealizableLoss
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_mono_of_nonneg (μ := Measure.pi (fun _ : Fin (n+1) => μ))
      (ae_of_all _ (fun _ => error_nonneg _ _)) (integrable_const (1 : ℝ))
      (ae_of_all _ (fun _ => error_le_one _ _)))

variable [MeasurableSingletonClass X] [MeasurableEq Y]

private theorem finSampleRealizable_dirac (H : Set (X → Y)) (f : X → Y) (hf : f ∈ H) (x : X) :
    FinSampleRealizable H (Measure.dirac (x, f x)) := by
  intro m
  have h (i : Fin m) : ∀ᵐ s ∂Measure.pi (fun _ : Fin m => Measure.dirac (x,f x)), s i = (x,f x) := by
    have hp := measurePreserving_eval (fun _ : Fin m => Measure.dirac (x,f x)) i
    exact ae_of_ae_map (p := fun z => z = (x,f x)) hp.measurable.aemeasurable
      (by rw [hp.map_eq,ae_dirac_eq]; exact eventually_pure.mpr rfl)
  filter_upwards [ae_all_iff.mpr h] with s hs
  exact ⟨f,hf,fun i => by rw [hs i]⟩

theorem sampleRealizableBounds_nonneg [Nonempty X] {H : Set (X → Y)} (hH : H.Nonempty)
    {n : ℕ} {v : ℝ} (hv : v ∈ sampleRealizableBounds H n) : 0 ≤ v := by
  obtain ⟨f,hf⟩ := hH
  let x := Classical.choice ‹Nonempty X›
  obtain ⟨A,_,hA⟩ := hv
  exact (integral_nonneg (fun _ => error_nonneg _ _)).trans
    (hA (Measure.dirac (x,f x)) inferInstance (finSampleRealizable_dirac H f hf x))

theorem sampleRealizableBounds_bddBelow [Nonempty X] {H : Set (X → Y)} (hH : H.Nonempty) (n : ℕ) :
    BddBelow (sampleRealizableBounds H n) := ⟨0,fun _ hv => sampleRealizableBounds_nonneg hH hv⟩

theorem sampleRealizableRisk_le_one [Nonempty X] [Nonempty Y] {H : Set (X → Y)} (hH : H.Nonempty) (n : ℕ) :
    sampleRealizableRisk H n ≤ 1 := csInf_le (sampleRealizableBounds_bddBelow hH n) (sampleRealizableBounds_one H n)

omit [MeasurableSingletonClass X] in
private theorem measurable_sampleLoss {n : ℕ} {A : Learner X Y n}
    (hA : Measurable (fun z : LabeledSample X Y n × X => A z.1 z.2)) : Measurable (sampleLoss A) :=
  Measurable.ite (measurableSet_eq_fun
    (hA.comp ((measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ)).prodMk
      (measurable_fst.comp (measurable_pi_apply 0)))) (measurable_snd.comp (measurable_pi_apply 0)))
    measurable_const measurable_const

theorem sampleRealizableRisk_le_twice_ds_div_succ [Nonempty X] {H : Set (X → Y)} (hH : H.Nonempty)
    {d n : ℕ} (hRule : HasMeasurableOrderedOneInclusion H d n) :
    sampleRealizableRisk H n ≤ 2*(d : ℝ)/((n : ℝ)+1) := by
  obtain ⟨A,hA,hRisk⟩ := exists_measurable_realizableLearner_of_ordered_oneInclusion_rows hRule
  exact csInf_le (sampleRealizableBounds_bddBelow hH n) ⟨A,hA,fun μ hμ h => hRisk μ hμ (h (n+1))⟩

/-- One labeled example is enough when the identification map has a
measurable extension to all training observations and test inputs. -/
def HasMeasurableIdentification (H : Set (X → Y)) : Prop :=
  ∃ predict : X × Y × X → Y, Measurable predict ∧
    ∀ f ∈ H, ∀ x x', predict (x,f x,x') = f x'

theorem sampleRealizableRisk_identified [Nonempty X] {H : Set (X → Y)} (hH : H.Nonempty) (n : ℕ)
    (hEval : HasMeasurableIdentification H) : sampleRealizableRisk H (n+1) = 0 := by
  obtain ⟨predict,hM,hPred⟩ := hEval
  let A : Learner X Y (n+1) := fun s x => predict ((s 0).1,(s 0).2,x)
  have hA : Measurable (fun z : LabeledSample X Y (n+1) × X => A z.1 z.2) := by
    let first := (measurable_pi_apply 0).comp (measurable_fst : Measurable
      (Prod.fst : LabeledSample X Y (n+1) × X → LabeledSample X Y (n+1)))
    exact hM.comp ((measurable_fst.comp first).prodMk ((measurable_snd.comp first).prodMk measurable_snd))
  have hZero : 0 ∈ sampleRealizableBounds H (n+1) := by
    refine ⟨A,hA,fun μ _ h => ?_⟩
    have hErr : (sampleLoss A) =ᵐ[Measure.pi (fun _ : Fin (n+2) => μ)] (fun _ => 0) := by
      filter_upwards [h (n+2)] with s hs
      obtain ⟨f,hf,hfit⟩ := hs
      change error (predict ((s (Fin.succ 0)).1,(s (Fin.succ 0)).2,(s 0).1)) (s 0).2 = 0
      rw [hfit (Fin.succ 0),hfit 0,hPred f hf]
      simp [error]
    unfold sampleRealizableLoss
    rw [integral_congr_ae hErr,integral_zero]
  exact le_antisymm (csInf_le (sampleRealizableBounds_bddBelow hH _) hZero)
    (le_csInf ⟨0,hZero⟩ (fun _ hv => sampleRealizableBounds_nonneg hH hv))

omit [MeasurableSingletonClass X] in
instance finitePi_measurableEq (r : ℕ) : MeasurableEq (Fin r → Y) where
  measurableSet_diagonal := by
    rw [show Set.diagonal (Fin r → Y) = ⋂ i : Fin r, {z | z.1 i = z.2 i} by
      ext z
      simp [Set.diagonal,funext_iff]]
    exact MeasurableSet.iInter (fun i => measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd))

theorem sampleRealizableRisk_identified_power [Nonempty X] {H : Set (X → Y)} (hH : H.Nonempty)
    (n r : ℕ) (hEval : HasMeasurableIdentification H) : sampleRealizableRisk (conceptPower H r) (n+1) = 0 := by
  obtain ⟨predict,hM,hPred⟩ := hEval
  apply sampleRealizableRisk_identified (conceptPower_nonempty hH r) n
  refine ⟨fun z i => predict (z.1 i,z.2.1 i,z.2.2 i),measurable_pi_iff.mpr (fun i => ?_),?_⟩
  · exact hM.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
       ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  · rintro _ ⟨f,hf,rfl⟩ x x'
    funext i
    exact hPred (f i) (hf i) (x i) (x' i)

omit [MeasurableSingletonClass X] [MeasurableEq Y] in
private theorem iid_integral_map {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {k : ℕ} (μ : Measure Z) [IsProbabilityMeasure μ] {u : Z → W} (hu : Measurable u)
    {f : (Fin k → W) → ℝ} (hf : Measurable f) :
    (∫ q, f (u ∘ q) ∂Measure.pi (fun _ : Fin k => μ)) =
      ∫ q, f q ∂Measure.pi (fun _ : Fin k => μ.map u) := by
  have hM : Measurable (fun q : Fin k → Z => u ∘ q) :=
    measurable_pi_iff.mpr (fun i => hu.comp (measurable_pi_apply i))
  rw [← integral_map hM.aemeasurable hf.aestronglyMeasurable]
  change (∫ y, f y ∂Measure.map (fun (q : Fin k → Z) i => u (q i)) (Measure.pi (fun _ => μ))) = _
  rw [Measure.pi_map_pi (fun _ => hu.aemeasurable)]

omit [MeasurableSingletonClass X] [MeasurableEq Y] in
private theorem finSampleRealizable_of_ae_match {μ : Measure (X × Y)} [IsProbabilityMeasure μ]
    {H : Set (X → Y)} {f : X → Y} (hf : f ∈ H) (h : ∀ᵐ z ∂μ, z.2 = f z.1) :
    FinSampleRealizable H μ := by
  intro m
  have hMatch (i : Fin m) : ∀ᵐ s ∂Measure.pi (fun _ : Fin m => μ), (s i).2 = f (s i).1 := by
    have hp := measurePreserving_eval (fun _ : Fin m => μ) i
    exact ae_of_ae_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ h)
  filter_upwards [ae_all_iff.mpr hMatch] with s hs
  exact ⟨f,hf,hs⟩

omit [MeasurableSingletonClass X] in
theorem sampleMap_graph {H : Set (X → Y)} {f : X → Y} (hf : f ∈ H) (hMeas : Measurable f)
    (μ : Measure X) [IsProbabilityMeasure μ] : FinSampleRealizable H (μ.map fun x => (x,f x)) := by
  have hg : Measurable (fun x => (x,f x)) := measurable_id.prodMk hMeas
  letI := Measure.isProbabilityMeasure_map (μ := μ) hg.aemeasurable
  refine finSampleRealizable_of_ae_match hf ?_
  exact (ae_map_iff hg.aemeasurable (measurableSet_eq_fun measurable_snd (hMeas.comp measurable_fst))).mpr
    (ae_of_all _ (fun _ => rfl))

omit [MeasurableSingletonClass X] in
theorem sampleRealizableLoss_graph {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y}
    (hMeas : Measurable f) {A : Learner X Y n}
    (hA : Measurable (fun z : LabeledSample X Y n × X => A z.1 z.2)) :
    sampleRealizableLoss (μ.map fun x => (x,f x)) A = measuredRealizableLoss μ f A :=
  (iid_integral_map μ (measurable_id.prodMk hMeas) (measurable_sampleLoss hA)).symm

omit [MeasurableSingletonClass X] in
theorem measuredRealizableBounds_of_sampleRealizableBounds {H : Set (X → Y)} {n : ℕ} {v : ℝ}
    (hMeas : ∀ f ∈ H, Measurable f) (hv : v ∈ sampleRealizableBounds H n) :
    v ∈ measuredRealizableBounds H n := by
  obtain ⟨A,hA,hBound⟩ := hv
  refine ⟨A,hA,fun μ hμ f hf => ?_⟩
  letI := hμ
  rw [← sampleRealizableLoss_graph μ (hMeas f hf) hA]
  exact hBound _ (Measure.isProbabilityMeasure_map (measurable_id.prodMk (hMeas f hf)).aemeasurable)
    (sampleMap_graph hf (hMeas f hf) μ)

omit [MeasurableSingletonClass X] in
theorem measuredRealizableRisk_le_sampleRealizableRisk [Nonempty X] [Nonempty Y] {H : Set (X → Y)}
    (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f) (n : ℕ) :
    measuredRealizableRisk H n ≤ sampleRealizableRisk H n := by
  refine le_csInf ⟨1,sampleRealizableBounds_one H n⟩ (fun v hv => ?_)
  refine csInf_le ⟨0,?_⟩ (measuredRealizableBounds_of_sampleRealizableBounds hMeas hv)
  intro a ha
  obtain ⟨f,hf⟩ := hH
  obtain ⟨A,_,hA⟩ := ha
  let μ := Measure.dirac (Classical.choice ‹Nonempty X›)
  exact (integral_nonneg (fun _ => error_nonneg _ _)).trans (hA μ inferInstance f hf)

/-- Bounds valid for all almost surely realizable samples also apply to
their coordinate projections. Empirical resampling gives the same bound
without requiring the projection of a nonmeasurable trace set to be measurable. -/
private theorem sampleRealizableLoss_map_le {Z : Type*} [MeasurableSpace Z] {H : Set (X → Y)}
    {n : ℕ} {A : Learner X Y n} (hA : Measurable (fun z : LabeledSample X Y n × X => A z.1 z.2))
    {v : ℝ} (hBound : ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → FinSampleRealizable H μ →
      sampleRealizableLoss μ A ≤ v) (μ : Measure Z) [IsProbabilityMeasure μ] {u : Z → X × Y}
    (hu : Measurable u) (hFit : ∀ m : ℕ, ∀ᵐ q : Fin m → Z ∂Measure.pi (fun _ => μ),
      ∃ f ∈ H, ∀ i, (u (q i)).2 = f (u (q i)).1) : sampleRealizableLoss (μ.map u) A ≤ v := by
  let L := sampleLoss A
  have hL : Measurable L := measurable_sampleLoss hA
  unfold sampleRealizableLoss
  rw [← iid_integral_map μ hu hL]
  apply iid_integral_le_of_ae_empirical (fun q => L (u ∘ q))
    (hL.comp (measurable_pi_iff.mpr (fun i => hu.comp (measurable_pi_apply i))))
    (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩)
  intro M
  filter_upwards [hFit (M+1)] with q hq
  obtain ⟨f,hf,hmatch⟩ := hq
  let τ := uniformIndexLaw M
  let b := u ∘ q
  have hb : Measurable b := measurable_of_finite b
  change (∫ e : Fin (n+1) → Fin (M+1), L (b ∘ e) ∂Measure.pi (fun _ => τ)) ≤ v
  rw [iid_integral_map τ hb hL]
  haveI := Measure.isProbabilityMeasure_map (μ := τ) hb.aemeasurable
  apply hBound (τ.map b) inferInstance
  apply finSampleRealizable_of_ae_match hf
  have hRange : ∀ᵐ z ∂τ.map b, z ∈ Set.range b :=
    ae_map_mem_range b (Set.finite_range b).measurableSet τ
  filter_upwards [hRange] with _ hz
  obtain ⟨i,rfl⟩ := hz
  exact hmatch i

omit [MeasurableSingletonClass X] in
private theorem integrable_sampleLoss {n : ℕ} {A : Learner X Y n}
    (hA : Measurable (fun z : LabeledSample X Y n × X => A z.1 z.2))
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {f : Z → (Fin (n+1) → X × Y)} (hf : Measurable f) : Integrable (sampleLoss A ∘ f) μ :=
  (integrable_const (1 : ℝ)).mono' ((measurable_sampleLoss hA).comp hf).aestronglyMeasurable
    (ae_of_all _ (fun z => by
      change ‖error _ _‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (error_nonneg _ _)]
      exact error_le_one _ _))

/-- A coordinate learner using each task's marginal gives the union bound
for an arbitrary joint labeled distribution within each row. -/
theorem sampleRealizableRisk_power_upper [Nonempty X] [Nonempty Y] {H : Set (X → Y)}
    (hH : H.Nonempty) (n r : ℕ) :
    sampleRealizableRisk (conceptPower H r) n ≤ min 1 ((r : ℝ) * sampleRealizableRisk H n) := by
  let w := sampleRealizableRisk H n
  let v := sampleRealizableRisk (conceptPower H r) n
  have hv (a : ℝ) (ha : a ∈ sampleRealizableBounds (conceptPower H r) n) : v ≤ a :=
    csInf_le (sampleRealizableBounds_bddBelow (conceptPower_nonempty hH r) n) ha
  apply le_min (sampleRealizableRisk_le_one (conceptPower_nonempty hH r) _)
  by_contra! hstrict
  have hr : 0 < (r : ℝ)+1 := by positivity
  let δ := (v-(r:ℝ)*w)/((r:ℝ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hstrict) hr
  have hb : sInf (sampleRealizableBounds H n) < w+δ := by change w < w+δ; linarith
  obtain ⟨a, ⟨A,hA,hBound⟩, ha⟩ := exists_lt_of_csInf_lt ⟨1,sampleRealizableBounds_one H n⟩ hb
  let A' : Learner (Fin r → X) (Fin r → Y) n := fun s x i => A (fun j => ((s j).1 i,(s j).2 i)) (x i)
  have hA' : Measurable (fun z : LabeledSample (Fin r → X) (Fin r → Y) n × (Fin r → X) => A' z.1 z.2) := by
    apply measurable_pi_iff.mpr
    intro i
    refine hA.comp ((measurable_pi_iff.mpr (fun j => ?_)).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
    let jm := (measurable_pi_apply j).comp (measurable_fst : Measurable
      (Prod.fst : LabeledSample (Fin r → X) (Fin r → Y) n × (Fin r → X) → LabeledSample (Fin r → X) (Fin r → Y) n))
    exact ((measurable_pi_apply i).comp (measurable_fst.comp jm)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp jm))
  have hProduct : (r:ℝ)*a ∈ sampleRealizableBounds (conceptPower H r) n := by
    refine ⟨A',hA',fun μ hμ hFit => ?_⟩
    letI := hμ
    let P := Measure.pi (fun _ : Fin (n+1) => μ)
    let u (i : Fin r) (z : (Fin r → X) × (Fin r → Y)) : X × Y := (z.1 i,z.2 i)
    have hu (i : Fin r) : Measurable (u i) := ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
    let losses (i : Fin r) (q : Fin (n+1) → (Fin r → X) × (Fin r → Y)) := sampleLoss A (u i ∘ q)
    have hI (i : Fin r) : Integrable (losses i) P := integrable_sampleLoss hA P
      (measurable_pi_iff.mpr (fun j => (hu i).comp (measurable_pi_apply j)))
    have hUnion : sampleRealizableLoss μ A' ≤ ∫ q, ∑ i, losses i q ∂P := by
      exact integral_mono (integrable_sampleLoss hA' P measurable_id)
        (integrable_finset_sum Finset.univ (fun i _ => hI i))
        (fun q => error_pi_le_sum (A' (fun j => q j.succ) (q 0).1) (q 0).2)
    rw [integral_finset_sum Finset.univ (fun i _ => hI i)] at hUnion
    refine hUnion.trans ?_
    have hMarg (i : Fin r) : (∫ q, losses i q ∂P) ≤ a := by
      change (∫ q, sampleLoss A (u i ∘ q) ∂P) ≤ a
      rw [iid_integral_map μ (hu i) (measurable_sampleLoss hA)]
      apply sampleRealizableLoss_map_le hA hBound μ (hu i)
      intro m
      filter_upwards [hFit m] with q hq
      obtain ⟨_,⟨g,hg,rfl⟩,he⟩ := hq
      exact ⟨g i,hg i,fun j => congrFun (he j) i⟩
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
      (f := fun i => ∫ q, losses i q ∂P) (g := fun _ => a) (fun i _ => hMarg i))
  have hm := mul_le_mul_of_nonneg_left ha.le (show 0 ≤ (r : ℝ) by positivity)
  have he : δ*((r : ℝ)+1) = v-(r : ℝ)*w := div_mul_cancel₀ _ hr.ne'
  linarith [hv _ hProduct]

end LeanPapers.DirectSums.Risk
