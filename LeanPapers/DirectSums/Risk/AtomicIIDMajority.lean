import LeanPapers.DirectSums.Risk.AtomicTranscriptMajority
import LeanPapers.DirectSums.Risk.FinitePriorIID
import LeanPapers.DirectSums.Risk.PrefixDiffuseFallback

/-! Measurable deterministic majority decisions on fixed positive-mass
training fibers of an iid experiment. -/

open Set MeasureTheory Filter
open scoped ENNReal Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk.PrefixAllocation

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

private abbrev iidSplit (X : Type*) [MeasurableSpace X] (n : ℕ) :
    (Fin (n+1) → X) ≃ᵐ X × (Fin n → X) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => X) 0

/-- Fill the reserved test coordinate while keeping the training tuple fixed. -/
def atomicIIDPath {n : ℕ} (u : Fin n → X) (x : X) : Fin (n+1) → X :=
  (iidSplit X n).symm (x,u)

omit [MeasurableSingletonClass X] in
@[simp] theorem atomicIIDPath_zero {n : ℕ} (u : Fin n → X) (x : X) :
    atomicIIDPath u x 0 = x := by
  simp [atomicIIDPath,iidSplit,MeasurableEquiv.piFinSuccAbove_symm_apply]

omit [MeasurableSingletonClass X] in
@[simp] theorem atomicIIDPath_succ {n : ℕ} (u : Fin n → X) (x : X) (i : Fin n) :
    atomicIIDPath u x i.succ = u i := by
  change atomicIIDPath u x ((0 : Fin (n+1)).succAbove i) = _
  simp [atomicIIDPath,iidSplit,MeasurableEquiv.piFinSuccAbove_symm_apply]

omit [MeasurableSingletonClass X] in
@[simp] theorem atomicIIDPath_tail {n : ℕ} (s : Fin (n+1) → X) :
    atomicIIDPath (Fin.tail s) (s 0) = s :=
  (iidSplit X n).symm_apply_apply s

omit [MeasurableSingletonClass X] in
theorem atomicIIDPath_measurable {n : ℕ} (u : Fin n → X) :
    Measurable (atomicIIDPath u) :=
  (iidSplit X n).symm.measurable.comp (measurable_id.prodMk measurable_const)

/-- Any targetwise conull property restricts to a conull property on a
fixed training tuple of positive point mass. -/
theorem ae_atomicIIDPath (D : Measure X) [IsProbabilityMeasure D] {n : ℕ}
    (u : Fin n → X) (hu : u ∈ atomicTrainingTuples D n) {p : (Fin (n+1) → X) → Prop}
    (hp : ∀ᵐ s ∂Measure.pi (fun _ : Fin (n+1) => D), p s) :
    ∀ᵐ x ∂D, p (atomicIIDPath u x) := by
  let ν := Measure.pi (fun _ : Fin n => D)
  have hpos : 0 < ν {u} := atomicTrainingTuple_probability_pos D hu
  have hDirac : Measure.dirac u ≪ ν := by
    intro s hs
    by_cases h : u ∈ s
    · exact False.elim ((ne_of_gt hpos) (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr h)).trans_eq hs)
        bot_le))
    · simp [Measure.dirac_apply,h]
  have hAC : D.prod (Measure.dirac u) ≪ D.prod ν := Measure.AbsolutelyContinuous.rfl.prod hDirac
  let e := iidSplit X n
  have hMP : MeasurePreserving e (Measure.pi (fun _ : Fin (n+1) => D)) (D.prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => D) 0
  have hProd : ∀ᵐ c ∂D.prod ν, p (e.symm c) := (hMP.symm e).quasiMeasurePreserving.ae hp
  have hPoint := hAC.ae_le hProd
  rw [Measure.prod_dirac] at hPoint
  exact (MeasurableEmbedding.prodMk_right MeasurableEmbedding.id u).ae_map_iff.mp hPoint

/-- The atomic branch of an iid path, described through its training coordinates. -/
def atomicIIDTraining {n : ℕ} (D : Measure X) : Set (Fin (n+1) → X) :=
  Fin.tail ⁻¹' atomicTrainingTuples D n

omit [MeasurableSingletonClass X] in
theorem atomicIIDTraining_eq_compl {n : ℕ} (D : Measure X) :
    atomicIIDTraining (n := n) D = (hasNonatomicTraining D)ᶜ := by
  ext z
  simp [atomicIIDTraining,atomicTrainingTuples,hasNonatomicTraining,Fin.tail,not_exists]

theorem atomicIIDTraining_measurable {n : ℕ} (D : Measure X) [IsFiniteMeasure D] :
    MeasurableSet (atomicIIDTraining (n := n) D) := by
  rw [atomicIIDTraining_eq_compl]
  exact (hasNonatomicTraining_measurable D n).compl

section Majority

variable [LinearOrder I] [WellFoundedLT I] [MeasurableSpace Y]

/-- The interval fact required of targetwise success scores, without
demanding measurability across the hypothesis index. -/
def TargetIntervalOnIID {n : ℕ} (D : Measure X) (h : I → X → Y)
    (w : I → (Fin (n+1) → X) → ℝ≥0∞) : Prop :=
  ∀ i, ∀ᵐ s ∂Measure.pi (fun _ : Fin (n+1) => D),
    ∃ j, FinitePrior.testPath h s j = FinitePrior.testPath h s i ∧
      intervalLength (firstWeight (fun k x => FinitePrior.trainingPath h x k = FinitePrior.trainingPath h x i)
        (fun k x => FinitePrior.testPath h x k) w) j s = (w i s).toReal

/-- A single positive-mass training tuple and a fixed transcript admit a
measurable test decision that honors every strict majority on that fiber. -/
theorem exists_atomicIID_fiber_majority
    (D : Measure X) [IsProbabilityMeasure D] {n : ℕ} (h : I → X → Y)
    (hM : ∀ i, Measurable (h i)) (w : I → (Fin (n+1) → X) → ℝ≥0∞)
    (hW : ∀ i, Measurable (w i)) (hPath : TargetIntervalOnIID D h w) (default : Y)
    (u : Fin n → X) (hu : u ∈ atomicTrainingTuples D n) (o : Fin n → Y) :
    ∃ f : X → Y, Measurable f ∧
      ∀ i, (fun j => h i (u j)) = o →
        ∀ᵐ x ∂D, (1/2 : ℝ) < (w i (atomicIIDPath u x)).toReal → f x = h i x := by
  let J := {i : I // (fun j => h i (u j)) = o}
  let majority (i : J) : Set X := {x | (1/2 : ℝ) < (w i.val (atomicIIDPath u x)).toReal}
  have hMaj (i : J) : MeasurableSet (majority i) :=
    measurableSet_lt measurable_const ((hW i.val).ennreal_toReal.comp (atomicIIDPath_measurable u))
  have hCompat (i j : J) : ∀ᵐ x ∂D, x ∈ majority i → x ∈ majority j → h i.val x = h j.val x := by
    filter_upwards [ae_atomicIIDPath D u hu (hPath i.val),ae_atomicIIDPath D u hu (hPath j.val)]
      with x hi hj hsi hsj
    let s := atomicIIDPath u x
    let tr (k : I) (s : Fin (n+1) → X) := FinitePrior.trainingPath h s k
    let lab (k : I) (s : Fin (n+1) → X) := FinitePrior.testPath h s k
    let fb (_ : Fin n → Y) (_ : Fin (n+1) → X) := default
    have hiO : tr i.val s = o := by simpa [tr,s] using i.property
    have hjO : tr j.val s = o := by simpa [tr,s] using j.property
    have hiC := transcriptMajority_of_target_interval tr lab w fb hsi hi
    have hjC := transcriptMajority_of_target_interval tr lab w fb hsj hj
    rw [hiO] at hiC
    rw [hjO] at hjC
    have he := hiC.symm.trans hjC
    simpa [lab,s] using he
  obtain ⟨f,hf,hGood⟩ := exists_measurable_label_on_essential_union D default majority
    hMaj (fun i => h i.val) (fun i => hM i.val) hCompat
  exact ⟨f,hf,fun i hi => hGood ⟨i,hi⟩⟩

/-- Choose a separate measurable test rule for each atomic training tuple
and transcript. There is no joint measurability premise across transcripts. -/
theorem exists_atomicIID_majority
    (D : Measure X) [IsProbabilityMeasure D] {n : ℕ} (h : I → X → Y)
    (hM : ∀ i, Measurable (h i)) (w : I → (Fin (n+1) → X) → ℝ≥0∞)
    (hW : ∀ i, Measurable (w i)) (hPath : TargetIntervalOnIID D h w) (default : Y) :
    ∃ f : (Fin n → X) → (Fin n → Y) → X → Y,
      (∀ u o, Measurable (f u o)) ∧
      ∀ i, ∀ᵐ s ∂(Measure.pi (fun _ : Fin (n+1) => D)).restrict (atomicIIDTraining D),
        (1/2 : ℝ) < (w i s).toReal → f (Fin.tail s) (FinitePrior.trainingPath h s i) (s 0) = h i (s 0) := by
  have hLocal (u : ↥(atomicTrainingTuples D n)) (o : Fin n → Y) :=
    exists_atomicIID_fiber_majority D h hM w hW hPath default u.val u.property o
  choose f hf using hLocal
  let F (u : Fin n → X) (o : Fin n → Y) : X → Y :=
    if hu : u ∈ atomicTrainingTuples D n then f ⟨u,hu⟩ o else fun _ => default
  refine ⟨F,fun u o => ?_,fun i => ?_⟩
  · unfold F
    split
    · exact (hf _ _).1
    · exact measurable_const
  · rw [ae_restrict_iff' (atomicIIDTraining_measurable D)]
    letI : Countable (atomicTrainingTuples D n) := atomicTrainingTuples_countable D n
    have hEach (u : ↥(atomicTrainingTuples D n)) :
        ∀ᵐ x ∂D, (1/2 : ℝ) < (w i (atomicIIDPath u.val x)).toReal →
          F u.val (fun j => h i (u.val j)) x = h i x := by
      simpa only [F,dif_pos u.property] using (hf u (fun j => h i (u.val j))).2 i rfl
    have hAll (u : ↥(atomicTrainingTuples D n)) :
        ∀ᵐ s ∂Measure.pi (fun _ : Fin (n+1) => D),
          (1/2 : ℝ) < (w i (atomicIIDPath u.val (s 0))).toReal →
            F u.val (fun j => h i (u.val j)) (s 0) = h i (s 0) :=
      (measurePreserving_eval (μ := fun _ : Fin (n+1) => D) 0).quasiMeasurePreserving.ae (hEach u)
    filter_upwards [ae_all_iff.mpr hAll] with s hs hsAtomic hScore
    exact hs ⟨Fin.tail s,hsAtomic⟩ (by simpa using hScore)

omit [LinearOrder I] [WellFoundedLT I] in
/-- Although training labels can be uncountable, a fixed target sees
only countably many input tuples on the atomic branch. The correctness
event there is Borel measurable. -/
theorem atomicIID_correct_event_measurable [MeasurableEq Y]
    (D : Measure X) [IsProbabilityMeasure D] {n : ℕ} (h : I → X → Y)
    (hM : ∀ i, Measurable (h i)) (f : (Fin n → X) → (Fin n → Y) → X → Y)
    (hf : ∀ u o, Measurable (f u o)) (i : I) :
    MeasurableSet {s : Fin (n+1) → X | s ∈ atomicIIDTraining D ∧
      f (Fin.tail s) (FinitePrior.trainingPath h s i) (s 0) = h i (s 0)} := by
  letI : Countable (atomicTrainingTuples D n) := atomicTrainingTuples_countable D n
  let U (u : ↥(atomicTrainingTuples D n)) : Set (Fin (n+1) → X) :=
    {s | Fin.tail s = u.val} ∩ {s | f u.val (fun j => h i (u.val j)) (s 0) = h i (s 0)}
  have hTail : Measurable (Fin.tail : (Fin (n+1) → X) → Fin n → X) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply j.succ)
  have hU (u : ↥(atomicTrainingTuples D n)) : MeasurableSet (U u) :=
    (hTail (measurableSet_singleton u.val)).inter
      (measurableSet_eq_fun ((hf u.val _).comp (measurable_pi_apply 0)) ((hM i).comp (measurable_pi_apply 0)))
  have he : {s : Fin (n+1) → X | s ∈ atomicIIDTraining D ∧
      f (Fin.tail s) (FinitePrior.trainingPath h s i) (s 0) = h i (s 0)} = ⋃ u, U u := by
    ext s
    simp only [U,mem_setOf_eq,mem_iUnion,mem_inter_iff]
    constructor
    · rintro ⟨hs,hc⟩
      exact ⟨⟨Fin.tail s,hs⟩,rfl,hc⟩
    · rintro ⟨u,hu,hc⟩
      refine ⟨?_,?_⟩
      · change Fin.tail s ∈ atomicTrainingTuples D n
        rw [hu]
        exact u.property
      · simpa only [← hu] using hc
  rw [he]
  exact MeasurableSet.iUnion hU

end Majority

end LeanPapers.DirectSums.Risk.PrefixAllocation

