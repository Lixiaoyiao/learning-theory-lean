import A4NamedCircleProbabilityIIDTransport
import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleIID
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Representation

/-! The conditional law of the actual binary training source given the
site of its sole circle observation, disintegrated over the Haar input. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory unitInterval

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev weight (n : ℕ) := singleCircleWeight dyadicWeights n

private theorem weight_ne_zero (n : ℕ) : weight n ≠ 0 := (singleCircleWeight_pos dyadicWeights n).ne'

private theorem weight_ne_top (n : ℕ) : weight n ≠ ∞ := by
  change (1/4 : ℝ≥0∞) * (1/2 : ℝ≥0∞)^n ≠ ∞
  exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))

/-- The event on the actual fair source that assigns ordinary input to
site i and anchors to all other sites. -/
def fairBinaryCircleSlotRegion {n : ℕ} (i : Fin (n+1)) : Set Stream :=
  fairMarkedCircleIID n ⁻¹' singleCircleEvent i

theorem fairBinaryCircleSlotRegion_measurable {n : ℕ} (i : Fin (n+1)) :
    MeasurableSet (fairBinaryCircleSlotRegion i) :=
  (singleCircleEvent_measurable i).preimage (fairMarkedCircleIID_measurePreserving n).measurable

private theorem fairBinaryCircleSlot_restrict_map {n : ℕ} (i : Fin (n+1)) :
    Measure.map (fairMarkedCircleIID n) (fairBinaryRealMeasure.restrict (fairBinaryCircleSlotRegion i)) =
      weight n • Measure.map (singleCircleInput i) haar := by
  have h := fairMarkedCircleIID_measurePreserving n
  rw [fairBinaryCircleSlotRegion,← Measure.restrict_map h.measurable (singleCircleEvent_measurable i),h.map_eq,
    restrict_singleCircleEvent]

theorem fairBinaryCircleSlotRegion_probability {n : ℕ} (i : Fin (n+1)) :
    fairBinaryRealMeasure (fairBinaryCircleSlotRegion i) = weight n := by
  have h := congrArg (fun μ : Measure (Fin (n+1) → Input) => μ univ) (fairBinaryCircleSlot_restrict_map i)
  dsimp only at h
  have hu : haar univ = 1 := by rw [haar,AddCircle.measure_univ]; simp
  rwa [Measure.map_apply (fairMarkedCircleIID_measurePreserving n).measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (singleCircleInput_measurable i) MeasurableSet.univ,preimage_univ,hu,mul_one] at h

/-- Normalize the fair source on the fixed-site event. -/
def fairBinaryCircleSlotLaw {n : ℕ} (i : Fin (n+1)) : Measure Stream :=
  (weight n)⁻¹ • fairBinaryRealMeasure.restrict (fairBinaryCircleSlotRegion i)

instance fairBinaryCircleSlotLaw_isProbabilityMeasure {n : ℕ} (i : Fin (n+1)) :
    IsProbabilityMeasure (fairBinaryCircleSlotLaw i) :=
  ⟨by rw [fairBinaryCircleSlotLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    fairBinaryCircleSlotRegion_probability,ENNReal.inv_mul_cancel (weight_ne_zero n) (weight_ne_top n)]⟩

theorem fairBinaryCircleSlotLaw_ac {n : ℕ} (i : Fin (n+1)) :
    fairBinaryCircleSlotLaw i ≪ fairBinaryRealMeasure := by
  intro A hA
  rw [fairBinaryCircleSlotLaw,Measure.smul_apply,(Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hA,smul_zero]

theorem fairBinaryCircleSlotLaw_decode {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (fairMarkedCircleIID n) (fairBinaryCircleSlotLaw i)
      (Measure.map (singleCircleInput i) haar) := by
  refine ⟨(fairMarkedCircleIID_measurePreserving n).measurable,?_⟩
  rw [fairBinaryCircleSlotLaw,Measure.map_smul,fairBinaryCircleSlot_restrict_map,smul_smul,
    ENNReal.inv_mul_cancel (weight_ne_zero n) (weight_ne_top n),one_smul]

/-- The ordinary point in the decoded sample. -/
def fairBinaryCircleSlotPoint {n : ℕ} (i : Fin (n+1)) (w : Stream) : G :=
  (fairMarkedCircleIID n w i).2

theorem fairBinaryCircleSlotPoint_measurePreserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (fairBinaryCircleSlotPoint i) (fairBinaryCircleSlotLaw i) haar := by
  let point (xs : Fin (n+1) → Input) := (xs i).2
  have hpoint : Measurable point := measurable_snd.comp (measurable_pi_apply i)
  have h := fairBinaryCircleSlotLaw_decode i
  refine ⟨hpoint.comp h.measurable,?_⟩
  change Measure.map (point ∘ fairMarkedCircleIID n) (fairBinaryCircleSlotLaw i) = haar
  rw [← Measure.map_map hpoint h.measurable,h.map_eq,
    Measure.map_map hpoint (singleCircleInput_measurable i),
    show point ∘ singleCircleInput i = id by funext x; simp [point,singleCircleInput,ordinary],Measure.map_id]

/-- Conditional source streams given the actual ordinary point are a
Haar-indexed probability kernel. -/
def fairBinaryCircleSlotKernel {n : ℕ} (i : Fin (n+1)) : Kernel G Stream :=
  condDistrib id (fairBinaryCircleSlotPoint i) (fairBinaryCircleSlotLaw i)

instance fairBinaryCircleSlotKernel_isMarkov {n : ℕ} (i : Fin (n+1)) :
    IsMarkovKernel (fairBinaryCircleSlotKernel i) := by
  unfold fairBinaryCircleSlotKernel
  infer_instance

/-- The joint law of ordinary point and binary source is the exact
disintegration of the normalized fixed-site law. -/
theorem fairBinaryCircleSlot_disintegration {n : ℕ} (i : Fin (n+1)) :
    haar ⊗ₘ fairBinaryCircleSlotKernel i =
      Measure.map (fun w => (fairBinaryCircleSlotPoint i w,w)) (fairBinaryCircleSlotLaw i) := by
  rw [← (fairBinaryCircleSlotPoint_measurePreserving i).map_eq]
  exact compProd_map_condDistrib measurable_id.aemeasurable

private theorem decode_one_circle {n : ℕ} {i : Fin (n+1)} {xs : Fin (n+1) → Input}
    (h : xs ∈ singleCircleEvent i) : xs = singleCircleInput i (xs i).2 := by
  change ∀ j ∈ (univ : Set (Fin (n+1))), xs j ∈ if j = i then Set.range ordinary else {anchor} at h
  funext j
  by_cases hej : j = i
  · subst j
    obtain ⟨x,hx⟩ : xs i ∈ Set.range ordinary := by simpa using h i (mem_univ _)
    simp [singleCircleInput,← hx,ordinary]
  · simpa [singleCircleInput,hej] using h j (mem_univ _)

private theorem slotDecodeEq_measurable {n : ℕ} (i : Fin (n+1)) :
    MeasurableSet {z : G × Stream | fairMarkedCircleIID n z.2 = singleCircleInput i z.1} := by
  have hE (j : Fin (n+1)) : MeasurableSet {z : G × Stream |
      fairMarkedCircleIID n z.2 j = singleCircleInput i z.1 j} := measurableSet_eq_fun
    ((measurable_pi_apply j).comp ((fairMarkedCircleIID_measurePreserving n).measurable.comp measurable_snd))
    ((measurable_pi_apply j).comp ((singleCircleInput_measurable i).comp measurable_fst))
  convert MeasurableSet.iInter hE using 1
  ext z
  simp only [mem_setOf_eq,mem_iInter]
  exact funext_iff

/-- For Haar-almost every ordinary point, almost every source stream
drawn from its kernel decodes to exactly the prescribed tuple. -/
theorem fairBinaryCircleSlotKernel_decode_ae {n : ℕ} (i : Fin (n+1)) :
    ∀ᵐ x ∂haar, ∀ᵐ w ∂fairBinaryCircleSlotKernel i x,
      fairMarkedCircleIID n w = singleCircleInput i x := by
  let bad : Set (G × Stream) := {z | fairMarkedCircleIID n z.2 ≠ singleCircleInput i z.1}
  have hb : MeasurableSet bad := (slotDecodeEq_measurable i).compl
  have hSrc : (fairBinaryCircleSlotLaw i) ((fun w => (fairBinaryCircleSlotPoint i w,w)) ⁻¹' bad) = 0 := by
    have hSub : (fun w => (fairBinaryCircleSlotPoint i w,w)) ⁻¹' bad ⊆ (fairBinaryCircleSlotRegion i)ᶜ :=
      fun _ h ne => h (decode_one_circle ne)
    apply measure_mono_null hSub
    rw [fairBinaryCircleSlotLaw,Measure.smul_apply,
      Measure.restrict_apply (fairBinaryCircleSlotRegion_measurable i).compl,compl_inter_self,measure_empty,smul_zero]
  have hj : (haar ⊗ₘ fairBinaryCircleSlotKernel i) bad = 0 := by
    have hpair : Measurable (fun w => (fairBinaryCircleSlotPoint i w,w)) :=
      (fairBinaryCircleSlotPoint_measurePreserving i).measurable.prodMk measurable_id
    rw [fairBinaryCircleSlot_disintegration,Measure.map_apply hpair hb]
    exact hSrc
  rw [Measure.compProd_apply hb,lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hb)] at hj
  exact hj.mono (fun x hx => ae_iff.mpr hx)

/-- A uniform seed implements the conditional source kernel. For almost
every ordinary point and almost every seed the sampled binary source
decodes to that very one-circle input tuple. -/
theorem exists_fairBinaryCircleSlotSampler {n : ℕ} (i : Fin (n+1)) :
    ∃ g : G → I → Stream, Measurable (Function.uncurry g) ∧
      (∀ x, (volume : Measure I).map (g x) = fairBinaryCircleSlotKernel i x) ∧
      ∀ᵐ x ∂haar, ∀ᵐ u ∂(volume : Measure I), fairMarkedCircleIID n (g x u) = singleCircleInput i x := by
  obtain ⟨g,hg,hLaw⟩ := (fairBinaryCircleSlotKernel i).exists_measurable_map_eq_unitInterval
  refine ⟨g,hg,hLaw,?_⟩
  filter_upwards [fairBinaryCircleSlotKernel_decode_ae i] with x hx
  have hMap : Measurable (g x) := hg.comp (measurable_const.prodMk measurable_id)
  have hEq : MeasurableSet {w | fairMarkedCircleIID n w = singleCircleInput i x} :=
    (slotDecodeEq_measurable i).preimage (measurable_const.prodMk measurable_id)
  apply (ae_map_iff hMap.aemeasurable hEq).mp
  rw [hLaw]
  exact hx

/-- The raw binary source on the ambiguous event is the weighted sum of
the conditional fixed-site laws. -/
theorem fairBinaryCircleSlot_restrict_sum (n : ℕ) :
    fairBinaryRealMeasure.restrict (fairMarkedCircleIID n ⁻¹' exactlyOneCircle n) =
      Measure.sum (fun i : Fin (n+1) => weight n • fairBinaryCircleSlotLaw i) := by
  have hDisjoint : Pairwise (fun i j : Fin (n+1) =>
      Disjoint (fairBinaryCircleSlotRegion i) (fairBinaryCircleSlotRegion j)) :=
    fun i j h => (singleCircleEvent_disjoint h).preimage _
  have h (i : Fin (n+1)) :
      weight n • fairBinaryCircleSlotLaw i = fairBinaryRealMeasure.restrict (fairBinaryCircleSlotRegion i) := by
    rw [fairBinaryCircleSlotLaw,smul_smul,
      ENNReal.mul_inv_cancel (weight_ne_zero n) (weight_ne_top n),one_smul]
  rw [exactlyOneCircle,preimage_iUnion]
  change fairBinaryRealMeasure.restrict (⋃ i : Fin (n+1), fairBinaryCircleSlotRegion i) = _
  rw [Measure.restrict_iUnion hDisjoint fairBinaryCircleSlotRegion_measurable]
  simp_rw [h]

private theorem fairBinaryCircleSlotKernel_event_average {n : ℕ}
    (i : Fin (n+1)) (S : Set Stream) (hS : MeasurableSet S) :
    (∫⁻ x, fairBinaryCircleSlotKernel i x S ∂haar) = fairBinaryCircleSlotLaw i S := by
  have hpair : Measurable (fun w => (fairBinaryCircleSlotPoint i w,w)) :=
    (fairBinaryCircleSlotPoint_measurePreserving i).measurable.prodMk measurable_id
  have h := congrArg (fun μ : Measure (G × Stream) => μ (univ ×ˢ S)) (fairBinaryCircleSlot_disintegration i)
  dsimp only at h
  rw [Measure.compProd_apply_prod MeasurableSet.univ hS,setLIntegral_univ,Measure.map_apply hpair
    (MeasurableSet.univ.prod hS)] at h
  have hPre : (fun w => (fairBinaryCircleSlotPoint i w,w)) ⁻¹' (univ ×ˢ S) = S := by
    ext w
    simp
  rwa [hPre] at h

/-- The measurable conditional mass of a binary-source section. Hidden
binary data in anchor positions is averaged under the actual kernel. -/
def fairBinaryCircleSlotSectionMass {Ω : Type*} {n : ℕ}
    (i : Fin (n+1)) (E : Set (Ω × Stream)) (z : Ω × G) : ℝ≥0∞ :=
  fairBinaryCircleSlotKernel i z.2 (Prod.mk z.1 ⁻¹' E)

theorem fairBinaryCircleSlotSectionMass_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (i : Fin (n+1)) (E : Set (Ω × Stream)) (hE : MeasurableSet E) :
    Measurable (fairBinaryCircleSlotSectionMass i E) := by
  let κ : Kernel (Ω × G) Stream := (fairBinaryCircleSlotKernel i).comap Prod.snd measurable_snd
  let proj (z : (Ω × G) × Stream) : Ω × Stream := (z.1.1,z.2)
  have hm : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) (hE.preimage hm)
  exact h

/-- The Haar conditional section masses sum to exactly the original binary
mass restricted to the ambiguous event, with the exact fixed-site weight. -/
theorem fairBinaryCircleSlotSectionMass_average {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (E : Set (Ω × Stream)) (hE : MeasurableSet E) (ω : Ω) :
    weight n * (∑ i : Fin (n+1), ∫⁻ x, fairBinaryCircleSlotSectionMass i E (ω,x) ∂haar) =
      (fairBinaryRealMeasure.restrict (fairMarkedCircleIID n ⁻¹' exactlyOneCircle n)) (Prod.mk ω ⁻¹' E) := by
  rw [fairBinaryCircleSlot_restrict_sum,Measure.sum_apply_of_countable,tsum_fintype,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hm : MeasurableSet (Prod.mk ω ⁻¹' E) := hE.preimage (measurable_const.prodMk measurable_id)
  rw [Measure.smul_apply,smul_eq_mul]
  exact congrArg (fun a : ℝ≥0∞ => weight n * a)
    (fairBinaryCircleSlotKernel_event_average i _ hm)

/-- For a fixed constant target, the shared ordinary observation is at
circle coordinate t minus the translation target's parameter. -/
def fairBinaryCircleSlotRowMass {Ω : Type*} {n : ℕ} (i : Fin (n+1))
    (t : Ω → G) (E : Set (Ω × Stream)) (z : Ω × G) : ℝ≥0∞ :=
  fairBinaryCircleSlotSectionMass i E (z.1,t z.1-z.2)

theorem fairBinaryCircleSlotRowMass_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (i : Fin (n+1)) (t : Ω → G) (ht : Measurable t) (E : Set (Ω × Stream)) (hE : MeasurableSet E) :
    Measurable (fairBinaryCircleSlotRowMass i t E) :=
  (fairBinaryCircleSlotSectionMass_measurable i E hE).comp
    (measurable_fst.prodMk ((ht.comp measurable_fst).sub measurable_snd))

theorem fairBinaryCircleSlotRowMass_average {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (t : Ω → G) (E : Set (Ω × Stream)) (hE : MeasurableSet E) (ω : Ω) :
    weight n * (∑ i : Fin (n+1), ∫⁻ x, fairBinaryCircleSlotRowMass i t E (ω,x) ∂haar) =
      (fairBinaryRealMeasure.restrict (fairMarkedCircleIID n ⁻¹' exactlyOneCircle n)) (Prod.mk ω ⁻¹' E) := by
  rw [← fairBinaryCircleSlotSectionMass_average n E hE ω]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (Measure.measurePreserving_sub_left haar (t ω)).lintegral_comp
    ((fairBinaryCircleSlotSectionMass_measurable i E hE).comp (measurable_const.prodMk measurable_id))

/-- A bound on the full binary-source section implies the corresponding
conditional Haar row bound with denominator the exact probability of the
ambiguous event, including every possible ordinary site. -/
theorem fairBinaryCircleSlotRowMass_le {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (t : Ω → G) (E : Set (Ω × Stream)) (hE : MeasurableSet E) (ω : Ω)
    (q : ℝ≥0∞) (hCap : fairBinaryRealMeasure (Prod.mk ω ⁻¹' E) ≤ q) :
    ((∑ i : Fin (n+1), ∫⁻ x, fairBinaryCircleSlotRowMass i t E (ω,x) ∂haar) / ((n+1 : ℕ) : ℝ≥0∞)) ≤
      q / (((n+1 : ℕ) : ℝ≥0∞) * weight n) := by
  let N : ℝ≥0∞ := (n+1 : ℕ)
  let a := ∑ i : Fin (n+1), ∫⁻ x, fairBinaryCircleSlotRowMass i t E (ω,x) ∂haar
  have hN₀ : N ≠ 0 := by simp [N]
  have hNfin : N ≠ ∞ := by simp [N]
  have hTotalZero : N * weight n ≠ 0 := mul_ne_zero hN₀ (weight_ne_zero n)
  have hTotalFinite : N * weight n ≠ ∞ := ENNReal.mul_ne_top hNfin (weight_ne_top n)
  have hA : weight n * a ≤ q := (fairBinaryCircleSlotRowMass_average n t E hE ω).le.trans
    ((Measure.restrict_le_self (μ := fairBinaryRealMeasure)) (Prod.mk ω ⁻¹' E) |>.trans hCap)
  change a / N ≤ q / (N * weight n)
  apply (ENNReal.le_div_iff_mul_le (Or.inl hTotalZero) (Or.inl hTotalFinite)).mpr
  rw [div_eq_mul_inv]
  calc
    a * N⁻¹ * (N * weight n) = (N * N⁻¹) * (weight n * a) := by ac_rfl
    _ ≤ q := by rwa [ENNReal.mul_inv_cancel hN₀ hNfin,one_mul]

#print axioms fairBinaryCircleSlotLaw_decode
#print axioms fairBinaryCircleSlot_disintegration
#print axioms fairBinaryCircleSlotKernel_decode_ae
#print axioms exists_fairBinaryCircleSlotSampler
#print axioms fairBinaryCircleSlot_restrict_sum
#print axioms fairBinaryCircleSlotSectionMass_average
#print axioms fairBinaryCircleSlotRowMass_le

end A4MarkedCircle
