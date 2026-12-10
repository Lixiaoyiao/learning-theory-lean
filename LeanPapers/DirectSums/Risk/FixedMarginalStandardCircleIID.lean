import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleLower
import Mathlib.MeasureTheory.Constructions.Pi

/-! The exact iid probability and conditional input law for one circle
observation with every other training input equal to the anchor. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set Filter MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure haar := ⟨by simp [haar]⟩

private theorem not_ordinary_anchor : anchor ∉ Set.range ordinary := by
  rintro ⟨x,hx⟩
  exact (by decide : (2:Fin 3) ≠ 0) (congrArg Prod.fst hx)

private theorem not_ordinary_marker : marker ∉ Set.range ordinary := by
  rintro ⟨x,hx⟩
  exact (by decide : (2:Fin 3) ≠ 1) (congrArg Prod.fst hx)

private theorem restrict_ordinary (a : Weights) :
    (inputLaw a).restrict (Set.range ordinary) = a.v • Measure.map ordinary haar := by
  classical
  have hp : ordinary ⁻¹' Set.range ordinary = univ := by ext x; simp
  simp only [inputLaw,Measure.restrict_add,Measure.restrict_smul,restrict_dirac,
    if_neg not_ordinary_anchor,if_neg not_ordinary_marker,ordinary_embedding.restrict_map,hp,
    Measure.restrict_univ,smul_zero,zero_add]

private theorem restrict_anchor (a : Weights) :
    (inputLaw a).restrict {anchor} = a.w • Measure.dirac anchor := by
  classical
  have hp : ordinary ⁻¹' ({anchor} : Set Input) = ∅ := by
    ext x
    exact ⟨fun hx => not_ordinary_anchor ⟨x,hx⟩,False.elim⟩
  have hm : marker ∉ ({anchor} : Set Input) := fun h =>
    (by decide : (1:Fin 3) ≠ 0) (congrArg Prod.fst h)
  simp only [inputLaw,Measure.restrict_add,Measure.restrict_smul,restrict_dirac,
    if_pos (Set.mem_singleton anchor),if_neg hm,ordinary_embedding.restrict_map,hp,
    Measure.restrict_empty,Measure.map_zero,smul_zero,add_zero]

def singleCircleInput {n : ℕ} (i : Fin (n+1)) (x : G) (j : Fin (n+1)) : Input :=
  if j = i then ordinary x else anchor

theorem singleCircleInput_measurable {n : ℕ} (i : Fin (n+1)) :
    Measurable (singleCircleInput i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j = i
  · simpa only [singleCircleInput,if_pos h] using ordinary_embedding.measurable
  · simp only [singleCircleInput,if_neg h]
    exact measurable_const

private def circleEventSide {n : ℕ} (i j : Fin (n+1)) : Set Input :=
  if j = i then Set.range ordinary else {anchor}

def singleCircleEvent {n : ℕ} (i : Fin (n+1)) : Set (Fin (n+1) → Input) :=
  Set.univ.pi (circleEventSide i)

theorem singleCircleEvent_measurable {n : ℕ} (i : Fin (n+1)) :
    MeasurableSet (singleCircleEvent i) := by
  apply MeasurableSet.univ_pi
  intro j
  unfold circleEventSide
  split
  · exact ordinary_embedding.measurableSet_range
  · exact measurableSet_singleton _

theorem singleCircleEvent_disjoint {n : ℕ} :
    Pairwise (fun i j : Fin (n+1) => Disjoint (singleCircleEvent i) (singleCircleEvent j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  have hi' : x i ∈ Set.range ordinary := by
    simpa only [circleEventSide,if_pos rfl] using hi i (mem_univ _)
  have hj' : x i = anchor := by
    simpa only [circleEventSide,if_neg hij,mem_singleton_iff] using hj i (mem_univ _)
  exact not_ordinary_anchor (hj' ▸ hi')

def singleCircleWeight (a : Weights) (n : ℕ) : ℝ≥0∞ := a.v * a.w^n

theorem singleCircleWeight_pos (a : Weights) (n : ℕ) : 0 < singleCircleWeight a n :=
  ENNReal.mul_pos a.v_pos.ne' (pow_ne_zero _ a.w_pos.ne')

/-- Conditional on the specified site of the sole circle observation, its
input is Haar and all other input sites are exactly the anchor. -/
theorem restrict_singleCircleEvent (a : Weights) {n : ℕ} (i : Fin (n+1)) :
    (Measure.pi fun _ : Fin (n+1) => inputLaw a).restrict (singleCircleEvent i) =
      singleCircleWeight a n • Measure.map (singleCircleInput i) haar := by
  classical
  let B (j : Fin (n+1)) : ℝ≥0∞ := if j = i then a.v else a.w
  let f (j : Fin (n+1)) (x : G) := singleCircleInput i x j
  have hf (j : Fin (n+1)) : Measurable (f j) :=
    (measurable_pi_apply j).comp (singleCircleInput_measurable i)
  have hR (j : Fin (n+1)) : (inputLaw a).restrict (circleEventSide i j) =
      B j • Measure.map (f j) haar := by
    by_cases h : j = i
    · simpa only [circleEventSide,if_pos h,B,f,singleCircleInput] using restrict_ordinary a
    · simpa only [circleEventSide,if_neg h,B,f,singleCircleInput,Measure.map_const,
        measure_univ,one_smul] using restrict_anchor a
  have hProd : ∏ j, B j = singleCircleWeight a n := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [B,if_pos rfl]
    rw [Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
    simp [singleCircleWeight,Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hFill : (fun (x : Fin (n+1) → G) j => f j (x j)) =
      singleCircleInput i ∘ Function.eval i := by
    funext x j
    by_cases h : j = i
    · subst j
      simp [f,singleCircleInput]
    · simp [f,singleCircleInput,h]
  have hMap : Measure.map (fun (x : Fin (n+1) → G) j => f j (x j))
      (Measure.pi fun _ => haar) = Measure.map (singleCircleInput i) haar := by
    rw [hFill,← Measure.map_map (singleCircleInput_measurable i) (measurable_pi_apply i)]
    rw [(measurePreserving_eval (μ := fun _ : Fin (n+1) => haar) i).map_eq]
  unfold singleCircleEvent
  rw [Measure.restrict_pi_pi]
  haveI (j : Fin (n+1)) : IsFiniteMeasure ((inputLaw a).restrict (circleEventSide i j)) := inferInstance
  haveI (j : Fin (n+1)) : IsFiniteMeasure (B j • Measure.map (f j) haar) := hR j ▸ inferInstance
  simp_rw [hR]
  rw [← hMap,Measure.pi_map_pi (fun j => (hf j).aemeasurable)]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp_rw [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  rw [hProd]

/-- The event that exactly one of the iid training inputs is on the circle
and the rest are anchors. -/
def exactlyOneCircle (n : ℕ) : Set (Fin (n+1) → Input) :=
  ⋃ i, singleCircleEvent i

theorem exactlyOneCircle_measurable (n : ℕ) : MeasurableSet (exactlyOneCircle n) :=
  MeasurableSet.iUnion singleCircleEvent_measurable

theorem restrict_exactlyOneCircle (a : Weights) (n : ℕ) :
    (Measure.pi fun _ : Fin (n+1) => inputLaw a).restrict (exactlyOneCircle n) =
      Measure.sum (fun i : Fin (n+1) => singleCircleWeight a n •
        Measure.map (singleCircleInput i) haar) := by
  rw [exactlyOneCircle,Measure.restrict_iUnion singleCircleEvent_disjoint singleCircleEvent_measurable]
  simp_rw [restrict_singleCircleEvent]

theorem exactlyOneCircle_probability (a : Weights) (n : ℕ) :
    (Measure.pi fun _ : Fin (n+1) => inputLaw a) (exactlyOneCircle n) =
      ((n+1 : ℕ) : ℝ≥0∞) * (a.v*a.w^n) := by
  rw [← Measure.restrict_apply_univ,restrict_exactlyOneCircle,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (singleCircleInput_measurable _)
    MeasurableSet.univ,preimage_univ,measure_univ,mul_one]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

end

end LeanPapers.DirectSums.Risk.StandardCircle

