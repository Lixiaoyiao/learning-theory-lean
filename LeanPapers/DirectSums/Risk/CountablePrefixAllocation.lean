import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Order.WellFounded

/-! Clipped interval allocation for the countable-prefix implementation
in Proposition A.2. The endpoints only use data earlier than the target. -/

open Set MeasureTheory
open scoped ENNReal BigOperators Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk.PrefixAllocation

variable {I X Y : Type*} [LinearOrder I]

/-- The first compatible indexed hypothesis with its given test label. -/
def firstLabel (eligible : I → X → Prop) (label : I → X → Y) (i : I) (x : X) : Prop :=
  eligible i x ∧ ∀ j < i, eligible j x → label j x ≠ label i x

def firstWeight (eligible : I → X → Prop) (label : I → X → Y)
    (score : I → X → ℝ≥0∞) (i : I) (x : X) : ℝ≥0∞ :=
  if firstLabel eligible label i x then score i x else 0

def start (w : I → X → ℝ≥0∞) (i : I) (x : X) : ℝ≥0∞ := ∑' j : Iio i, w j x

def stop (w : I → X → ℝ≥0∞) (i : I) (x : X) : ℝ≥0∞ := ∑' j : Iic i, w j x

def clippedInterval (w : I → X → ℝ≥0∞) (i : I) (x : X) : Set ℝ≥0∞ :=
  Ico (min 1 (start w i x)) (min 1 (stop w i x))

theorem clippedInterval_disjoint (w : I → X → ℝ≥0∞) (x : X) :
    Pairwise (fun i j => Disjoint (clippedInterval w i x) (clippedInterval w j x)) := by
  have h (i j : I) (hij : i < j) : Disjoint (clippedInterval w i x) (clippedInterval w j x) := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    have hle : stop w i x ≤ start w j x :=
      ENNReal.tsum_mono_subtype (fun k => w k x) (fun _ hmem => lt_of_le_of_lt hmem hij)
    exact (not_lt_of_ge (hv.1.trans' (min_le_min_left 1 hle))) hu.2
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact h i j hij
  · exact (h j i hji).symm

theorem stop_eq (w : I → X → ℝ≥0∞) (i : I) (x : X) : stop w i x = start w i x+w i x := by
  let top : Iic i := ⟨i,le_rfl⟩
  let e : {j : Iic i // j ∉ ({top} : Finset (Iic i))} ≃ Iio i := by
    refine ⟨fun j => ⟨j.val.val,lt_of_le_of_ne j.val.property
      (fun he => j.property (Finset.mem_singleton.mpr (Subtype.ext he)))⟩,
      fun j => ⟨⟨j.val,j.property.le⟩,fun h => j.property.ne (congrArg Subtype.val (Finset.mem_singleton.mp h))⟩,
      ?_,?_⟩
    · intro j
      apply Subtype.ext
      rfl
    · intro j
      apply Subtype.ext
      rfl
  have he : (∑' j : {j : Iic i // j ∉ ({top} : Finset (Iic i))}, w j.val x) = start w i x :=
    e.tsum_eq (fun j : Iio i => w j x)
  calc
    stop w i x = (∑ j ∈ ({top} : Finset (Iic i)), w j x) +
        ∑' j : {j : Iic i // j ∉ ({top} : Finset (Iic i))}, w j.val x :=
      (ENNReal.sum_add_tsum_compl {top} (fun j : Iic i => w j x)).symm
    _ = _ := by rw [he,Finset.sum_singleton,add_comm]

theorem stop_le_one_of_prefix {w : I → X → ℝ≥0∞} {i : I} {x : X}
    (h : ∀ F : Finset I, (∀ j ∈ F, j ≤ i) → ∑ j ∈ F, w j x ≤ 1) : stop w i x ≤ 1 := by
  rw [stop,ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let g : Iic i ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have hF := h (F.map g) (fun j hj => by
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    exact k.property)
  simpa only [Finset.sum_map] using hF

/-- If the finite constraints hold through an eligible target, its first
label allocation has its original, unclipped length. -/
theorem target_interval_length [WellFoundedLT I] (eligible : I → X → Prop) (label : I → X → Y)
    (score : I → X → ℝ≥0∞) {i : I} {x : X} (hi : eligible i x)
    (hequal : ∀ j ≤ i, eligible j x → label j x = label i x → score j x = score i x)
    (hcap : ∀ F : Finset I, (∀ j ∈ F, j ≤ i ∧ firstLabel eligible label j x) → ∑ j ∈ F, score j x ≤ 1) :
    ∃ j ≤ i, label j x = label i x ∧ firstLabel eligible label j x ∧
      (min 1 (stop (firstWeight eligible label score) j x)).toReal -
        (min 1 (start (firstWeight eligible label score) j x)).toReal = (score i x).toReal := by
  obtain ⟨j,hj,hLeast⟩ := wellFounded_lt.has_min {k : I | eligible k x ∧ label k x = label i x}
    ⟨i,hi,rfl⟩
  have hji : j ≤ i := le_of_not_gt (hLeast i ⟨hi,rfl⟩)
  have hFirst : firstLabel eligible label j x :=
    ⟨hj.1,fun k hk hK he => hLeast k ⟨hK,he.trans hj.2⟩ hk⟩
  let w := firstWeight eligible label score
  have hWeight : w j x = score i x := (if_pos hFirst).trans (hequal j hji hj.1 hj.2)
  have hStop : stop w j x ≤ 1 := by
    apply stop_le_one_of_prefix
    intro F hF
    have hc := hcap (F.filter (fun k => firstLabel eligible label k x))
      (fun k hk => ⟨(hF k (Finset.mem_filter.mp hk).1).trans hji,(Finset.mem_filter.mp hk).2⟩)
    simpa only [Finset.sum_filter,firstWeight,w] using hc
  have hStart : start w j x ≤ stop w j x := by rw [stop_eq]; exact le_self_add
  have hFinite : start w j x ≠ ⊤ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) (hStart.trans hStop)
  have hScore : score i x ≠ ⊤ := by
    apply ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    rw [← hWeight]
    calc
      w j x ≤ start w j x+w j x := le_add_self
      _ = stop w j x := (stop_eq w j x).symm
      _ ≤ 1 := hStop
  refine ⟨j,hji,hj.2,hFirst,?_⟩
  rw [min_eq_right hStop,min_eq_right (hStart.trans hStop),stop_eq,hWeight,ENNReal.toReal_add hFinite hScore]
  ring

theorem start_measurable [MeasurableSpace X] (w : I → X → ℝ≥0∞) (i : I) [Countable (Iio i)]
    (hw : ∀ j, Measurable (w j)) : Measurable (start w i) :=
  Measurable.ennreal_tsum (fun j : Iio i => hw j.val)

theorem stop_measurable [MeasurableSpace X] (w : I → X → ℝ≥0∞) (i : I) [Countable (Iio i)]
    (hw : ∀ j, Measurable (w j)) : Measurable (stop w i) := by
  have he : stop w i = fun x => start w i x+w i x := funext (stop_eq w i)
  rw [he]
  exact (start_measurable w i hw).add (hw i)

theorem firstWeight_measurable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {eligible : I → X → Prop} {label : I → X → Y} {score : I → X → ℝ≥0∞}
    (i : I) [Countable (Iio i)] (hE : ∀ j, MeasurableSet {x | eligible j x})
    (hL : ∀ j, Measurable (label j)) (hS : Measurable (score i)) :
    Measurable (firstWeight eligible label score i) := by
  let F (j : Iio i) : Set X := {x | eligible j.val x} ∩ {x | label j.val x = label i x}
  have hF (j) : MeasurableSet (F j) := (hE j.val).inter (measurableSet_eq_fun (hL j.val) (hL i))
  have he : {x | firstLabel eligible label i x} = {x | eligible i x} \ ⋃ j, F j := by
    ext x
    simp only [firstLabel,F,mem_setOf_eq,mem_diff,mem_iUnion,mem_inter_iff,not_exists]
    constructor
    · rintro ⟨hi,hPrev⟩
      exact ⟨hi,fun j ⟨hj,he⟩ => hPrev j.val j.property hj he⟩
    · rintro ⟨hi,hPrev⟩
      exact ⟨hi,fun j hj hJ he => hPrev ⟨j,hj⟩ ⟨hJ,he⟩⟩
  have h : MeasurableSet {x | firstLabel eligible label i x} := he ▸ (hE i).diff (MeasurableSet.iUnion hF)
  exact Measurable.ite h hS measurable_const

end LeanPapers.DirectSums.Risk.PrefixAllocation
