import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Compactness of dominated measures in their measurable-set coordinates.
This gives a measure-valued formulation of the compactness step in A.2. -/

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Function Topology

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {X : Type*} [MeasurableSpace X]

abbrev MeasurableEvent (X : Type*) [MeasurableSpace X] := {s : Set X // MeasurableSet s}

private def eventUnion (s t : MeasurableEvent X) : MeasurableEvent X :=
  ⟨s.val ∪ t.val,s.property.union t.property⟩

private def finiteMeasureConstraints (μ : Measure X) : Set (MeasurableEvent X → ℝ≥0∞) :=
  {w | w ⟨∅,MeasurableSet.empty⟩ = 0 ∧ (∀ s, w s ≤ μ s.val) ∧
    (∀ s t, s.val ⊆ t.val → w s ≤ w t) ∧
    ∀ s t : MeasurableEvent X, Disjoint s.val t.val → w (eventUnion s t) = w s+w t}

private theorem finiteMeasureConstraints_closed (μ : Measure X) : IsClosed (finiteMeasureConstraints μ) := by
  unfold finiteMeasureConstraints
  simp only [Set.setOf_and,Set.setOf_forall]
  apply IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const)
  apply IsClosed.inter (isClosed_iInter (fun s => isClosed_le (continuous_apply s) continuous_const))
  apply IsClosed.inter
  · exact isClosed_iInter (fun s => isClosed_iInter (fun t => isClosed_iInter
      (fun _ => isClosed_le (continuous_apply s) (continuous_apply t))))
  · exact isClosed_iInter (fun s => isClosed_iInter (fun t => isClosed_iInter
      (fun _ => isClosed_eq (continuous_apply _) ((continuous_apply s).add (continuous_apply t)))))

private def prefixEvent (s : ℕ → MeasurableEvent X) : ℕ → MeasurableEvent X
  | 0 => ⟨∅,MeasurableSet.empty⟩
  | n+1 => eventUnion (prefixEvent s n) (s n)

private theorem mem_prefixEvent (s : ℕ → MeasurableEvent X) (x : X) (n : ℕ) :
    x ∈ (prefixEvent s n).val ↔ ∃ i < n, x ∈ (s i).val := by
  induction n with
  | zero => simp [prefixEvent]
  | succ n ih =>
    change x ∈ (prefixEvent s n).val ∪ (s n).val ↔ _
    rw [mem_union,ih]
    constructor
    · rintro (⟨i,hi,hx⟩ | hx)
      · exact ⟨i,hi.trans (Nat.lt_succ_self n),hx⟩
      · exact ⟨n,Nat.lt_succ_self n,hx⟩
    · rintro ⟨i,hi,hx⟩
      rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h | rfl
      · exact Or.inl ⟨i,h,hx⟩
      · exact Or.inr hx

private theorem prefixEvent_additive {μ : Measure X} {w : MeasurableEvent X → ℝ≥0∞}
    (hw : w ∈ finiteMeasureConstraints μ) (s : ℕ → MeasurableEvent X)
    (hdis : Pairwise (Disjoint on fun i => (s i).val)) (n : ℕ) :
    w (prefixEvent s n) = ∑ i ∈ Finset.range n, w (s i) := by
  induction n with
  | zero => simpa [prefixEvent] using hw.1
  | succ n ih =>
    change w (eventUnion (prefixEvent s n) (s n)) = _
    have h : Disjoint (prefixEvent s n).val (s n).val := by
      refine Set.disjoint_left.mpr (fun x hx hn => ?_)
      obtain ⟨i,hi,hi'⟩ := (mem_prefixEvent s x n).mp hx
      exact Set.disjoint_left.mp (hdis hi.ne) hi' hn
    rw [hw.2.2.2 _ _ h,ih,Finset.sum_range_succ]

private theorem countably_additive_of_domination {μ : Measure X} [IsFiniteMeasure μ]
    {w : MeasurableEvent X → ℝ≥0∞} (hw : w ∈ finiteMeasureConstraints μ)
    {s : ℕ → Set X} (hs : ∀ i, MeasurableSet (s i)) (hdis : Pairwise (Disjoint on s)) :
    w ⟨⋃ i, s i,MeasurableSet.iUnion hs⟩ = ∑' i, w ⟨s i,hs i⟩ := by
  let S (i : ℕ) : MeasurableEvent X := ⟨s i,hs i⟩
  let U : MeasurableEvent X := ⟨⋃ i, s i,MeasurableSet.iUnion hs⟩
  let tail (n : ℕ) : MeasurableEvent X := ⟨⋃ i, s (i+n),MeasurableSet.iUnion (fun i => hs (i+n))⟩
  have hPrefix (n : ℕ) : w (prefixEvent S n) = ∑ i ∈ Finset.range n, w (S i) :=
    prefixEvent_additive hw S hdis n
  have hParts (n : ℕ) : eventUnion (prefixEvent S n) (tail n) = U := by
    apply Subtype.ext
    ext x
    change (x ∈ (prefixEvent S n).val ∪ (⋃ i, s (i+n))) ↔ x ∈ (⋃ i, s i)
    simp only [mem_union,mem_prefixEvent,mem_iUnion]
    constructor
    · rintro (⟨i,_,hx⟩ | ⟨i,hx⟩)
      · exact ⟨i,hx⟩
      · exact ⟨i+n,hx⟩
    · rintro ⟨i,hx⟩
      by_cases hi : i < n
      · exact Or.inl ⟨i,hi,hx⟩
      · exact Or.inr ⟨i-n,by simpa only [Nat.sub_add_cancel (le_of_not_gt hi)] using hx⟩
  have hDisjoint (n : ℕ) : Disjoint (prefixEvent S n).val (tail n).val := by
    refine Set.disjoint_left.mpr (fun x hx hy => ?_)
    obtain ⟨i,hi,hi'⟩ := (mem_prefixEvent S x n).mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (hdis (by omega : i ≠ j+n)) hi' hj
  have hEq (n : ℕ) : w U = (∑ i ∈ Finset.range n, w (S i)) + w (tail n) :=
    (congrArg w (hParts n).symm).trans ((hw.2.2.2 _ _ (hDisjoint n)).trans (by rw [hPrefix]))
  have hFinite : (∑' i, μ (s i)) ≠ ⊤ := by
    rw [← measure_iUnion hdis hs]
    exact measure_ne_top _ _
  have hTail : Tendsto (fun n => w (tail n)) atTop (𝓝 0) := by
    exact tendsto_nhds_bot_mono' (ENNReal.tendsto_sum_nat_add _ hFinite)
      (fun n => (hw.2.1 (tail n)).trans (measure_iUnion_le _))
  have hLim : Tendsto (fun n => (∑ i ∈ Finset.range n, w (S i))+w (tail n)) atTop
      (𝓝 (∑' i, w (S i))) := by
    simpa only [add_zero] using ((ENNReal.summable (f := fun i => w (S i))).hasSum.tendsto_sum_nat.add hTail)
  simp_rw [← hEq] at hLim
  exact tendsto_nhds_unique tendsto_const_nhds hLim

private theorem mem_finiteMeasureConstraints_iff (μ : Measure X) [IsFiniteMeasure μ]
    (w : MeasurableEvent X → ℝ≥0∞) :
    w ∈ finiteMeasureConstraints μ ↔ ∃ ν : Measure X, ν ≤ μ ∧ ∀ s, w s = ν s.val := by
  constructor
  · intro hw
    let ν := Measure.ofMeasurable (fun s hs => w ⟨s,hs⟩) hw.1
      (fun {_} hs hd => countably_additive_of_domination hw hs hd)
    have h (s : MeasurableEvent X) : ν s.val = w s := Measure.ofMeasurable_apply s.val s.property
    exact ⟨ν,Measure.le_iff.mpr (fun s hs => (h ⟨s,hs⟩).trans_le (hw.2.1 ⟨s,hs⟩)),fun s => (h s).symm⟩
  · rintro ⟨ν,hν,h⟩
    refine ⟨by simp [h],fun s => h s ▸ hν s.val,fun s t hst => by simpa only [h] using measure_mono hst,?_⟩
    intro s t hst
    simpa only [h] using measure_union hst t.property (μ := ν)

/-- The possible measurable-set evaluations of measures dominated by a fixed
finite measure form a compact subset of the product topology. -/
theorem isCompact_dominated_measure_evaluations (μ : Measure X) [IsFiniteMeasure μ] :
    IsCompact {w : MeasurableEvent X → ℝ≥0∞ | ∃ ν : Measure X, ν ≤ μ ∧ ∀ s, w s = ν s.val} := by
  rw [show {w : MeasurableEvent X → ℝ≥0∞ | ∃ ν : Measure X, ν ≤ μ ∧ ∀ s, w s = ν s.val} =
      finiteMeasureConstraints μ from Set.ext (fun w => (mem_finiteMeasureConstraints_iff μ w).symm)]
  exact (finiteMeasureConstraints_closed μ).isCompact

/-- On agreement events the success measures coincide, and on a shared
training event with different desired labels their total is bounded by μ.
The conditions are imposed on every measurable restriction of the event. -/
def ConsistentSuccessMeasures {I : Type*} (μ : Measure X)
    (agree : I → I → MeasurableEvent X) (separate : Finset I → MeasurableEvent X)
    (ν : I → Measure X) : Prop :=
  (∀ i, ν i ≤ μ) ∧
  (∀ i j (s : MeasurableEvent X), ν i (s.val ∩ (agree i j).val) = ν j (s.val ∩ (agree i j).val)) ∧
  ∀ F (s : MeasurableEvent X), ∑ i ∈ F, ν i (s.val ∩ (separate F).val) ≤ μ (s.val ∩ (separate F).val)

/-- Compactness upgrades simultaneous score feasibility for every finite
selection of targets to simultaneous feasibility for the entire family. -/
theorem exists_consistentSuccessMeasures_of_finite {I : Type*} (μ : Measure X) [IsFiniteMeasure μ]
    (agree : I → I → MeasurableEvent X) (separate : Finset I → MeasurableEvent X) (level : I → ℝ≥0∞)
    (hf : ∀ F : Finset I, ∃ ν : I → Measure X, ConsistentSuccessMeasures μ agree separate ν ∧
      ∀ i ∈ F, level i ≤ ν i univ) :
    ∃ ν : I → Measure X, ConsistentSuccessMeasures μ agree separate ν ∧ ∀ i, level i ≤ ν i univ := by
  let W := I → MeasurableEvent X → ℝ≥0∞
  let meet (s t : MeasurableEvent X) : MeasurableEvent X := ⟨s.val ∩ t.val,s.property.inter t.property⟩
  let D : Set W := {w | ∀ i, w i ∈ finiteMeasureConstraints μ}
  let E : Set W := {w | ∀ i j s, w i (meet s (agree i j)) = w j (meet s (agree i j))}
  let B : Set W := {w | ∀ (F : Finset I) s, (∑ i ∈ F, w i (meet s (separate F))) ≤ μ (meet s (separate F)).val}
  let P (i : I) : Set W := {w | level i ≤ w i ⟨univ,MeasurableSet.univ⟩}
  have hEval (i : I) (s : MeasurableEvent X) : Continuous (fun w : W => w i s) :=
    (continuous_apply s).comp (continuous_apply i)
  have hD : IsCompact D := isCompact_pi_infinite (fun _ => (finiteMeasureConstraints_closed μ).isCompact)
  have hE : IsClosed E := by
    simp only [E,Set.setOf_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter
      (fun s => isClosed_eq (hEval i (meet s (agree i j))) (hEval j (meet s (agree i j))))))
  have hB : IsClosed B := by
    simp only [B,Set.setOf_forall]
    exact isClosed_iInter (fun F => isClosed_iInter (fun s => isClosed_le
      (continuous_finset_sum F (fun i _ => hEval i (meet s (separate F)))) continuous_const))
  have hP (i : I) : IsClosed (P i) := isClosed_le continuous_const (hEval i _)
  have hBase : IsCompact (D ∩ (E ∩ B)) := hD.inter_right (hE.inter hB)
  obtain ⟨w,hw,hPay⟩ := hBase.inter_iInter_nonempty P hP (fun F => by
    obtain ⟨ν,⟨hd,he,hb⟩,hp⟩ := hf F
    exact ⟨fun i s => ν i s.val,
      ⟨fun i => (mem_finiteMeasureConstraints_iff μ _).mpr ⟨ν i,hd i,fun _ => rfl⟩,he,hb⟩,
      by simpa only [mem_iInter] using hp⟩)
  have hwD (i : I) := (mem_finiteMeasureConstraints_iff μ (w i)).mp (hw.1 i)
  choose ν hd he using hwD
  refine ⟨ν,⟨hd,?_ ,?_⟩,?_⟩
  · intro i j s
    simpa only [he] using hw.2.1 i j s
  · intro F s
    simpa only [he] using hw.2.2 F s
  · intro i
    have hi := mem_iInter.mp hPay i
    simpa only [P,mem_setOf_eq,he] using hi

end LeanPapers.DirectSums.Risk
