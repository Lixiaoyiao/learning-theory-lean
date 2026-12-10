import LeanPapers.DirectSums.Risk.MeasuredDyadicStage
import LeanPapers.DirectSums.Risk.EmpiricalLawExtension
import LeanPapers.DirectSums.Risk.WeightedStages

/-! The measurable dyadic menu schedule with independent blocks and finite round selections. -/

namespace LeanPapers.DirectSums.Risk

open MeasureTheory
open scoped Classical
noncomputable section

variable {X Y : Type*}

/-- Both labeled blocks and the round selected for stage (j). -/
abbrev MeasuredDyadicStageInput (X Y : Type*) (d j : ℕ) :=
  (LabeledSample X Y (menuStageBlockSize (2*d) j) ×
    LabeledSample X Y ((menuStageBlockSize (2*d) j-1)+1)) ×
    Fin ((menuStageBlockSize (2*d) j-1)+1)

/-- The stage schedule consumes adjacent independent labeled blocks and a finite round seed
at each stage. -/
abbrev MeasuredDyadicTape (X Y : Type*) (d J : ℕ) :=
  (j : Fin J) → MeasuredDyadicStageInput X Y d j.val

/-- Apply one stage of the schedule to the labels already retained. -/
def measuredDyadicStep {d : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (j : ℕ) (input : MeasuredDyadicStageInput X Y d j) (old : X → Finset Y) : X → Finset Y :=
  measuredStageMenu (subsequencePredict A input.1.1) old (menuStageRate j) (menuStageThreshold j)
    input.1.2 input.2

/-- The union of the menus admitted by the first (k) stages of the actual schedule. -/
def measuredDyadicPrefix {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (tape : MeasuredDyadicTape X Y d J) : ℕ → X → Finset Y
  | 0 => fun _ => ∅
  | k+1 =>
    let old := measuredDyadicPrefix A tape k
    if hk : k < J then fun x => old x ∪ measuredDyadicStep A k (tape ⟨k,hk⟩) old x else old

/-- The threshold menu admitted at a selected stage. -/
def measuredDyadicNewMenu {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (tape : MeasuredDyadicTape X Y d J) (j : Fin J) : X → Finset Y :=
  measuredDyadicStep A j.val (tape j) (measuredDyadicPrefix A tape j.val)

theorem measuredDyadicPrefix_succ {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (tape : MeasuredDyadicTape X Y d J) (j : Fin J) (x : X) :
    measuredDyadicPrefix A tape (j.val+1) x = measuredDyadicPrefix A tape j.val x ∪ measuredDyadicNewMenu A tape j x := by
  simp [measuredDyadicPrefix,j.isLt,measuredDyadicNewMenu]

theorem measuredDyadicPrefix_agree_before {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (tape tape' : MeasuredDyadicTape X Y d J) (k : ℕ) (h : ∀ j : Fin J, j.val < k → tape j = tape' j) :
    measuredDyadicPrefix A tape k = measuredDyadicPrefix A tape' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := ih (fun j hj => h j (hj.trans (Nat.lt_succ_self k)))
    unfold measuredDyadicPrefix
    rw [he]
    split
    · rename_i hk
      rw [h ⟨k,hk⟩ (Nat.lt_succ_self k)]
    · rfl

theorem measuredDyadicNewMenu_width {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (tape : MeasuredDyadicTape X Y d J) (j : Fin J) (x : X) :
    ((measuredDyadicNewMenu A tape j x).card : ℝ) ≤ 64*(4:ℝ)^j.val :=
  measuredStageMenu_dyadic_card_le _ _ _ _ _ _

theorem measuredDyadicNewMenu_subset_labels {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (tape : MeasuredDyadicTape X Y d J) (j : Fin J) (x : X) :
    measuredDyadicNewMenu A tape j x ⊆
      Finset.univ.image (fun i => subsequencePredict A (tape j).1.1 i x) :=
  Finset.filter_subset _ _

theorem measuredDyadicPrefix_eq_stagePrefix {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (tape : MeasuredDyadicTape X Y d J) (k : ℕ) (hk : k ≤ J) :
    measuredDyadicPrefix A tape k = stagePrefix (measuredDyadicNewMenu A tape) k := by
  induction k with
  | zero => funext x; simp [measuredDyadicPrefix,stagePrefix]
  | succ k ih =>
    let j : Fin J := ⟨k,by omega⟩
    funext x
    rw [measuredDyadicPrefix_succ A tape j x, ih (by omega)]
    ext y
    simp only [stagePrefix,Finset.mem_union,Finset.mem_biUnion,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · rintro (⟨i,hi,hy⟩|hy)
      · exact ⟨i,hi.trans (Nat.lt_succ_self k),hy⟩
      · exact ⟨j,Nat.lt_succ_self k,hy⟩
    · rintro ⟨i,hi,hy⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|he
      · exact Or.inl ⟨i,hlt,hy⟩
      · exact Or.inr ((show i = j from Fin.ext he) ▸ hy)

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

/-- Fresh stage law, with independent training blocks and a uniform round. -/
def measuredDyadicStageLaw (d j : ℕ) (μ : Measure (X × Y)) : Measure (MeasuredDyadicStageInput X Y d j) :=
  ((Measure.pi (fun _ : Fin (menuStageBlockSize (2*d) j) => μ)).prod
    (Measure.pi (fun _ : Fin ((menuStageBlockSize (2*d) j-1)+1) => μ))).prod
    (uniformIndexLaw (menuStageBlockSize (2*d) j-1))

instance measuredDyadicStageLaw_isProbability (d j : ℕ) (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (measuredDyadicStageLaw d j μ) := by
  unfold measuredDyadicStageLaw
  infer_instance

/-- The independent source law for the whole stage schedule. -/
def measuredDyadicTapeLaw (d J : ℕ) (μ : Measure (X × Y)) : Measure (MeasuredDyadicTape X Y d J) :=
  Measure.pi (fun j : Fin J => measuredDyadicStageLaw d j.val μ)

instance measuredDyadicTapeLaw_isProbability (d J : ℕ) (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (measuredDyadicTapeLaw d J μ) := by
  unfold measuredDyadicTapeLaw
  infer_instance

set_option maxHeartbeats 550000 in
theorem measurableMenuGraph_dyadicStep {Q : Type*} [MeasurableSpace Q] {d : ℕ}
    (A : Learner X Y (menuCandidateSize (2*d)))
    (hA : Measurable (fun p : LabeledSample X Y (menuCandidateSize (2*d)) × X => A p.1 p.2))
    (j : ℕ) (input : Q → MeasuredDyadicStageInput X Y d j) (hInput : Measurable input)
    (old : Q → X → Finset Y) (hOld : MeasurableMenuGraph old) :
    MeasurableMenuGraph (fun q => measuredDyadicStep A j (input q) (old q)) := by
  let T := menuStageBlockSize (2*d) j-1
  let η := menuStageRate j
  let α := menuStageThreshold j
  let p (q : Q) := subsequencePredict A (input q).1.1
  have hα : 0 < α := div_pos (pow_pos (menuStageAccuracy_pos j) _) (by norm_num)
  have hP (i : SubsequenceIndex (menuStageBlockSize (2*d) j) (menuCandidateSize (2*d))) :
      Measurable (fun qx : Q × X => p qx.1 i qx.2) :=
    (measurable_subsequencePredict A hA i).comp ((hInput.fst.fst.comp measurable_fst).prodMk measurable_snd)
  let stream (t : ℕ) (q : Q) := expertUpdateSample t (input q).1.2
  have hs (t : ℕ) : Measurable (stream t) := (measurable_expertUpdateSample t).comp hInput.fst.snd
  let L (i : Fin (T+1)) := finiteExpertStageMenu p old η α stream i.val
  have hL (i : Fin (T+1)) : MeasurableMenuGraph (L i) :=
    measurableMenuGraph_finiteExpertStageMenu p old η hα stream hP hOld hs i.val
  have hEq (q : Q) (i : Fin (T+1)) (x : X) :
      L i q x = measuredStageMenu (p q) (old q) η α (input q).1.2 i x := by
    unfold L measuredStageMenu finiteExpertStageMenu
    congr 1
    congr 1
    exact finiteExpertStageCounts_congr p (fun _ => p q) old (fun _ => old q)
      η α stream expertUpdateSample q (input q).1.2 rfl rfl i (fun _ _ => rfl)
  unfold MeasurableMenuGraph
  have hSet : {z : Q × (X × Y) | z.2.2 ∈ measuredDyadicStep A j (input z.1) (old z.1) z.2.1} =
      ⋃ i : Fin (T+1), {z : Q × (X × Y) | (input z.1).2 = i} ∩
        {z : Q × (X × Y) | z.2.2 ∈ L i z.1 z.2.1} := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro hz
      refine ⟨(input z.1).2,rfl,?_⟩
      rwa [hEq]
    · rintro ⟨i,hi,hz⟩
      rw [← hi,hEq] at hz
      exact hz
  rw [hSet]
  exact MeasurableSet.iUnion (fun i => (measurableSet_eq_fun (hInput.snd.comp measurable_fst) measurable_const).inter (hL i))

theorem measurableMenuGraph_measuredDyadicPrefix {d J : ℕ}
    (A : Learner X Y (menuCandidateSize (2*d)))
    (hA : Measurable (fun p : LabeledSample X Y (menuCandidateSize (2*d)) × X => A p.1 p.2)) (k : ℕ) :
    MeasurableMenuGraph (fun tape : MeasuredDyadicTape X Y d J => measuredDyadicPrefix A tape k) := by
  induction k with
  | zero => simp [MeasurableMenuGraph,measuredDyadicPrefix]
  | succ k ih =>
    by_cases hk : k < J
    · have hn := measurableMenuGraph_dyadicStep A hA k (fun tape : MeasuredDyadicTape X Y d J => tape ⟨k,hk⟩)
        (measurable_pi_apply _) (fun tape => measuredDyadicPrefix A tape k) ih
      simpa only [MeasurableMenuGraph,measuredDyadicPrefix,dif_pos hk,Finset.mem_union,
        Set.setOf_or] using ih.union hn
    · simpa only [measuredDyadicPrefix,dif_neg hk] using ih

theorem measurableMenuGraph_measuredDyadicNewMenu {d J : ℕ}
    (A : Learner X Y (menuCandidateSize (2*d)))
    (hA : Measurable (fun p : LabeledSample X Y (menuCandidateSize (2*d)) × X => A p.1 p.2)) (j : Fin J) :
    MeasurableMenuGraph (fun tape : MeasuredDyadicTape X Y d J => measuredDyadicNewMenu A tape j) :=
  measurableMenuGraph_dyadicStep A hA j.val (fun tape : MeasuredDyadicTape X Y d J => tape j)
    (measurable_pi_apply _) _ (measurableMenuGraph_measuredDyadicPrefix A hA j.val)

end
end LeanPapers.DirectSums.Risk
