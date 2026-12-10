import LeanPapers.DirectSums.Risk.MeasurableThresholdMenus
import LeanPapers.DirectSums.Risk.RealizableMenuStage

/-! The actual ordered-subsequence candidates and fresh update block in Appendix B. -/

namespace LeanPapers.DirectSums.Risk

open MeasureTheory
open scoped Classical
noncomputable section

variable {X Y : Type*}

/-- Extend a nonempty finite update block to the domain of the online recurrence. -/
def expertUpdateSample {T : ℕ} (t : ℕ) (s : LabeledSample X Y (T + 1)) : X × Y :=
  if h : t < T + 1 then s ⟨t,h⟩ else s 0

theorem finiteExpertStageCounts_congr {E Q Q' : Type*} [Fintype E] [Nonempty E]
    (p : Q → E → X → Y) (p' : Q' → E → X → Y)
    (old : Q → X → Finset Y) (old' : Q' → X → Finset Y)
    (η α : ℝ) (s : ℕ → Q → X × Y) (s' : ℕ → Q' → X × Y)
    (q : Q) (q' : Q') (hp : p q = p' q') (ho : old q = old' q') (t : ℕ)
    (hs : ∀ j < t, s j q = s' j q') :
    finiteExpertStageCounts p old η α s t q = finiteExpertStageCounts p' old' η α s' t q' := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [finiteExpertStageCounts,finiteExpertStageCounts,
      ih (fun j hj => hs j (hj.trans (Nat.lt_succ_self _))),hp,ho,hs t (Nat.lt_succ_self _)]

/-- The stage menu formed at a chosen round of a fresh update block. -/
def measuredStageMenu {E : Type*} [Fintype E] [Nonempty E] {T : ℕ}
    (predict : E → X → Y) (old : X → Finset Y) (η α : ℝ)
    (s : LabeledSample X Y (T+1)) (i : Fin (T+1)) (x : X) : Finset Y :=
  finiteExpertStageMenu (fun _ => predict) (fun _ => old) η α expertUpdateSample i s x

theorem measuredStageMenu_insert {E : Type*} [Fintype E] [Nonempty E] {T : ℕ}
    (predict : E → X → Y) (old : X → Finset Y) (η α : ℝ)
    (s : LabeledSample X Y T) (i : Fin (T+1)) (z z' : X × Y) :
    measuredStageMenu predict old η α (i.insertNth z s) i =
      measuredStageMenu predict old η α (i.insertNth z' s) i := by
  funext x
  unfold measuredStageMenu finiteExpertStageMenu
  congr 1
  congr 1
  apply finiteExpertStageCounts_congr (fun _ => predict) (fun _ => predict) (fun _ => old) (fun _ => old)
    η α expertUpdateSample expertUpdateSample (i.insertNth z s) (i.insertNth z' s) rfl rfl i
  intro j hj
  have hj' : j < T+1 := hj.trans i.isLt
  simp only [expertUpdateSample, dif_pos hj']
  have hne : (⟨j,hj'⟩ : Fin (T+1)) ≠ i :=
    fun h => (Nat.ne_of_lt hj) (congrArg Fin.val h)
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hne
  rw [← hk]
  simp only [Fin.insertNth_apply_succAbove]

variable [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_expertUpdateSample {T : ℕ} (t : ℕ) :
    Measurable (expertUpdateSample (X := X) (Y := Y) (T := T) t) := by
  unfold expertUpdateSample
  split <;> exact measurable_pi_apply _

theorem measurable_subsequencePredict {n k : ℕ} (A : Learner X Y k)
    (hA : Measurable (fun z : LabeledSample X Y k × X => A z.1 z.2)) (j : SubsequenceIndex n k) :
    Measurable (fun z : LabeledSample X Y n × X => subsequencePredict A z.1 j z.2) := by
  have hm : Measurable (fun z : LabeledSample X Y n × X => (subsequenceSample z.1 j,z.2)) :=
    (measurable_pi_iff.mpr (fun i =>
      (measurable_pi_apply (j.val.orderEmbOfFin j.property i)).comp measurable_fst)).prodMk measurable_snd
  exact hA.comp hm

variable [MeasurableEq Y]

theorem measuredStageMenu_measurable {E : Type*} [Fintype E] [Nonempty E] {T : ℕ}
    (predict : E → X → Y) (hp : ∀ i, Measurable (predict i))
    (old : X → Finset Y) (hold : MeasurableSet {z : X × Y | z.2 ∈ old z.1})
    (η : ℝ) {α : ℝ} (hα : 0 < α) (i : Fin (T+1)) :
    MeasurableMenuGraph (fun s => measuredStageMenu predict old η α s i) :=
  measurableMenuGraph_finiteExpertStageMenu (fun _ => predict) (fun _ => old) η hα expertUpdateSample
    (fun j => (hp j).comp measurable_snd) (hold.preimage measurable_snd)
    measurable_expertUpdateSample i

/-- A measurable two-block stage, with candidates obtained by training the learner on every
subsequence of the first block, and online updates that use a separate block. -/
theorem measurableMenuGraph_subsequenceStage {n k T : ℕ} [Nonempty (SubsequenceIndex n k)]
    (A : Learner X Y k) (hA : Measurable (fun z : LabeledSample X Y k × X => A z.1 z.2))
    (old : X → Finset Y) (hold : MeasurableSet {z : X × Y | z.2 ∈ old z.1})
    (η : ℝ) {α : ℝ} (hα : 0 < α) (i : Fin (T+1)) :
    MeasurableMenuGraph (fun q : LabeledSample X Y n × LabeledSample X Y (T+1) =>
      measuredStageMenu (subsequencePredict A q.1) old η α q.2 i) := by
  have H := measurableMenuGraph_finiteExpertStageMenu
    (fun q : LabeledSample X Y n × LabeledSample X Y (T+1) => subsequencePredict A q.1)
    (fun _ => old) η hα (fun t q => expertUpdateSample t q.2)
    (fun j => (measurable_subsequencePredict A hA j).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (hold.preimage measurable_snd) (fun t => (measurable_expertUpdateSample t).comp measurable_snd) i
  convert H using 1
  funext q x
  unfold measuredStageMenu finiteExpertStageMenu
  congr 1
  congr 1
  exact finiteExpertStageCounts_congr (fun _ => subsequencePredict A q.1) (fun q' => subsequencePredict A q'.1)
    (fun _ => old) (fun _ => old) η α expertUpdateSample (fun t q' => expertUpdateSample t q'.2)
    q.2 q rfl rfl i (fun _ _ => rfl)

end
end LeanPapers.DirectSums.Risk
