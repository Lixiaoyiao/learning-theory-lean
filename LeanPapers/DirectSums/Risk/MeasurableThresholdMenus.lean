import LeanPapers.DirectSums.Risk.MenuStage
import LeanPapers.DirectSums.Risk.MeasurableMenuGrid

/-! Threshold menus and online counts with an arbitrary measurable label
space and a finite set of expert indices. -/

namespace LeanPapers.DirectSums.Risk

open Set MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {E X Y Q : Type*} [Fintype E]

/-- The threshold operation only needs the finite image of the expert
labels. For a positive threshold this is the same test as over all labels. -/
def finiteExpertThresholdMenu (labels : E → Y) (weights : Law E) (α : ℝ) : Finset Y :=
  (Finset.univ.image labels).filter (fun y => α ≤ menuLabelMass labels weights y)

theorem mem_finiteExpertThresholdMenu_iff {labels : E → Y} {weights : Law E}
    {α : ℝ} (hα : 0 < α) {y : Y} :
    y ∈ finiteExpertThresholdMenu labels weights α ↔ α ≤ menuLabelMass labels weights y := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨?_,h⟩
    by_contra hn
    have hz : menuLabelMass labels weights y = 0 := by
      unfold menuLabelMass
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (fun (he : labels i = y) =>
        hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩))
    linarith only [h,hz,hα]

theorem menuLabelMass_sum_image (labels : E → Y) (weights : Law E) :
    ∑ y ∈ Finset.univ.image labels, menuLabelMass labels weights y = 1 := by
  simp only [menuLabelMass]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans weights.sum_mass
  exact Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_image_of_mem labels (Finset.mem_univ i))

theorem finiteExpertThresholdMenu_card_mul_le (labels : E → Y) (weights : Law E) (α : ℝ) :
    ((finiteExpertThresholdMenu labels weights α).card:ℝ)*α ≤ 1 := by
  let L := finiteExpertThresholdMenu labels weights α
  change (L.card:ℝ)*α ≤ 1
  calc
    _ = ∑ _y ∈ L, α := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ L, menuLabelMass labels weights y :=
      Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2)
    _ ≤ ∑ y ∈ Finset.univ.image labels, menuLabelMass labels weights y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y _ _ => menuLabelMass_nonneg _ _ _)
    _ = _ := menuLabelMass_sum_image labels weights

theorem finiteExpertThresholdMenu_eq_thresholdMenu [Fintype Y] [Nonempty E]
    (predict : E → X → Y) (η : ℝ) {α : ℝ} (hα : 0 < α) (c : E → ℕ) (x : X) :
    finiteExpertThresholdMenu (fun i => predict i x) (expertLaw η c) α =
      thresholdMenu predict η α c x := by
  ext y
  rw [mem_finiteExpertThresholdMenu_iff hα]
  simp only [thresholdMenu,Finset.mem_filter,Finset.mem_univ,true_and,Law.map,menuLabelMass]

theorem measurable_menuLabelMass_joint [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableEq Y]
    (labels : Q → E → Y) (weights : Q → Law E)
    (hl : ∀ i, Measurable (fun q => labels q i)) (hw : ∀ i, Measurable (fun q => (weights q).mass i)) :
    Measurable (fun z : Q × Y => menuLabelMass (labels z.1) (weights z.1) z.2) := by
  unfold menuLabelMass
  exact Finset.measurable_sum _ (fun i _ => Measurable.ite
    (measurableSet_eq_fun ((hl i).comp measurable_fst) measurable_snd)
    ((hw i).comp measurable_fst) measurable_const)

/-- Joint measurability of the label-membership relation. This is the
interface needed by rewards and residual risks on the labeled space. -/
def MeasurableMenuGraph [MeasurableSpace Q] [MeasurableSpace X] [MeasurableSpace Y]
    (L : Q → X → Finset Y) : Prop :=
  MeasurableSet {z : Q × (X × Y) | z.2.2 ∈ L z.1 z.2.1}

theorem measurableMenuGraph_finiteExpertThreshold
    [MeasurableSpace Q] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    (predict : Q → E → X → Y) (weights : Q → Law E)
    (hp : ∀ i, Measurable (fun z : Q × X => predict z.1 i z.2))
    (hw : ∀ i, Measurable (fun q => (weights q).mass i)) {α : ℝ} (hα : 0 < α) :
    MeasurableMenuGraph (fun q x => finiteExpertThresholdMenu (fun i => predict q i x) (weights q) α) := by
  unfold MeasurableMenuGraph
  simp only [mem_finiteExpertThresholdMenu_iff hα]
  apply measurableSet_le measurable_const
  have H := measurable_menuLabelMass_joint
    (fun z : Q × X => fun i => predict z.1 i z.2) (fun z => weights z.1) hp
    (fun i => (hw i).comp measurable_fst)
  exact H.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

section Stage

variable [Nonempty E]

/-- The reward count at round `t` uses exactly the first `t` update
observations. The parameter can retain the previous menus and the
candidate-generation block. -/
def finiteExpertStageCounts (predict : Q → E → X → Y) (old : Q → X → Finset Y)
    (η α : ℝ) (sample : ℕ → Q → X × Y) : ℕ → Q → E → ℕ
  | 0, _, _ => 0
  | t+1, q, i =>
    let c := finiteExpertStageCounts predict old η α sample t q
    let L x := finiteExpertThresholdMenu (fun j => predict q j x) (expertLaw η c) α
    c i + menuReward (predict q) (old q) L (sample t q) i

/-- The threshold menu inspected before round `t`. -/
def finiteExpertStageMenu (predict : Q → E → X → Y) (old : Q → X → Finset Y)
    (η α : ℝ) (sample : ℕ → Q → X × Y) (t : ℕ) (q : Q) (x : X) : Finset Y :=
  finiteExpertThresholdMenu (fun j => predict q j x)
    (expertLaw η (finiteExpertStageCounts predict old η α sample t q)) α

theorem finiteExpertStageMenu_card_mul_le (predict : Q → E → X → Y) (old : Q → X → Finset Y)
    (η α : ℝ) (sample : ℕ → Q → X × Y) (t : ℕ) (q : Q) (x : X) :
    ((finiteExpertStageMenu predict old η α sample t q x).card:ℝ)*α ≤ 1 :=
  finiteExpertThresholdMenu_card_mul_le _ _ _

theorem finiteExpertStageCounts_agree_before
    (predict : Q → E → X → Y) (old : Q → X → Finset Y)
    (η α : ℝ) {s s' : ℕ → Q → X × Y} (t : ℕ) (q : Q) (h : ∀ j < t, s j q = s' j q) :
    finiteExpertStageCounts predict old η α s t q =
      finiteExpertStageCounts predict old η α s' t q := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [finiteExpertStageCounts,finiteExpertStageCounts,ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h t (Nat.lt_succ_self _)]

variable [MeasurableSpace Q] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

theorem measurable_expertLaw_counts (η : ℝ) (c : Q → E → ℕ)
    (hc : ∀ i, Measurable (fun q => c q i)) (i : E) :
    Measurable (fun q => (expertLaw η (c q)).mass i) :=
  (measurable_of_countable (fun k : E → ℕ => (expertLaw η k).mass i)).comp (measurable_pi_iff.mpr hc)

theorem measurable_finiteExpertStageCounts (predict : Q → E → X → Y) (old : Q → X → Finset Y)
    (η : ℝ) {α : ℝ} (hα : 0 < α) (sample : ℕ → Q → X × Y)
    (hp : ∀ i, Measurable (fun z : Q × X => predict z.1 i z.2))
    (hold : MeasurableMenuGraph old) (hs : ∀ t, Measurable (sample t)) (t : ℕ) :
    ∀ i, Measurable (fun q => finiteExpertStageCounts predict old η α sample t q i) := by
  induction t with
  | zero => intro i; exact measurable_const
  | succ t ih =>
    intro i
    let L := finiteExpertStageMenu predict old η α sample t
    have hL : MeasurableMenuGraph L :=
      measurableMenuGraph_finiteExpertThreshold predict _ hp (measurable_expertLaw_counts η _ ih) hα
    have hCorrect : MeasurableSet {q | predict q i (sample t q).1 = (sample t q).2} :=
      measurableSet_eq_fun ((hp i).comp (measurable_id.prodMk (hs t).fst)) (hs t).snd
    have hOld : MeasurableSet {q | (sample t q).2 ∉ old q (sample t q).1} :=
      (hold.preimage (measurable_id.prodMk (hs t))).compl
    have hNew : MeasurableSet {q | (sample t q).2 ∉ L q (sample t q).1} :=
      (hL.preimage (measurable_id.prodMk (hs t))).compl
    have hu : Measurable (fun q => menuReward (predict q) (old q) (L q) (sample t q) i) := by
      unfold menuReward
      exact Measurable.ite (hCorrect.inter (hOld.inter hNew)) measurable_const measurable_const
    exact (ih i).add hu

theorem measurableMenuGraph_finiteExpertStageMenu
    (predict : Q → E → X → Y) (old : Q → X → Finset Y)
    (η : ℝ) {α : ℝ} (hα : 0 < α) (sample : ℕ → Q → X × Y)
    (hp : ∀ i, Measurable (fun z : Q × X => predict z.1 i z.2))
    (hold : MeasurableMenuGraph old) (hs : ∀ t, Measurable (sample t)) (t : ℕ) :
    MeasurableMenuGraph (finiteExpertStageMenu predict old η α sample t) :=
  measurableMenuGraph_finiteExpertThreshold predict _ hp
    (measurable_expertLaw_counts η _ (measurable_finiteExpertStageCounts predict old η hα sample hp hold hs t)) hα

end Stage
end
end LeanPapers.DirectSums.Risk
