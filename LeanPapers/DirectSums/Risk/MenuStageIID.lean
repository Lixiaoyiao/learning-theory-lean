import LeanPapers.DirectSums.Risk.MenuStage

/-! Fresh-draw guarantees from the sample-causal menu stage. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {E X Y : Type*} [Fintype E] [Nonempty E] [Fintype X] [Fintype Y]

private def extendSample {T : ℕ} (s : LabeledSample X Y (T + 1)) (j : ℕ) : X × Y :=
  if h : j < T + 1 then s ⟨j, h⟩ else s 0

/-- The list at round `i` of the stage run on the iid training sequence. -/
def iidStageMenu {T : ℕ} (predict : E → X → Y) (old : X → Finset Y)
    (η α : ℝ) (s : LabeledSample X Y (T + 1)) (i : Fin (T + 1)) : X → Finset Y :=
  thresholdMenu predict η α (menuStageCounts predict old η α (extendSample s) i.val)

omit [Fintype X] in
private theorem iidStageMenu_insert {T : ℕ} (predict : E → X → Y) (old : X → Finset Y)
    (η α : ℝ) (s : LabeledSample X Y T) (i : Fin (T + 1)) (z z' : X × Y) :
    iidStageMenu predict old η α (i.insertNth z s) i = iidStageMenu predict old η α (i.insertNth z' s) i := by
  apply congrArg (thresholdMenu predict η α)
  apply menuStageCounts_eq_of_prefix
  intro j hj
  have hj' : j < T + 1 := hj.trans i.isLt
  simp only [extendSample, dif_pos hj']
  have hne : (⟨j, hj'⟩ : Fin (T + 1)) ≠ i := by
    intro h
    exact (Nat.ne_of_lt hj) (congrArg Fin.val h)
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
  rw [← hk]
  simp only [Fin.insertNth_apply_succAbove]

private theorem iidStageMenu_reward_eq {T : ℕ} (p : Law (X × Y))
    (predict : E → X → Y) (old : X → Finset Y) (η α : ℝ) (f : E) (i : Fin (T + 1)) :
    (Law.pi (fun _ : Fin (T + 1) => p)).expect
      (fun s => p.expect (fun z => (menuReward predict old (iidStageMenu predict old η α s i) z f : ℝ))) =
    (Law.pi (fun _ : Fin (T + 1) => p)).expect
      (fun s => (menuReward predict old (iidStageMenu predict old η α s i) (s i) f : ℝ)) := by
  rw [Law.expect_iid_insert p i, Law.expect_iid_insert p i]
  apply congrArg (Law.expect _)
  funext s
  simp only [Fin.insertNth_apply_same]
  rw [Law.expect_comm p p]
  apply congrArg p.expect
  funext z
  have h (z' : X × Y) : iidStageMenu predict old η α (i.insertNth z' s) i =
      iidStageMenu predict old η α (i.insertNth z s) i := iidStageMenu_insert predict old η α s i z' z
  simp only [h, Law.expect_const]

omit [Fintype X] in
private theorem menuStageCounts_eq_sum (predict : E → X → Y) (old : X → Finset Y)
    (η α : ℝ) (z : ℕ → X × Y) (t : ℕ) (f : E) :
    menuStageCounts predict old η α z t f = ∑ j ∈ Finset.range t,
      menuReward predict old (thresholdMenu predict η α (menuStageCounts predict old η α z j)) (z j) f := by
  induction t with
  | zero => simp [menuStageCounts]
  | succ t ih =>
    rw [menuStageCounts, Finset.sum_range_succ]
    exact congrArg (fun n => n + menuReward predict old
      (thresholdMenu predict η α (menuStageCounts predict old η α z t)) (z t) f) ih

omit [Fintype X] in
private theorem iidStageMenu_sum_reward {T : ℕ} (predict : E → X → Y) (old : X → Finset Y)
    (η α : ℝ) (s : LabeledSample X Y (T + 1)) (f : E) :
    (∑ i, (menuReward predict old (iidStageMenu predict old η α s i) (s i) f : ℝ)) =
      (menuStageCounts predict old η α (extendSample s) (T + 1) f : ℝ) := by
  rw [menuStageCounts_eq_sum]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [iidStageMenu, extendSample, dif_pos i.isLt, Fin.eta]

/-- A uniform choice of a stage round bounds the expected omitted correct mass of every
candidate, evaluated on a fresh draw. The number of training rounds is `T+1`. -/
theorem iidStageMenu_reward_le {T : ℕ} (p : Law (X × Y))
    (predict : E → X → Y) (old : X → Finset Y) {η α : ℝ} (hη : 0 < η) (hα : 0 ≤ α) (f : E) :
    (∑ i : Fin (T + 1), (Law.pi (fun _ : Fin (T + 1) => p)).expect
      (fun s => p.expect (fun z => (menuReward predict old (iidStageMenu predict old η α s i) z f : ℝ)))) /
      ((T : ℝ) + 1) ≤
      (Real.log (Fintype.card E : ℝ) + ((T : ℝ) + 1) * ((Real.exp η - 1) * α)) /
        (η * ((T : ℝ) + 1)) := by
  simp_rw [iidStageMenu_reward_eq]
  rw [← Law.expect_sum, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = (Law.pi (fun _ : Fin (T + 1) => p)).expect
        (fun s => (menuStageCounts predict old η α (extendSample s) (T + 1) f : ℝ)) := by
          simp only [iidStageMenu_sum_reward]
    _ ≤ (Law.pi (fun _ : Fin (T + 1) => p)).expect (fun _ =>
        (Real.log (Fintype.card E : ℝ) + ((T : ℝ) + 1) * ((Real.exp η - 1) * α)) / η) :=
      Law.expect_mono _ (fun s => by
        simpa only [Nat.cast_add, Nat.cast_one] using menuStage_reward_le predict old hη hα (extendSample s) (T + 1) f)
    _ = _ := Law.expect_const _ _

omit [Fintype E] [Nonempty E] [Fintype X] [Fintype Y] in
/-- Comparator's unretained correct label as an indicator. -/
def residualHit (h : X → Y) (old : X → Finset Y) (z : X × Y) : ℝ :=
  if h z.1 = z.2 ∧ z.2 ∉ old z.1 then 1 else 0

omit [Fintype E] [Nonempty E] [Fintype X] [Fintype Y] in
/-- Correct comparator mass in the residual on which a candidate errs. -/
def residualError (h f : X → Y) (old : X → Finset Y) (z : X × Y) : ℝ :=
  if h z.1 = z.2 ∧ z.2 ∉ old z.1 ∧ f z.1 ≠ z.2 then 1 else 0

omit [Fintype E] [Nonempty E] [Fintype X] [Fintype Y] in
private theorem residualHit_union_le (predict : E → X → Y) (old new : X → Finset Y)
    (h : X → Y) (f : E) (z : X × Y) :
    residualHit h (fun x => old x ∪ new x) z ≤
      residualError h (predict f) old z + (menuReward predict old new z f : ℝ) := by
  classical
  by_cases hh : h z.1 = z.2 <;> by_cases ho : z.2 ∈ old z.1 <;>
    by_cases hn : z.2 ∈ new z.1 <;> by_cases hf : predict f z.1 = z.2 <;>
    simp [residualHit, residualError, menuReward, hh, ho, hn, hf]

/-- An iid stage leaves residual mass at most the chosen candidate's old residual error
plus the multiplicative-weights term. The candidate is fixed before this block. -/
theorem iidStageMenu_residual_le {T : ℕ} (p : Law (X × Y))
    (predict : E → X → Y) (old : X → Finset Y) {η α : ℝ} (hη : 0 < η) (hα : 0 ≤ α)
    (h : X → Y) (f : E) :
    (∑ i : Fin (T + 1), (Law.pi (fun _ : Fin (T + 1) => p)).expect
      (fun s => p.expect (residualHit h (fun x => old x ∪ iidStageMenu predict old η α s i x)))) /
      ((T : ℝ) + 1) ≤ p.expect (residualError h (predict f) old) +
      (Real.log (Fintype.card E : ℝ) + ((T : ℝ) + 1) * ((Real.exp η - 1) * α)) /
        (η * ((T : ℝ) + 1)) := by
  let Q := Law.pi (fun _ : Fin (T + 1) => p)
  let C := p.expect (residualError h (predict f) old)
  let F (i : Fin (T + 1)) (s : LabeledSample X Y (T + 1)) : ℝ :=
    p.expect (fun z => (menuReward predict old (iidStageMenu predict old η α s i) z f : ℝ))
  have hsum : (∑ i : Fin (T + 1), Q.expect
      (fun s => p.expect (residualHit h (fun x => old x ∪ iidStageMenu predict old η α s i x)))) ≤
      ∑ i, (C + Q.expect (F i)) := by
    apply Finset.sum_le_sum
    intro i _
    have hpoint (s : LabeledSample X Y (T + 1)) : p.expect
        (residualHit h (fun x => old x ∪ iidStageMenu predict old η α s i x)) ≤ C + F i s := by
      have he := p.expect_mono (residualHit_union_le predict old (iidStageMenu predict old η α s i) h f)
      rwa [Law.expect_add] at he
    have he := Q.expect_mono hpoint
    rwa [Law.expect_add, Law.expect_const] at he
  apply (div_le_div_of_nonneg_right hsum (by positivity)).trans
  rw [Finset.sum_add_distrib, add_div]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_div_cancel_left₀ C (by positivity)]
  exact add_le_add le_rfl (iidStageMenu_reward_le p predict old hη hα f)

/-- Residual mass averaged over an iid stage and its uniformly selected round. -/
def iidStageResidualRisk (T : ℕ) (p : Law (X × Y)) (predict : E → X → Y)
    (old : X → Finset Y) (η α : ℝ) (h : X → Y) : ℝ :=
  (∑ i : Fin (T + 1), (Law.pi (fun _ : Fin (T + 1) => p)).expect
    (fun s => p.expect (residualHit h (fun x => old x ∪ iidStageMenu predict old η α s i x)))) / ((T : ℝ) + 1)

theorem iidStageResidualRisk_le_old (T : ℕ) (p : Law (X × Y)) (predict : E → X → Y)
    (old : X → Finset Y) (η α : ℝ) (h : X → Y) :
    iidStageResidualRisk T p predict old η α h ≤ p.expect (residualHit h old) := by
  unfold iidStageResidualRisk
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _i : Fin (T + 1), p.expect (residualHit h old) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Law.expect_const (Law.pi (fun _ : Fin (T + 1) => p)) (p.expect (residualHit h old))]
      apply Law.expect_mono
      intro s
      apply Law.expect_mono
      intro z
      by_cases hh : h z.1 = z.2 <;> by_cases ho : z.2 ∈ old z.1 <;>
        by_cases hn : z.2 ∈ iidStageMenu predict old η α s i z.1 <;> simp [residualHit, hh, ho, hn]
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- Step 1 contraction, after averaging over an independent candidate-generation block.
The premise supplies its good-candidate probability when the residual mass is large. -/
theorem expect_iidStageResidualRisk_le {G : Type*} [Fintype G] (T : ℕ)
    (p : Law (X × Y)) (q : Law G) (predict : G → E → X → Y) (old : X → Finset Y)
    {η α : ℝ} (hη : 0 < η) (hα : 0 ≤ α) (h : X → Y) {ε : ℝ} (hε : 0 ≤ ε)
    (good : G → Prop)
    (hprob : ε ≤ p.expect (residualHit h old) → (7 / 8 : ℝ) ≤ q.expect (fun b => if good b then 1 else 0))
    (hgood : ∀ b, good b → ∃ f, p.expect (residualError h (predict b f) old) ≤ p.expect (residualHit h old) / 8) :
    q.expect (fun b => iidStageResidualRisk T p (predict b) old η α h) ≤
      p.expect (residualHit h old) / 4 + ε +
        (Real.log (Fintype.card E : ℝ) + ((T : ℝ) + 1) * ((Real.exp η - 1) * α)) /
          (η * ((T : ℝ) + 1)) := by
  let a := p.expect (residualHit h old)
  let C := (Real.log (Fintype.card E : ℝ) + ((T : ℝ) + 1) * ((Real.exp η - 1) * α)) /
    (η * ((T : ℝ) + 1))
  have ha : 0 ≤ a := p.expect_nonneg _ (fun z => by unfold residualHit; split <;> norm_num)
  have hcard : (1 : ℝ) ≤ Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hlog := Real.log_nonneg hcard
  have hexp : 0 ≤ Real.exp η - 1 := by
    exact sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hη.le)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change _ ≤ a / 4 + ε + C
  by_cases hlarge : ε ≤ a
  · let g : G → ℝ := fun b => if good b then 1 else 0
    have hpoint (b : G) : iidStageResidualRisk T p (predict b) old η α h ≤ a - (7 / 8 * a) * g b + C := by
      by_cases hg : good b
      · obtain ⟨f, hf⟩ := hgood b hg
        have hr : iidStageResidualRisk T p (predict b) old η α h ≤
            p.expect (residualError h (predict b f) old) + C :=
          iidStageMenu_residual_le p (predict b) old hη hα h f
        simp only [g, if_pos hg, mul_one]
        linarith
      · simp only [g, if_neg hg, mul_zero, sub_zero]
        exact (iidStageResidualRisk_le_old T p (predict b) old η α h).trans (le_add_of_nonneg_right hC)
    have he := q.expect_mono hpoint
    simp only [Law.expect_add, Law.expect_sub, Law.expect_mul_left, Law.expect_const] at he
    have hg := mul_le_mul_of_nonneg_left (hprob hlarge) (show 0 ≤ 7 / 8 * a by positivity)
    change (7 / 8 : ℝ) * a * (7 / 8) ≤ (7 / 8 : ℝ) * a * q.expect g at hg
    linarith
  · have he := q.expect_mono (fun b => iidStageResidualRisk_le_old T p (predict b) old η α h)
    rw [Law.expect_const] at he
    linarith

end LeanPapers.DirectSums.Risk
