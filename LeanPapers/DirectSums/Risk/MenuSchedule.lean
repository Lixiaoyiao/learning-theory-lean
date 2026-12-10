import LeanPapers.DirectSums.Risk.CalibratedMenuStage
import LeanPapers.DirectSums.Risk.DeterministicMenu
import LeanPapers.DirectSums.Risk.WeightedStages

/-! Running the dyadic stages on independent blocks of one iid training sample. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [Fintype X] [Fintype Y]

private def uniformRound (T : ℕ) : Law (Fin (T + 1)) where
  mass _ := 1 / ((T : ℝ) + 1)
  mass_nonneg _ := by positivity
  sum_mass := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [mul_one_div, div_self (by positivity)]

private theorem expect_uniformRound (T : ℕ) (f : Fin (T + 1) → ℝ) :
    (uniformRound T).expect f = (∑ i, f i) / ((T : ℝ) + 1) := by
  rw [Law.expect]
  change (∑ i, (1 / ((T : ℝ) + 1)) * f i) = _
  rw [← Finset.mul_sum]
  ring

/-- A history retains the stage lists and their width bounds. -/
abbrev StageMenuHistory (X Y : Type*) (J : ℕ) :=
  {L : Fin J → X → Finset Y // ∀ j x, ((L j x).card : ℝ) ≤ 64 * (4 : ℝ) ^ j.val}

private def emptyHistory : StageMenuHistory X Y 0 := ⟨Fin.elim0, fun j => j.elim0⟩

private def appendHistory {J : ℕ} (L : StageMenuHistory X Y J) (new : X → Finset Y)
    (hnew : ∀ x, ((new x).card : ℝ) ≤ 64 * (4 : ℝ) ^ J) : StageMenuHistory X Y (J + 1) := by
  refine ⟨Fin.snoc L.val new, fun i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last, Fin.val_last] using hnew
  · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using L.property j

omit [Fintype X] [Fintype Y] in
private theorem mem_stagePrefix {J : ℕ} (L : Fin J → X → Finset Y) (k : ℕ) (x : X) (y : Y) :
    y ∈ stagePrefix L k x ↔ ∃ j : Fin J, j.val < k ∧ y ∈ L j x := by simp [stagePrefix]

omit [Fintype X] [Fintype Y] in
private theorem stagePrefix_snoc_of_le {J k : ℕ} (L : Fin J → X → Finset Y)
    (new : X → Finset Y) (hk : k ≤ J) : stagePrefix (Fin.snoc L new) k = stagePrefix L k := by
  funext x
  ext y
  rw [mem_stagePrefix, mem_stagePrefix]
  constructor
  · rintro ⟨i, hi, hy⟩
    let j : Fin J := ⟨i.val, hi.trans_le hk⟩
    have hval : j.castSucc = i := Fin.ext rfl
    refine ⟨j, hi, ?_⟩
    rwa [← hval, Fin.snoc_castSucc] at hy
  · rintro ⟨i, hi, hy⟩
    exact ⟨i.castSucc, hi, by simpa only [Fin.snoc_castSucc] using hy⟩

omit [Fintype X] [Fintype Y] in
private theorem stagePrefix_snoc_full {J : ℕ} (L : Fin J → X → Finset Y) (new : X → Finset Y) :
    stagePrefix (Fin.snoc L new) (J + 1) = fun x => stagePrefix L J x ∪ new x := by
  funext x
  ext y
  rw [mem_stagePrefix, Finset.mem_union, mem_stagePrefix]
  constructor
  · rintro ⟨i, _, hy⟩
    by_cases hil : i.val < J
    · let j : Fin J := ⟨i.val, hil⟩
      have hval : j.castSucc = i := Fin.ext rfl
      left
      refine ⟨j, j.isLt, ?_⟩
      rwa [← hval, Fin.snoc_castSucc] at hy
    · have hlast : Fin.last J = i := Fin.ext (by have ht := i.isLt; simp only [Fin.val_last]; omega)
      right
      rwa [← hlast, Fin.snoc_last] at hy
  · rintro (⟨i, _, hy⟩ | hy)
    · exact ⟨i.castSucc, i.castSucc.isLt, by simpa only [Fin.snoc_castSucc] using hy⟩
    · exact ⟨Fin.last J, (Fin.last J).isLt, by simpa only [Fin.snoc_last] using hy⟩

/-- All observations used at one stage, including the candidate and update blocks. -/
def menuStageSampleSize (d j : ℕ) : ℕ := menuStageBlockSize d j + ((menuStageBlockSize d j - 1) + 1)

/-- The total training length of the first `J` dyadic stages. -/
def menuScheduleSize (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | J + 1 => menuScheduleSize d J + menuStageSampleSize d J

private def nextStageHistory {d J : ℕ} (A : Learner X Y (menuCandidateSize d))
    (L : StageMenuHistory X Y J) (s : LabeledSample X Y (menuStageSampleSize d J)) :
    Law (StageMenuHistory X Y (J + 1)) :=
  let n := menuStageBlockSize d J
  let T := n - 1
  let b := s ∘ Fin.castAdd (T + 1)
  let u := s ∘ Fin.natAdd n
  (uniformRound T).map fun i => appendHistory L
    (iidStageMenu (subsequencePredict A b) (stagePrefix L.val J) (menuStageRate J) (menuStageThreshold J) u i)
    (iidStageMenu_dyadic_card_le J A b (stagePrefix L.val J) u i)

/-- The menu learner uses an explicit left-to-right partition of the training sample. -/
def learnStageHistory {d : ℕ} (A : ℕ → Learner X Y (menuCandidateSize d)) :
    (J : ℕ) → LabeledSample X Y (menuScheduleSize d J) → Law (StageMenuHistory X Y J)
  | 0, _ => Law.point emptyHistory
  | J + 1, s =>
    (learnStageHistory A J (s ∘ Fin.castAdd (menuStageSampleSize d J))).mix
      (fun L => nextStageHistory (A J) L (s ∘ Fin.natAdd (menuScheduleSize d J)))

private theorem expect_learnStageHistory_succ {d J : ℕ} (A : ℕ → Learner X Y (menuCandidateSize d))
    (p : Law (X × Y)) (f : StageMenuHistory X Y (J + 1) → ℝ) :
    (learnedMenuLaw p (learnStageHistory A (J + 1))).expect f =
      (learnedMenuLaw p (learnStageHistory A J)).expect (fun L =>
        (Law.pi (fun _ : Fin (menuStageSampleSize d J) => p)).expect (fun s => (nextStageHistory (A J) L s).expect f)) := by
  simp only [learnedMenuLaw, Law.expect_mix, learnStageHistory]
  let F (l : LabeledSample X Y (menuScheduleSize d J)) (r : LabeledSample X Y (menuStageSampleSize d J)) :=
    (learnStageHistory A J l).expect (fun L => (nextStageHistory (A J) L r).expect f)
  change (Law.pi (fun _ : Fin (menuScheduleSize d J + menuStageSampleSize d J) => p)).expect
    (fun s => F (s ∘ Fin.castAdd (menuStageSampleSize d J)) (s ∘ Fin.natAdd (menuScheduleSize d J))) = _
  rw [Law.expect_iid_blocks p F]
  apply congrArg (Law.expect _)
  funext l
  exact Law.expect_comm _ _ _

private theorem expect_nextStageHistory_prefix {d J k : ℕ} (A : Learner X Y (menuCandidateSize d))
    (p : Law (X × Y)) (h : X → Y) (L : StageMenuHistory X Y J) (hk : k ≤ J) :
    (Law.pi (fun _ : Fin (menuStageSampleSize d J) => p)).expect
      (fun s => (nextStageHistory A L s).expect (fun M => p.expect (residualHit h (stagePrefix M.val k)))) =
    p.expect (residualHit h (stagePrefix L.val k)) := by
  simp only [nextStageHistory, Law.expect_map, Function.comp_def, appendHistory, stagePrefix_snoc_of_le _ _ hk,
    Law.expect_const]

private theorem expect_nextStageHistory_full {d J : ℕ} (A : Learner X Y (menuCandidateSize d))
    (p : Law (X × Y)) (h : X → Y) (L : StageMenuHistory X Y J) :
    (Law.pi (fun _ : Fin (menuStageSampleSize d J) => p)).expect
      (fun s => (nextStageHistory A L s).expect (fun M => p.expect (residualHit h (stagePrefix M.val (J + 1))))) =
    (Law.pi (fun _ : Fin (menuStageBlockSize d J) => p)).expect (fun b =>
      iidStageResidualRisk (menuStageBlockSize d J - 1) p (subsequencePredict A b) (stagePrefix L.val J)
        (menuStageRate J) (menuStageThreshold J) h) := by
  let n := menuStageBlockSize d J
  let T := n - 1
  let F (b : LabeledSample X Y n) (s : LabeledSample X Y (T + 1)) :=
    (uniformRound T).expect (fun i => p.expect (residualHit h (fun x => stagePrefix L.val J x ∪
      iidStageMenu (subsequencePredict A b) (stagePrefix L.val J) (menuStageRate J) (menuStageThreshold J) s i x)))
  simp only [nextStageHistory, Law.expect_map, Function.comp_def, appendHistory, stagePrefix_snoc_full]
  change (Law.pi (fun _ : Fin (n + (T + 1)) => p)).expect (fun s => F (s ∘ Fin.castAdd (T + 1)) (s ∘ Fin.natAdd n)) = _
  rw [Law.expect_iid_blocks p F]
  apply congrArg (Law.expect _)
  funext b
  simp only [F, expect_uniformRound, div_eq_mul_inv, mul_comm _ (((T : ℝ) + 1)⁻¹), Law.expect_mul_left,
    Law.expect_sum, iidStageResidualRisk]
  exact mul_comm _ _

/-- The prefix residual decays geometrically through the independent dyadic stages. -/
theorem learnStageHistory_prefix_le {H : Set (X → Y)} {d : ℕ}
    (A : ℕ → Learner X Y (menuCandidateSize d))
    (hA : ∀ j (p : Law (X × Y)) (h : X → Y), h ∈ H → ∀ old : X → Finset Y,
      (Law.pi (fun _ : Fin (menuStageBlockSize d j) => p)).expect
        (fun b => iidStageResidualRisk (menuStageBlockSize d j - 1) p (subsequencePredict (A j) b) old
          (menuStageRate j) (menuStageThreshold j) h) ≤ p.expect (residualHit h old) / 4 + 2 * menuStageAccuracy j)
    (p : Law (X × Y)) (h : X → Y) (hh : h ∈ H) (J k : ℕ) (hk : k ≤ J) :
    (learnedMenuLaw p (learnStageHistory A J)).expect
      (fun L => p.expect (residualHit h (stagePrefix L.val k))) ≤ 5 * (1 / 2 : ℝ) ^ k := by
  induction J generalizing k with
  | zero =>
      have h0 : k = 0 := by omega
      subst k
      simp only [pow_zero, mul_one]
      apply (Law.expect_le_one _ _ (fun L => Law.expect_le_one _ _ (fun z => ?_))).trans (by norm_num)
      unfold residualHit
      split <;> norm_num
  | succ J ih =>
      rw [expect_learnStageHistory_succ]
      by_cases hk' : k ≤ J
      · simp only [expect_nextStageHistory_prefix (A J) p h _ hk']
        exact ih k hk'
      · have hk1 : k = J + 1 := by omega
        subst k
        simp only [expect_nextStageHistory_full]
        have he := (learnedMenuLaw p (learnStageHistory A J)).expect_mono (fun L => hA J p h hh (stagePrefix L.val J))
        simp only [Law.expect_add, Law.expect_const, div_eq_mul_inv, mul_comm _ ((4 : ℝ)⁻¹),
          Law.expect_mul_left] at he
        apply he.trans
        have hb := ih J le_rfl
        unfold menuStageAccuracy
        rw [pow_succ]
        linarith [pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) J]

/-- The exact sum of the two independent blocks per dyadic stage. -/
theorem menuScheduleSize_add_base {d : ℕ} (hd : 0 < d) (J : ℕ) :
    menuScheduleSize d J + 64 * menuCandidateSize d = 64 * menuCandidateSize d * 2 ^ J := by
  induction J with
  | zero => simp [menuScheduleSize]
  | succ J ih =>
      have hpos := menuStageBlockSize_pos hd J
      have hstage : menuStageSampleSize d J = 64 * menuCandidateSize d * 2 ^ J := by
        unfold menuStageSampleSize
        rw [Nat.sub_add_cancel (show 1 ≤ menuStageBlockSize d J by omega)]
        unfold menuStageBlockSize
        ring
      rw [menuScheduleSize, hstage, pow_succ]
      calc
        _ = (menuScheduleSize d J + 64 * menuCandidateSize d) + 64 * menuCandidateSize d * 2 ^ J := by ring
        _ = _ := by rw [ih]; ring

/-- Taking the last stage count that fits the budget gives omitted probability of order
`d / budget`, with an explicit constant. -/
theorem menuSchedule_omission_le_of_budget {d budget J : ℕ} (hd : 0 < d) (hb : 0 < budget)
    (hmax : budget < menuScheduleSize d (J + 1)) :
    5 * (1 / 2 : ℝ) ^ J ≤ 640 * (menuCandidateSize d : ℝ) / (budget : ℝ) := by
  have h := menuScheduleSize_add_base hd (J + 1)
  have hB : (budget : ℝ) < 64 * (menuCandidateSize d : ℝ) * (2 : ℝ) ^ (J + 1) := by
    exact_mod_cast hmax.trans_le (by rw [← h]; exact Nat.le_add_right _ _)
  have hpow : (2 : ℝ) ^ J * (1 / 2 : ℝ) ^ J = 1 := by
    rw [← mul_pow]
    norm_num
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  have hm := mul_le_mul_of_nonneg_right hB.le (show 0 ≤ (1 / 2 : ℝ) ^ J by positivity)
  rw [pow_succ] at hm
  have hscale : (64 * (menuCandidateSize d : ℝ) * ((2 : ℝ) ^ J * 2)) * (1 / 2) ^ J =
      128 * (menuCandidateSize d : ℝ) := by
    calc
      _ = (128 * (menuCandidateSize d : ℝ)) * ((2 : ℝ) ^ J * (1 / 2) ^ J) := by ring
      _ = _ := by rw [hpow, mul_one]
  rw [hscale] at hm
  linarith

/-- Every budget has a last stage count that fits it, including the empty schedule. -/
theorem exists_menuSchedule_le_budget {d : ℕ} (hd : 0 < d) (budget : ℕ) :
    ∃ J, menuScheduleSize d J ≤ budget ∧ budget < menuScheduleSize d (J + 1) := by
  have hgrow (J : ℕ) : J ≤ menuScheduleSize d J := by
    induction J with
    | zero => exact Nat.zero_le _
    | succ J ih =>
      have hp := menuStageBlockSize_pos hd J
      have hstage : 0 < menuStageSampleSize d J := by unfold menuStageSampleSize; omega
      rw [menuScheduleSize]
      omega
  have hex : ∃ J, budget < menuScheduleSize d J := ⟨budget + 1, (Nat.lt_succ_self _).trans_le (hgrow _)⟩
  have hjpos : 0 < Nat.find hex := by
    by_contra! hn
    have hb := Nat.find_spec hex
    have hz : Nat.find hex = 0 := by omega
    rw [hz, menuScheduleSize] at hb
    omega
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · exact Nat.le_of_not_gt (Nat.find_min hex (by omega))
  · rw [Nat.sub_add_cancel (show 1 ≤ Nat.find hex by omega)]
    exact Nat.find_spec hex

/-- The actual menu learner supplies the two statistical inputs to the regret transfer. -/
theorem exists_weightedStageHistory_bounds {H : Set (X → Y)} [Nonempty Y] {d : ℕ}
    (hd : 0 < d) (hD : DS.AtMost H 1 d) (default : Y) (J : ℕ) :
    ∃ learnMenu : LabeledSample X Y (menuScheduleSize d J) → Law (StageMenuHistory X Y J),
    ∀ (p : Law (X × Y)) (h : X → Y), h ∈ H →
      (learnedMenuLaw p learnMenu).expect (fun L => p.expect (omittedHit (weightedStageMenu default L.val) h)) ≤
        5 * (1 / 2 : ℝ) ^ J ∧
      (learnedMenuLaw p learnMenu).expect (fun L => p.expect (weightedHit (weightedStageMenu default L.val) h)) ≤
        (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) +
          5 * (1 / 4 / 64 : ℝ) ^ (-(1 / 8 : ℝ)) / (1 - ((1 / 8 : ℝ) ^ (-(1 / 8 : ℝ)) * (1 / 2))) := by
  choose A hA using (exists_dyadic_oneInclusion_menuStage hd hD)
  refine ⟨learnStageHistory A J, fun p h hh => ?_⟩
  apply weightedStageMenu_bounds p (learnedMenuLaw p (learnStageHistory A J)) default Subtype.val
    (A := 5) (B := 64) (by norm_num) (by norm_num) (fun L => L.property) h
  exact learnStageHistory_prefix_le A hA p h hh J

/-- Finite iid excess-risk upper bound with the concrete dyadic menu learner. The forward
rule's deterministic regret is the remaining input from the sequential game. -/
theorem exists_deterministic_scheduledMenu_le {H : Set (X → Y)} [Nonempty Y]
    (hH : H.Nonempty) {d n : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) (J reserve : ℕ)
    (default : Y) (F : StageMenuHistory X Y J → ForwardRule X Y (n + 1))
    {γ ρ : ℝ} (hγ : 0 ≤ γ)
    (hregret : ∀ (L : StageMenuHistory X Y J) (h : X → Y), h ∈ H → ∀ s : LabeledSample X Y (n + 1),
      (∑ i, penalizedHit (weightedStageMenu default L.val) γ h (s i)) -
        (∑ i, ((F L).predict s i).mass (s i).2) ≤ ρ) :
    ∃ B : Learner X Y ((reserve + 1) + (menuScheduleSize d J + n)), ∀ p : Law (X × Y),
      agnosticExcess H p B ≤ ρ / ((n : ℝ) + 1) + 5 * (1 / 2 : ℝ) ^ J +
        γ * ((1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) +
          5 * (1 / 4 / 64 : ℝ) ^ (-(1 / 8 : ℝ)) / (1 - ((1 / 8 : ℝ) ^ (-(1 / 8 : ℝ)) * (1 / 2)))) +
        2 / ((reserve : ℝ) + 1) := by
  obtain ⟨learnMenu, hlearn⟩ := exists_weightedStageHistory_bounds hd hD default J
  exact exists_deterministic_menuBlockLearner_le hH reserve learnMenu (fun L => weightedStageMenu default L.val)
    F default hγ hregret (fun p h hh => (hlearn p h hh).1) (fun p h hh => (hlearn p h hh).2)

end LeanPapers.DirectSums.Risk
