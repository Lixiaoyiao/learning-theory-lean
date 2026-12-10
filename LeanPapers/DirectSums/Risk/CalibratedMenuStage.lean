import LeanPapers.DirectSums.Risk.RealizableMenuStage
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-! Dyadic parameters and sample size for the realizable-candidate menu stage. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

theorem card_subsequenceIndex (n k : ℕ) : Fintype.card (SubsequenceIndex n k) = n.choose k := by
  rw [Fintype.card_subtype (fun s : Finset (Fin n) => s.card = k)]
  have hset : (Finset.univ.filter (fun s : Finset (Fin n) => s.card = k)) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext s
    simp
  rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- A binomial entropy bound without an extraneous logarithm of the subsequence length. -/
theorem log_choose_le (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    Real.log (n.choose k : ℝ) ≤ (k : ℝ) * (1 + Real.log ((n : ℝ) / k)) := by
  let r := (k : ℝ) / (n : ℝ)
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hkn
  have hr : 0 < r := div_pos hp hn
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hterm := Finset.single_le_sum (f := fun j : ℕ => r ^ j * (1 : ℝ) ^ (n - j) * n.choose j)
    (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  rw [← add_pow] at hterm
  have ht : (n.choose k : ℝ) * r ^ k ≤ (r + 1) ^ n := by
    simpa only [one_pow, mul_one, mul_comm] using hterm
  have he := pow_le_pow_left₀ (show 0 ≤ r + 1 by positivity) (Real.add_one_le_exp r) n
  rw [← Real.exp_nat_mul] at he
  have hlog : Real.log ((n.choose k : ℝ) * r ^ k) ≤ Real.log (Real.exp ((n : ℝ) * r)) :=
    Real.log_le_log (mul_pos hc (pow_pos hr _)) (ht.trans he)
  rw [Real.log_mul hc.ne' (pow_pos hr _).ne', Real.log_pow, Real.log_exp] at hlog
  have hnr : (n : ℝ) * r = k := by dsimp [r]; field_simp
  have hratio : Real.log r = -Real.log ((n : ℝ) / k) := by
    dsimp [r]
    rw [Real.log_div hp.ne' hn.ne', Real.log_div hn.ne' hp.ne']
    ring
  rw [hnr, hratio] at hlog
  linarith

/-- Number of examples in one candidate's realizable training sample. -/
def menuCandidateSize (d : ℕ) : ℕ := 128 * d

/-- Size of each independent block at stage `j`, indexed from zero. -/
def menuStageBlockSize (d j : ℕ) : ℕ := 32 * menuCandidateSize d * 2 ^ j

def menuStageAccuracy (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

def menuStageRate (j : ℕ) : ℝ := ((j : ℝ) + 2) * Real.log 2

def menuStageThreshold (j : ℕ) : ℝ := menuStageAccuracy j ^ 2 / 16

theorem menuStageBlockSize_pos {d : ℕ} (hd : 0 < d) (j : ℕ) : 0 < menuStageBlockSize d j := by
  unfold menuStageBlockSize menuCandidateSize
  positivity

theorem menuCandidateSize_le_block (d j : ℕ) : menuCandidateSize d ≤ menuStageBlockSize d j := by
  unfold menuStageBlockSize
  have hi : 0 < (2 : ℕ) ^ j := by positivity
  calc
    _ ≤ 32 * menuCandidateSize d := by omega
    _ ≤ _ := Nat.le_mul_of_pos_right _ hi

instance menuSubsequenceIndex_nonempty (d j : ℕ) :
    Nonempty (SubsequenceIndex (menuStageBlockSize d j) (menuCandidateSize d)) := by
  rw [← Fintype.card_pos_iff, card_subsequenceIndex]
  exact Nat.choose_pos (menuCandidateSize_le_block d j)

theorem menuStageAccuracy_pos (j : ℕ) : 0 < menuStageAccuracy j := by unfold menuStageAccuracy; positivity

theorem menuStageRate_ge_half (j : ℕ) : 1 / 2 ≤ menuStageRate j := by
  have hj : (0 : ℝ) ≤ j := by positivity
  have h := Real.log_two_gt_d9
  unfold menuStageRate
  nlinarith

theorem menuStageRate_pos (j : ℕ) : 0 < menuStageRate j := lt_of_lt_of_le (by norm_num) (menuStageRate_ge_half j)

theorem menuStageThreshold_nonneg (j : ℕ) : 0 ≤ menuStageThreshold j := by unfold menuStageThreshold; positivity

theorem menuStageBlock_accuracy_eq (d j : ℕ) :
    (menuStageBlockSize d j : ℝ) * menuStageAccuracy j = 16 * (menuCandidateSize d : ℝ) := by
  have h : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
  unfold menuStageBlockSize menuStageAccuracy
  push_cast
  rw [pow_succ]
  calc
    _ = 16 * (menuCandidateSize d : ℝ) * (2 ^ j * (1 / 2) ^ j) := by ring
    _ = _ := by rw [h, mul_one]

theorem menuStage_log_card_le {d : ℕ} (hd : 0 < d) (j : ℕ) :
    Real.log (Fintype.card (SubsequenceIndex (menuStageBlockSize d j) (menuCandidateSize d)) : ℝ) ≤
      4 * (menuCandidateSize d : ℝ) * menuStageRate j := by
  let k := menuCandidateSize d
  let n := menuStageBlockSize d j
  have hk : 0 < k := by dsimp [k, menuCandidateSize]; positivity
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [card_subsequenceIndex]
  apply (log_choose_le n k hk (menuCandidateSize_le_block d j)).trans
  have hquot : (n : ℝ) / (k : ℝ) = (2 : ℝ) ^ (j + 5) := by
    unfold n menuStageBlockSize
    push_cast
    change (32 * (k : ℝ) * (2 : ℝ) ^ j) / k = _
    rw [pow_add]
    norm_num
    field_simp
  rw [hquot, Real.log_pow]
  push_cast
  change (k : ℝ) * (1 + ((j : ℝ) + 5) * Real.log 2) ≤ 4 * (k : ℝ) * menuStageRate j
  rw [mul_comm 4, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hkr.le
  have hj : (0 : ℝ) ≤ j := by positivity
  have h := Real.log_two_gt_d9
  unfold menuStageRate
  nlinarith

theorem menuStage_exp_rate (j : ℕ) : Real.exp (menuStageRate j) * menuStageAccuracy j = 2 := by
  have h : (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) = 1 := by rw [← mul_pow]; norm_num
  unfold menuStageRate menuStageAccuracy
  rw [← show ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 by push_cast; rfl, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  change (2 : ℝ) ^ ((j + 1) + 1) * (1 / 2) ^ (j + 1) = 2
  rw [pow_succ, mul_comm ((2 : ℝ) ^ (j + 1)) 2, mul_assoc, h, mul_one]

/-- The finite-expert term of the calibrated menu stage is at most its target accuracy. -/
theorem menuStage_mw_term_le {d : ℕ} (hd : 0 < d) (j : ℕ) :
    (Real.log (Fintype.card (SubsequenceIndex (menuStageBlockSize d j) (menuCandidateSize d)) : ℝ) +
      (menuStageBlockSize d j : ℝ) * ((Real.exp (menuStageRate j) - 1) * menuStageThreshold j)) /
        (menuStageRate j * (menuStageBlockSize d j : ℝ)) ≤ menuStageAccuracy j := by
  let k := (menuCandidateSize d : ℝ)
  let n := (menuStageBlockSize d j : ℝ)
  let ε := menuStageAccuracy j
  let η := menuStageRate j
  let α := menuStageThreshold j
  have hε : 0 < ε := menuStageAccuracy_pos j
  have hη : 0 < η := menuStageRate_pos j
  have hn : 0 < n := by dsimp [n]; exact_mod_cast menuStageBlockSize_pos hd j
  have hcard := menuStage_log_card_le hd j
  change Real.log _ ≤ 4 * k * η at hcard
  have hmul : n * ε = 16 * k := menuStageBlock_accuracy_eq d j
  have hlog : Real.log (Fintype.card (SubsequenceIndex (menuStageBlockSize d j) (menuCandidateSize d)) : ℝ) ≤
      (ε / 4) * (η * n) := by
    apply hcard.trans_eq
    calc
      _ = (16 * k) * η / 4 := by ring
      _ = _ := by rw [← hmul]; ring
  have hα : 0 ≤ α := menuStageThreshold_nonneg j
  have hup : (Real.exp η - 1) * α ≤ ε / 8 := by
    have hexp : Real.exp η * ε = 2 := menuStage_exp_rate j
    apply (mul_le_mul_of_nonneg_right (sub_le_self (Real.exp η) zero_le_one) hα).trans_eq
    change Real.exp η * (ε ^ 2 / 16) = ε / 8
    calc
      _ = (Real.exp η * ε) * ε / 16 := by ring
      _ = _ := by rw [hexp]; ring
  have hrate : (Real.exp η - 1) * α ≤ (ε / 4) * η := by
    apply hup.trans
    have h := mul_le_mul_of_nonneg_left (menuStageRate_ge_half j) (show 0 ≤ ε / 4 by positivity)
    linarith
  have hall := add_le_add hlog (mul_le_mul_of_nonneg_left hrate hn.le)
  apply (div_le_iff₀ (mul_pos hη hn)).mpr
  refine hall.trans ?_
  change ε / 4 * (η * n) + n * (ε / 4 * η) ≤ ε * (η * n)
  have hprod : 0 ≤ ε * (η * n) := by positivity
  nlinarith

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A dyadic stage uses two blocks of `menuStageBlockSize d j` fresh examples and leaves
expected residual at most a quarter of its input residual plus twice the target accuracy. -/
theorem exists_dyadic_oneInclusion_menuStage {H : Set (X → Y)} [Nonempty Y] {d : ℕ}
    (hd : 0 < d) (hD : DS.AtMost H 1 d) (j : ℕ) :
    ∃ A : Learner X Y (menuCandidateSize d), ∀ (p : Law (X × Y)) (h : X → Y), h ∈ H → ∀ old : X → Finset Y,
      (Law.pi (fun _ : Fin (menuStageBlockSize d j) => p)).expect
        (fun b => iidStageResidualRisk (menuStageBlockSize d j - 1) p (subsequencePredict A b) old
          (menuStageRate j) (menuStageThreshold j) h) ≤
      p.expect (residualHit h old) / 4 + 2 * menuStageAccuracy j := by
  let k := menuCandidateSize d
  let n := menuStageBlockSize d j
  have hnr : 0 < n := menuStageBlockSize_pos hd j
  have hkr : (1 : ℝ) ≤ k := by
    have hkl : 1 ≤ k := by change 1 ≤ 128 * d; omega
    exact_mod_cast hkl
  have hfit : (d : ℝ) / ((k : ℝ) + 1) ≤ 1 / 128 := by
    have hk : (k : ℝ) = 128 * (d : ℝ) := by unfold k menuCandidateSize; push_cast; rfl
    apply (div_le_iff₀ (by positivity)).mpr
    rw [hk]
    linarith
  have hcount : 64 ≤ (n : ℝ) * menuStageAccuracy j := by
    rw [menuStageBlock_accuracy_eq]
    have hk : (128 : ℝ) ≤ k := by
      have hkl : 128 ≤ k := by change 128 ≤ 128 * d; omega
      exact_mod_cast hkl
    linarith
  have hblock : 2 * (k : ℝ) ≤ (n : ℝ) * menuStageAccuracy j := by
    rw [menuStageBlock_accuracy_eq]
    linarith
  obtain ⟨A, hA⟩ := exists_oneInclusion_menuStage (n := n) (T := n - 1) hD hfit
    (menuStageAccuracy_pos j).le (menuStageRate_pos j) (menuStageThreshold_nonneg j) hcount hblock
  refine ⟨A, fun p h hh old => (hA p h hh old).trans ?_⟩
  have hn : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ n by omega)
  rw [hn]
  have hm := menuStage_mw_term_le hd j
  refine (add_le_add (show p.expect (residualHit h old) / 4 + menuStageAccuracy j ≤ _ from le_rfl) hm).trans ?_
  linarith

omit [Fintype X] in
/-- Every output of stage `j` has width at most `64 * 4^j` at each input. -/
theorem iidStageMenu_dyadic_card_le {d : ℕ} (j : ℕ)
    (A : Learner X Y (menuCandidateSize d)) (b : LabeledSample X Y (menuStageBlockSize d j))
    (old : X → Finset Y) (s : LabeledSample X Y ((menuStageBlockSize d j - 1) + 1))
    (i : Fin ((menuStageBlockSize d j - 1) + 1)) (x : X) :
    ((iidStageMenu (subsequencePredict A b) old (menuStageRate j) (menuStageThreshold j) s i x).card : ℝ) ≤
      64 * (4 : ℝ) ^ j := by
  have hp := menuStageAccuracy_pos j
  have hα : 0 < menuStageThreshold j := by unfold menuStageThreshold; positivity
  unfold iidStageMenu
  refine le_of_mul_le_mul_right ?_ hα
  apply (thresholdMenu_card_mul_le _ _ _ _ _).trans_eq
  symm
  have h : menuStageAccuracy j * (2 : ℝ) ^ j = 1 / 2 := by
    unfold menuStageAccuracy
    rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ j), mul_assoc, ← mul_pow]
    norm_num
  have hh : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
  unfold menuStageThreshold
  rw [hh]
  calc
    _ = 4 * (menuStageAccuracy j * (2 : ℝ) ^ j) ^ 2 := by ring
    _ = 1 := by rw [h]; norm_num

end LeanPapers.DirectSums.Risk
