import Juntas.XorStage
import Juntas.XorSearch
import Juntas.XorSlack
import Juntas.LpnSampling

/-! Finite-tape implementation of the per-support search reduction.
The only validation statistic used in each hybrid is whether the
algorithm found the simulated support. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
open Decoding

variable {N D : Type} [Fintype N] [LinearOrder N] [DecidableEq D] [Fintype D]
    {p η : ℝ} {b m k t d a l : ℕ} {h : Valid p η k}
    {T : (Fin m → Fin b → Example (Cube N)) → ℝ} (htest : Test T)
    (V : ExtraBook h a l)
    (hd : Fintype.card D = d+k) (ho : Fintype.card N-k ≤ d^2)

def finiteSearch (t j : ℕ) (A : N → Bin D) (v : Bin D) :=
  ((limitedRows V j A v).iid (t*(m*b))).bind (locate t htest)

def recoveryScore (t : ℕ) (S : Weight N k) (x : Fin (t*(m*b)) → Example (Cube N)) :=
  (locate t htest x).w S.val

theorem recovery_valid (t : ℕ) (S : Weight N k) : Test (recoveryScore htest t S) :=
  fun _ => ⟨Law.nonneg _ _,Law.w_le_one _ _⟩

theorem actual_near (t j : ℕ) (S : Weight N k) :
    successAt (D := D) (search h t htest) S - successAt (D := D) (finiteSearch htest V t j) S ≤
      ↑(t*(m*b)) * (1/(2:ℝ)^j) := by
  apply le_trans (le_abs_self _)
  unfold successAt
  rw [← avg_sub]
  apply mean_bound_abs
  intro A
  exact ((rows_near V j A (plantedSum A S.val)).iid (t*(m*b))) _ (recovery_valid htest t S)

variable [NeZero (t*(m*b))]

def supportTest (t : ℕ) [NeZero (t*(m*b))] (j : ℕ) (S : Weight N k) :=
  testAt V (ordered S) (Fintype.card_fin _) hd
    (by rw [Fintype.card_fin]; exact ho) (recoveryScore htest t S) j

theorem support_valid (j : ℕ) (S : Weight N k) (R) :
    Test (supportTest htest V hd ho t j S R) :=
  valid_test _ _ _ _ _ _ (recovery_valid htest t S) _ _

def charge (M j : ℕ) := (hybridPenalty M (1/2^j) 0 (1/2^j) + 1/2^j)*M

theorem fixed_bound (hT : MatchGap h T) (j : ℕ) (S : Weight N k) (ht : 0 < t) :
    1-failRate (Fintype.card N) t - 1/(2:ℝ)^d - charge (t*(m*b)) j +
        lpnGap (binaryNoise p h.nonneg (by linarith [h.small]) _)
          (supportTest htest V hd ho t j S) * ↑(t*(m*b)) ≤
      successAt (D := D) (finiteSearch htest V t j) S := by
  have he := at_gap V (ordered S) (Fintype.card_fin _) hd
    (by rw [Fintype.card_fin]; exact ho) _ (recovery_valid htest t S) j
  rw [ordered_location,rowGap,avg_sub,avg_const] at he
  have hi := locate_success htest h.target_pos h.target_le ht (hT S.val (weight_card S))
  rw [Law.prob_point] at hi
  have read (μ : Law (Example (Cube N))) :
      ((μ.iid (t*(m*b))).bind (locate t htest)).w S.val =
        (μ.iid (t*(m*b))).mean (recoveryScore htest t S) := rfl
  rw [read] at hi
  have hf := actual_near (D := D) htest V t j S
  unfold successAt search at hf
  simp only [read] at hf
  unfold supportTest charge successAt
  linarith only [(abs_le.mp he).1,hi,hf]

theorem ensemble [Nonempty (Weight N k)]
    (hT : MatchGap h T) (j : ℕ) (ht : 0 < t) :
    1-failRate (Fintype.card N) t - 1/(2:ℝ)^d - charge (t*(m*b)) j +
        lpnGap (binaryNoise p h.nonneg (by linarith [h.small]) _)
          (averageLpn (Law.uniform _) (supportTest htest V hd ho t j)) * ↑(t*(m*b)) ≤
      recovery (D := D) k (finiteSearch htest V t j) := by
  unfold averageLpn recovery
  rw [gap_mix,← Law.mean_mul]
  rw [← (Law.uniform (Weight N k)).mean_const (1-failRate (Fintype.card N) t - 1/(2:ℝ)^d - charge (t*(m*b)) j),← Law.mean_add]
  exact Law.mean_mono _ fun S => fixed_bound htest V hd ho hT j S ht

end Juntas.XOR
