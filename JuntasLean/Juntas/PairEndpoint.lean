import Juntas.PairLength

/-! Endpoint conversion for paired samples. Dividing by the square
of log t accounts for the two appearances of the word length b. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Juntas.Pairing
open LWE
variable {α : ℝ} {d : ℕ}

def rateScale (α : ℝ) (n : ℕ) :=
  (Nat.log 2 n:ℝ)^(1+α)/(log (Nat.log 2 n))^2

theorem length_log (ha : 0 < α) (ha' : α ≤ 1) (hd : 2 ≤ d) :
    0 < log (lengthAt α d) ∧ (qBits d:ℝ) ≤ 3840*log (lengthAt α d) := by
  have hp : 1 ≤ d := by omega
  have hl := log_le_log (by exact_mod_cast hp : 0 < (d:ℝ))
    (by exact_mod_cast length_square ha ha' hp : (d:ℝ) ≤ (lengthAt α d:ℝ)^2)
  rw [log_pow,Nat.cast_ofNat] at hl
  have hh := log_pos (by exact_mod_cast hd : 1 < (d:ℝ))
  have hu : 1/2 ≤ log 2 := by
    have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at he
    linarith
  exact ⟨by linarith,by linarith only [hl,bits_as_log hd,
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (qBits d))]⟩

theorem pair_endpoint (ha : 0 < α) (ha' : α ≤ 1) (hd : 2 ≤ d) :
    rateScale α (inputLength α d) ≤ (1024*3840^2:ℝ)*d := by
  obtain ⟨hp,hq⟩ := length_log ha ha' hd
  rw [rateScale,inputLength,Nat.log_pow (by decide),div_le_iff₀ (by positivity)]
  refine (length_upper ha ha' (by omega : 1 ≤ d)).trans ?_
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (qBits d)) hq 2
  unfold amount
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) d)]

theorem clock_small (ha : 0 < α) (ha' : α ≤ 1)
    {T : ℕ → ℕ} (ht : Fast (rateScale α) T) :
    Subexp (T ∘ inputLength α) := by
  have he : Fast (fun d => (d:ℝ)) (T ∘ inputLength α) :=
    (ht.comp (inputLength_tends ha ha')).rescale (by norm_num : (0:ℝ) < 1024*3840^2)
      ((eventually_ge_atTop 2).mono (fun _ h => pair_endpoint ha ha' h))
  exact he

def capTrials (α : ℝ) (d : ℕ) := lengthAt α d ^ 4

theorem rejection_decay (ha : 0 < α) (ha' : α ≤ 1) :
    ExpDecay (fun d => (3/4:ℝ)^capTrials α d) := by
  have hp : 0 < -log (3/4) := neg_pos.mpr (log_neg (by norm_num) (by norm_num))
  refine ⟨_,hp,?_⟩
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [abs_of_pos (by positivity),← log_le_iff_le_exp (by positivity),log_pow,neg_mul,neg_neg,mul_comm (log _)]
  have he : d ≤ capTrials α d := (length_square ha ha' hd).trans
    (Nat.pow_le_pow_right (length_pos ha hd) (by decide : 2 ≤ 4))
  exact mul_le_mul_of_nonpos_right (by exact_mod_cast he) (by linarith)

end Juntas.Pairing
