import Juntas.Compress

/-! Uniform finite version of the d³-sample amplification lemma.
The same data can be used for every guess without a cross-guess
independence assumption. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.LWE
open Gaussian
abbrev Guess (d : ℕ) := Fin (d^5+1)
abbrev SourceLength (d : ℕ) := Fin (d^3)
def correction (d t : ℕ) := (d:ℝ)^14 - t*(d:ℝ)^4

variable {d : ℕ} (hd : 2 ≤ d)
theorem correction_large (hd : 2 ≤ d) {t : ℕ} (ht : t ≤ d^5) :
    (d:ℝ)^6 ≤ correction d t := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (1:ℝ) ≤ d := by linarith
  have h₁ : (t:ℝ) ≤ (d:ℝ)^5 := by exact_mod_cast ht
  have h₂ : (d:ℝ)^6 ≤ (d:ℝ)^9 := pow_le_pow_right₀ hp (by decide)
  have h₃ : (2:ℝ) ≤ (d:ℝ)^5 := hd'.trans (le_self_pow₀ hp (by decide))
  unfold correction
  linarith [mul_le_mul_of_nonneg_right h₁ (pow_nonneg (by positivity : (0:ℝ) ≤ d) 4),
    mul_le_mul_of_nonneg_right h₃ (pow_nonneg (by positivity : (0:ℝ) ≤ d) 9)]

include hd in
theorem correction_pos (t : Guess d) : 0 < correction d t.val :=
  lt_of_lt_of_le (by have hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 2) hd; positivity)
    (correction_large hd (Nat.le_of_lt_succ t.isLt))

include hd in
theorem tau_sq : 4 ≤ (d:ℝ)^4 := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact le_trans (by norm_num : (4:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) h _)

include hd in
theorem tau_pos : 0 < (d:ℝ)^4 := lt_of_lt_of_le (by norm_num) (tau_sq hd)

include hd in
theorem sigma_pos : 0 < (d:ℝ)^14 := by have hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 2) hd; positivity

def squaredError (e : SourceLength d → ℤ) := ∑ j, (e j).natAbs^2

theorem guess_bound {e : SourceLength d → ℤ} (he : ∀ j, (e j).natAbs ≤ d) :
    squaredError e ≤ d^5 := by
  calc
    _ ≤ ∑ _j : SourceLength d, d^2 := sum_le_sum fun j _ => Nat.pow_le_pow_left (he j) _
    _ = _ := by simp [SourceLength]; ring

def correctGuess (e : SourceLength d → ℤ) (he : ∀ j, (e j).natAbs ≤ d) : Guess d :=
  ⟨squaredError e,Nat.lt_succ_of_le (guess_bound he)⟩

theorem guess_variance (e : SourceLength d → ℤ) :
    variance ((d:ℝ)^4) (correction d (squaredError e)) e univ = (d:ℝ)^14 := by
  have hh : (squaredError e:ℝ) = ∑ j, (e j:ℝ)^2 := by
    unfold squaredError
    push_cast
    apply sum_congr rfl
    intro i _
    have hk : ((e i).natAbs:ℝ) = |(e i:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [hk,sq_abs]
  rw [variance,correction,hh]
  ring

variable {B C H q : ℕ} [NeZero q] (m : Moduli B C H q)
def reuseSampler (hd : 2 ≤ d) (t : Guess d)
    (D : SourceLength d → Row (Fin d) q) := compress (tau_pos hd) (correction_pos hd t) D

def nullLoss (d q : ℕ) := repackLoss (Fin d) (SourceLength d) q ((d:ℝ)^4)
def plantLoss (d q : ℕ) :=
  nullLoss d q + (d:ℝ)^3 * (6 * exp (-π*((d:ℝ)^4/2)))

include m in
theorem reuse_null (t : Guess d) (J : ℕ) :
    Close (J * nullLoss d q)
      ((Law.uniform _).bind fun D => (reuseSampler (q := q) hd t D).iid J)
      ((Law.uniform _).iid J) :=
  (null_compression (tau_pos hd) (correction_pos hd t) m (tau_sq hd)).reuse J

include m in
theorem reuse_planted (e : SourceLength d → ℤ) (he : ∀ j, (e j).natAbs ≤ d)
    (s : Fin d → ZMod q) (J : ℕ) :
    Close (J * plantLoss d q)
      ((Law.uniform (SourceLength d → Fin d → ZMod q)).bind fun A =>
        (reuseSampler hd (correctGuess e he) (publicSource e s A)).iid J)
      ((ordinary s (wrap (sigma_pos hd) q)).iid J) := by
  have h (j) : (e j:ℝ)^2 * (d:ℝ)^4 ≤ correction d (correctGuess e he).val := by
    have hh : |(e j:ℝ)| ≤ (d:ℝ) := by
      have he' : |e j| ≤ (d:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast he j
      exact_mod_cast he'
    have ht : (e j:ℝ)^2 ≤ (d:ℝ)^2 :=
      (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hh _)
    apply le_trans _ (correction_large hd (guess_bound he))
    linarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg (by positivity : (0:ℝ) ≤ d) 4)]
  have hh := (planted_compression (tau_pos hd) (correction_pos hd (correctGuess e he))
    m (tau_sq hd) e s h).reuse J
  have hx : wrap (variance_pos (tau_pos hd) (correction_pos hd (correctGuess e he)) e univ) q =
      wrap (sigma_pos hd) q := by
    congr 1
    exact guess_variance e
  rw [hx] at hh
  simpa only [SourceLength,Fintype.card_fin,Nat.cast_pow,plantLoss,nullLoss,reuseSampler] using hh

end Juntas.LWE
