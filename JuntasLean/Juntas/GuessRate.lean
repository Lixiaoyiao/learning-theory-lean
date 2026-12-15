import Juntas.DecoderCost
import Juntas.Threshold

/-! The enumeration cost and the quantitative LPN assumption P.
At most one positive and one inverse exponent are needed for an
arbitrary clock at zero rate, even on a subsequence. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
variable {k : ℕ → ℕ} {a : ℝ} {T M : ℕ → ℕ}

def challengeCap (u : ℕ) := 2^((Nat.log 2 (dimension u))^2)
def fullCost (u k t m p : ℕ) := branches k * branchData u k t m ^ p

theorem cap_value (u : ℕ) : challengeCap u = 2^((6*u)^2) := by
  rw [challengeCap,dimension,Nat.log_pow (by decide)]

theorem rate_cap (h : Regime k) (hf : AtRate k 0 (fun u => (T u:ℝ))) :
    ∀ᶠ u in atTop, T u ≤ challengeCap u := by
  filter_upwards [h.fits,hf (1/2) (by norm_num)] with u hu ht
  have hh : (T u:ℝ) ≤ (challengeCap u:ℝ) := by
    refine le_trans (le_abs_self _) (ht.trans ?_)
    rw [cap_value,Nat.cast_pow,Nat.cast_ofNat,budget,← le_log_iff_exp_le (by positivity),
      scale,sizeLog_eq,log_pow]
    push_cast
    have he : (k u:ℝ) ≤ 8*u := by exact_mod_cast hu
    have hl : 0 < log 2 := log_pos (by norm_num)
    have hh := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (u:ℝ)*log 2)
    linarith only [hh,show 0 ≤ (u:ℝ)^2 * log 2 by positivity]
  exact_mod_cast hh

theorem price_cap (h : Regime k) (hm : AtRate k 0 (fun u => (M u:ℝ))) :
    ∀ᶠ u in atTop, 40*M u ≤ challengeCap u := by
  apply rate_cap h
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  exact (h.constant 40).mul_zero hm

theorem guess_log (u j : ℕ) (c : ℝ) (h : (j:ℝ) ≤ c*(8*u)) :
    (guesses j:ℝ) ≤ budget u j (256*c) := by
  rw [guesses,Nat.cast_pow,Nat.cast_ofNat,budget,← log_le_iff_le_exp (by positivity),
    scale,sizeLog_eq,log_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he : 2*((j/2:ℕ):ℝ) ≤ (j:ℝ) := by exact_mod_cast (by omega : 2*(j/2) ≤ j)
  linarith only [mul_le_mul_of_nonneg_left (he.trans h) (by positivity : 0 ≤ (j:ℝ)*log 2)]

theorem guesses_linear (h : ∀ᶠ u in atTop, (k u:ℝ) ≤ a*(8*u)) :
    AtRate k (256*a) (fun u => (guesses (k u):ℝ)) :=
  AtRate.of_bound (h.mono fun _ hu =>
    (abs_of_nonneg (Nat.cast_nonneg _)).trans_le (guess_log _ _ _ hu))

theorem guesses_sublinear (h : Little (fun u => (k u:ℝ)) (fun u => 8*u)) :
    AtRate k 0 (fun u => (guesses (k u):ℝ)) := by
  intro ε he
  filter_upwards [h (ε/256) (by positivity)] with u hu
  rw [abs_of_nonneg (by positivity),zero_add,show ε = 256*(ε/256) by ring]
  exact guess_log _ _ _ hu

theorem decoder_time (h : Regime k) (hg : AtRate k a (fun u => (guesses (k u):ℝ)))
    (ht : AtRate k 0 (fun u => (T u:ℝ))) (hm : AtRate k 0 (fun u => (M u:ℝ))) (p : ℕ) :
    AtRate k a (fun u => (fullCost u (k u) (T u) (M u) p:ℝ)) := by
  simp only [fullCost,branches,Nat.cast_mul]
  exact (hg.mul_zero h.color_rate).mul_zero (h.branch_rate ht hm p)

theorem decoder_below (h : Regime k) (hg : AtRate k a (fun u => (guesses (k u):ℝ)))
    (ht : AtRate k 0 (fun u => (T u:ℝ))) (hm : AtRate k 0 (fun u => (M u:ℝ)))
    (p : ℕ) {γ : ℝ} (ha : a < γ) :
    ∀ᶠ u in atTop, (fullCost u (k u) (T u) (M u) p:ℝ) ≤ budget u (k u) γ := by
  filter_upwards [decoder_time h hg ht hm p (γ-a) (sub_pos.mpr ha)] with u hu
  rwa [show a+(γ-a) = γ by ring,abs_of_nonneg (Nat.cast_nonneg _)] at hu

end Juntas.Decoding
