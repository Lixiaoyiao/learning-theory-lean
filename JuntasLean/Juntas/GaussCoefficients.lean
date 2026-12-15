import Juntas.Taylor
import Juntas.Clip

/-! Rational approximation of each unnormalized Gaussian mass.
The argument is divided by 10(L+1)^2 before evaluating the series.
Taking this many powers restores the required scale. -/
open Real
namespace Juntas.Numeric

def divisor (L : ℕ) := 10*(L+1)^2
def precision (p L : ℕ) := p + Nat.clog 2 (divisor L) + 1

def arg (V : ℚ) (n : ℤ) (p L : ℕ) : ℚ :=
  -circular p * ((n:ℚ)^2 / V / divisor L)

def coeff (V : ℚ) (p L : ℕ) (n : ℤ) : ℚ :=
  let r := precision p L
  if n = 0 then 1 else (clip (series (arg V n r L) r))^divisor L

theorem divisor_pos (L : ℕ) : 0 < divisor L := by unfold divisor; positivity

theorem coeff_range (V : ℚ) (p L : ℕ) (n : ℤ) :
    0 ≤ coeff V p L n ∧ coeff V p L n ≤ 1 := by
  unfold coeff
  split
  · norm_num
  exact ⟨pow_nonneg (clip_range _).1 _,pow_le_one₀ (clip_range _).1 (clip_range _).2⟩

theorem split_ratio {V : ℚ} (hv : 1 ≤ V) {L : ℕ} (n : Small L) :
    0 ≤ (n.val:ℝ)^2/V/divisor L ∧ (n.val:ℝ)^2/V/divisor L ≤ 1/10 := by
  have hv' : 1 ≤ (V:ℝ) := by exact_mod_cast hv
  have hp : 0 < (V:ℝ) := by linarith
  have hl := divisor_pos L
  have hn : |(n.val:ℝ)| ≤ L := by exact_mod_cast small_abs n
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  refine (div_le_self (sq_nonneg _) hv').trans ?_
  have hx := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs] at hx
  unfold divisor
  push_cast
  nlinarith

theorem arg_bounds {V : ℚ} (hv : 1 ≤ V) (r : ℕ) {L : ℕ} (n : Small L) :
    (arg V n.val r L:ℝ) ≤ 0 ∧ |(arg V n.val r L:ℝ)| ≤ 1/2 ∧
    |-(π * ((n.val:ℝ)^2/V/divisor L)) - arg V n.val r L| ≤ delta r := by
  obtain ⟨hp,hu⟩ := circular_bounds r
  obtain ⟨hl,hh⟩ := split_ratio hv n
  unfold arg
  push_cast
  have he := mul_le_mul hu hh hl (by norm_num)
  refine ⟨by linarith [mul_nonneg hp.le hl],?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith [mul_nonneg hp.le hl]
  rw [neg_mul,neg_sub_neg,← sub_mul,abs_mul,abs_of_nonneg hl,abs_sub_comm]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (circular_error _)

theorem bit_room (p L : ℕ) : (delta (precision p L)+delta (precision p L))*divisor L ≤ delta p := by
  rw [delta_eq,delta_eq,precision,pow_succ,pow_add]
  have hp : (divisor L:ℝ) ≤ 2^Nat.clog 2 (divisor L) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (divisor L)
  field_simp
  linarith

theorem coeff_bound {V : ℚ} (hv : 1 ≤ V) (p : ℕ) {L : ℕ} (n : Small L) :
    |Gaussian.raw V n.val - (coeff V p L n.val:ℝ)| ≤ delta p := by
  let r := precision p L
  let u := -(π * ((n.val:ℝ)^2/V/divisor L))
  let y := clip (series (arg V n.val r L) r)
  have hy : 0 ≤ (y:ℝ) ∧ (y:ℝ) ≤ 1 := by exact_mod_cast clip_range (series (arg V n.val r L) r)
  have h₀ : u ≤ 0 := neg_nonpos.mpr (mul_nonneg pi_pos.le (split_ratio hv n).1)
  obtain ⟨ha,hb,he⟩ := arg_bounds hv r n
  have hs : |exp u-(y:ℝ)| ≤ delta r+delta r :=
    le_trans (abs_sub_le _ (exp (arg V n.val r L)) _) (add_le_add
      ((exp_diff h₀ ha).trans he)
      ((clip_error _ (exp_pos _).le (exp_le_one_iff.mpr ha)).trans (series_error hb r)))
  have hh : Gaussian.raw V n.val = exp u ^ divisor L := by
    have hl := divisor_pos L
    rw [Gaussian.raw,← exp_nat_mul]
    congr 1
    unfold u
    field_simp
  by_cases hn : n.val = 0
  · simp only [coeff,hn,if_true,Gaussian.raw]
    simp
    exact (delta_positive _).le
  rw [hh]
  simp only [coeff,if_neg hn,Rat.cast_pow]
  exact (restore (exp_pos _).le (exp_le_one_iff.mpr h₀) hy.1 hy.2 hs _).trans (bit_room p L)

end Juntas.Numeric
