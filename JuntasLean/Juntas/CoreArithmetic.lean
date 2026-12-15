import Juntas.PairLength

/-! Finite inequalities for the entropy and residual size of the core.
Here x is t^α. All powers of two in this file have integer exponents. -/
noncomputable section
open Real
namespace Juntas.Pairing
variable {b t d : ℕ} {x : ℝ}

theorem core_slots (hb : 1 ≤ b) (ht : 64*b ≤ t) :
    1 ≤ t/(18*b) ∧ 9*b*(t/(18*b)+1) ≤ t ∧ t ≤ 36*b*(t/(18*b)) := by
  let k := t/(18*b)
  have hp : 0 < 18*b := by omega
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have ha : k*(18*b) ≤ t := Nat.div_mul_le_self _ _
  have he : t < (k+1)*(18*b) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self k)
  change 1 ≤ k ∧ 9*b*(k+1) ≤ t ∧ t ≤ 36*b*k
  exact ⟨hk,by nlinarith,by nlinarith⟩

theorem core_log (hb : 1 ≤ b) (hx : 64*(b:ℝ) ≤ x) :
    b ≤ ⌊x/2⌋₊ ∧ ⌊x/2⌋₊+b+5 ≤ ⌊x⌋₊ ∧
      3*x ≤ 8*((⌊x/2⌋₊-b:ℕ):ℝ) := by
  have hp : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hu := Nat.floor_le (by linarith : 0 ≤ x/2)
  have h₁ := Nat.lt_floor_add_one x
  have h₂ := Nat.lt_floor_add_one (x/2)
  have he : b ≤ ⌊x/2⌋₊ := Nat.le_floor (by linarith)
  have hh : (⌊x/2⌋₊:ℝ)+b+5 ≤ ⌊x⌋₊ := by linarith
  exact ⟨he,by exact_mod_cast hh,by rw [Nat.cast_sub he]; linarith⟩

theorem core_entropy (hb : 1 ≤ b) (hx : 64*(b:ℝ) ≤ x) (ht : x ≤ t)
    (ha : 256*d*(b:ℝ)^2 ≤ t*x) :
    2*b*d ≤ (⌊x/2⌋₊-b)*(t/(18*b)) := by
  let k := t/(18*b)
  let r := ⌊x/2⌋₊-b
  have hu : (t:ℝ) ≤ 36*b*k := by
    exact_mod_cast (core_slots hb (show 64*b ≤ t by exact_mod_cast hx.trans ht)).2.2
  have hr : 3*x ≤ 8*r := (core_log hb hx).2.2
  have hh := mul_le_mul hu hr (by linarith [Nat.cast_nonneg (α := ℝ) b]) (by positivity)
  have h₁ : 2*(b:ℝ)*d ≤ r*k := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : 0 < (b:ℝ))
    linarith only [ha,hh,show 0 ≤ (d:ℝ)*b^2 by positivity]
  exact_mod_cast h₁

theorem core_padding (hb : 1 ≤ b) (hx : 64*(b:ℝ) ≤ x) :
    9*b*(2^⌊x/2⌋₊+1) ≤ 2^⌊x⌋₊ := by
  have hh := (core_log hb hx).2.1
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  rw [pow_add,pow_add]
  have hl : b ≤ 2^b := Nat.lt_two_pow_self.le
  have he : 1 ≤ 2^⌊x/2⌋₊ := one_le_pow₀ (by decide)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ b from Nat.zero_le _),
    Nat.mul_le_mul_left (2^⌊x/2⌋₊) hl,Nat.zero_le (b * 2^⌊x/2⌋₊)]

end Juntas.Pairing
