import Juntas.PairLength

/-! The size t of the logarithmic relevance bound satisfies
t = o(d^β) for β > 1/(1+α). -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Pairing
open LWE
variable {α β : ℝ}

theorem length_little (ha : 0 < α) (ha' : α ≤ 1) (hβ : 1/(1+α) < β) :
    Little (fun d => (lengthAt α d:ℝ)) (sourceScale β) := by
  intro ε he
  let a := (β*(1+α)-1)/2
  have hp : 0 < 1+α := by positivity
  have hab : 0 < a := by
    rw [div_lt_iff₀ hp] at hβ
    unfold a
    linarith
  let C := √(ε^(1+α)/1024)
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [bits_little hab C hc,eventually_ge_atTop 1] with d hb hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh := pow_le_pow_left₀ (by positivity) hb 2
  unfold sourceScale at *
  rw [mul_pow,show C^2=ε^(1+α)/1024 by exact sq_sqrt (by positivity),
    ← rpow_mul_natCast (by positivity),Nat.cast_ofNat] at hh
  apply (rpow_le_rpow_iff (by positivity) (by positivity) hp).mp
  rw [mul_rpow he.le (by positivity),← rpow_mul hd'.le]
  have hscale : (d:ℝ)^(β*(1+α)) = d * (d:ℝ)^(a*2) := by
    have heq : β*(1+α) = 1+a*2 := by unfold a; ring
    rw [heq,rpow_add hd',rpow_one]
  rw [hscale]
  refine (length_upper ha ha' hd).trans ?_
  unfold amount
  linarith only [mul_le_mul_of_nonneg_left hh hd'.le]

theorem input_below (ha : 0 < α) (ha' : α ≤ 1) (hβ : 1/(1+α) < β) :
    Below β (inputLength α) :=
  Fast.tape (length_little ha ha' hβ)

theorem one_exponent (ha : 0 < α) : 1/(1+α) < 1 := by
  rw [div_lt_one (by positivity)]
  linarith

theorem length_small (ha : 0 < α) (ha' : α ≤ 1) :
    ∀ᶠ d in atTop, lengthAt α d ≤ d := by
  filter_upwards [length_little ha ha' (one_exponent ha) 1 (by norm_num)] with d hh
  rw [sourceScale,rpow_one,one_mul] at hh
  exact_mod_cast hh

theorem width_dominates (ha : 0 < α) (ha' : α ≤ 1) :
    ∀ᶠ d in atTop, 64*(qBits d:ℝ) ≤ (lengthAt α d:ℝ)^α := by
  filter_upwards [bits_little (half_pos ha) (1/64) (by norm_num),
    eventually_ge_atTop 1] with d hb hd
  have hs : (d:ℝ) ≤ (lengthAt α d:ℝ)^2 := by exact_mod_cast length_square ha ha' hd
  have hh := rpow_le_rpow (by positivity) hs (half_pos ha).le
  rw [← rpow_natCast_mul (by positivity),Nat.cast_ofNat,show 2*(α/2)=α by ring] at hh
  unfold sourceScale at hb
  linarith only [hb,hh]

theorem width_le (ha : 0 < α) (ha' : α ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    (lengthAt α d:ℝ)^α ≤ lengthAt α d :=
  (rpow_le_rpow_of_exponent_le (by exact_mod_cast length_pos ha hd : 1 ≤ (lengthAt α d:ℝ)) ha').trans_eq (rpow_one _)

end Juntas.Pairing
