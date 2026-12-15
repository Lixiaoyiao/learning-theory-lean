import Juntas.CoreArithmetic
import Juntas.LengthRate
import Juntas.PairCost

/-! All side conditions of the reduction from correlated examples. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Pairing
open LWE
variable {α : ℝ}

structure Large (α : ℝ) (d : ℕ) : Prop where
  positive : 0 < α
  bounded : α ≤ 1
  big : 2 ≤ d
  room : 64*(qBits d:ℝ) ≤ (lengthAt α d:ℝ)^α
  short : lengthAt α d ≤ d

theorem large_eventually (ha : 0 < α) (ha' : α ≤ 1) :
    ∀ᶠ d in atTop, Large α d := by
  filter_upwards [eventually_ge_atTop 2,width_dominates ha ha',length_small ha ha']
    with d hd hh hs
  exact ⟨ha,ha',hd,hh,hs⟩

variable {d : ℕ}

def correlation (α : ℝ) (n : ℕ) := 1/(2:ℝ)^digits α (Nat.log 2 n)

theorem corr_eq (α : ℝ) (d : ℕ) :
    correlation α (inputLength α d) = 1/(2:ℝ)^digits α (lengthAt α d) := by
  rw [correlation,inputLength,Nat.log_pow (by decide)]

namespace Large
variable (h : Large α d)
include h

theorem dom : (lengthAt α d:ℝ)^α ≤ lengthAt α d :=
  width_le h.positive h.bounded (by have := h.big; omega)

theorem ample : 64*qBits d ≤ lengthAt α d := by exact_mod_cast h.room.trans h.dom

theorem positions : 9*qBits d*(sparsityAt α d + 1) ≤ lengthAt α d :=
  (core_slots (qBits_pos d) h.ample).2.1

theorem encoding : qBits d ≤ innerLog α d := (core_log (qBits_pos d) h.room).1

theorem sparsity :
    1 ≤ sparsityAt α d ∧ sparsityAt α d ≤ columnsAt α d ∧ sparsityAt α d ≤ d := by
  have hk : sparsityAt α d ≤ d := (Nat.div_le_self _ _).trans h.short
  have hn : d ≤ columnsAt α d := (kfits h.big).trans (Nat.pow_le_pow_right (by decide) h.encoding)
  exact ⟨(core_slots (qBits_pos d) h.ample).1,hk.trans hn,hk⟩

theorem volume :
    modulus d^d * 2^d ≤ (columnsAt α d).choose (sparsityAt α d) := by
  apply high_entropy h.big h.sparsity.2.2 h.encoding
  refine core_entropy (qBits_pos d) h.room h.dom ?_
  have hl := length_lower h.positive (by have := h.big; omega : 1 ≤ d)
  have hp : 0 < (lengthAt α d:ℝ) := by exact_mod_cast length_pos h.positive (by have := h.big; omega : 1 ≤ d)
  rw [rpow_add hp,rpow_one] at hl
  exact hl

theorem core_le : coreSize α d ≤ 2^digits α (lengthAt α d) :=
  core_padding (qBits_pos d) h.room

theorem fits : coreSize α d ≤ inputLength α d := by
  apply h.core_le.trans
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.floor_le_of_le h.dom

theorem rejection : coreSize α d * correlation α (inputLength α d) ≤ 1 := by
  rw [corr_eq,mul_one_div,div_le_one (by positivity)]
  exact_mod_cast h.core_le

end Large

theorem entropy (ha : 0 < α) (ha' : α ≤ 1) :
    Entropy (columnsAt α) (sparsityAt α) :=
  entropy_of_choose ((large_eventually ha ha').mono (fun _ h => h.volume))

theorem small_input (ha : 0 < α) (ha' : α ≤ 1) :
    Subexp (inputLength α) := (input_below ha ha' (one_exponent ha)).subexp le_rfl

theorem small_columns (ha : 0 < α) (ha' : α ≤ 1) : Subexp (columnsAt α) := by
  apply (small_input ha ha').mono
  filter_upwards [large_eventually ha ha'] with d h
  have hb : 0 < 9*qBits d := by have := qBits_pos d; omega
  exact le_trans (b := coreSize α d)
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hb)) h.fits

end Juntas.Pairing
