import Juntas.GuessRate
import Juntas.CountBounds

/-! A single envelope bounds the integer sizes relevant to all
finite-precision losses, even in the logarithmic regime. -/
noncomputable section
open Finset
namespace Juntas.Decoding

def envelopeSize (u : ℕ) := 2^(40000*u^2)

variable {u k m : ℕ}

theorem envelope_cap (hu : 512 ≤ u) (hk : k ≤ 8*u) (hm : m ≤ challengeCap u) :
    1 ≤ envelopeSize u ∧ population u ≤ envelopeSize u ∧ m ≤ envelopeSize u ∧
    guesses k ≤ envelopeSize u ∧ colorTries k ≤ envelopeSize u := by
  unfold envelopeSize
  have hs : 8*u ≤ u^2 := by nlinarith
  refine ⟨one_le_pow₀ (by decide),Nat.pow_le_pow_right (by decide : 0 < 2) (by omega),
    hm.trans ?_,?_,?_⟩
  · rw [cap_value]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  · unfold guesses
    apply Nat.pow_le_pow_right (by decide)
    have h : k*(k/2) ≤ (8*u)*(8*u) := Nat.mul_le_mul hk (by omega)
    linarith only [h,sq_nonneg u]
  refine (Nat.mul_le_mul (by decide : 6 ≤ (2:ℕ)^3)
    (Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) k)).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem slack_envelope (hu : 512 ≤ u) :
    4096 * (envelopeSize u)^4 ≤ 2^population u := by
  have hh := polynomial_slack (t := u) (by omega)
  have he : 12+40000*u^2*4 ≤ population u := by
    have hp : u^2*512^3 ≤ u^5 := by
      have h : (512:ℕ)^3 ≤ u^3 := Nat.pow_le_pow_left hu 3
      rw [show u^5 = u^2*u^3 by ring]
      exact Nat.mul_le_mul_left _ h
    have hn : u^5 ≤ (2*u+2)^5 := Nat.pow_le_pow_left (by omega) _
    have ht : 2^u ≤ population u := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hx : 1 ≤ u^2 := one_le_pow₀ (by omega)
    omega
  rw [envelopeSize,← pow_mul,show 4096 = (2:ℕ)^12 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) he

end Juntas.Decoding
