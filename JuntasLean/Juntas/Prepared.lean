import Juntas.CappedAffine
import Juntas.Thirteen

/-! Actual bounded-bit sparse test with the paper's word length and
truncation radius. The common denominator and support bounds are
stored in the prepared encoder. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
open Gaussian
variable {d n k N m r : ℕ}

def inputLaw (d : ℕ) :=
  Numeric.resulting ((d:ℚ)^14) (2*d^2) (truncRadius d)

abbrev Prepared (d n k N : ℕ) :=
  Encoding (inputLaw d) (widthBound d) (halfMod d) (modulus d) (qBits d)
    k ((2*d^2+1)*(k+1)) (Fin N) (Fin n)

theorem prepare (hd : 6 ≤ d) (hkd : k ≤ d) (hn : 9*qBits d*(N+1) ≤ n) :
    Nonempty (Prepared d n k N) := by
  exact encoding_exists (size_parameters (by omega : 2 ≤ d)) (inputLaw d)
    (Numeric.tickets_law _ _ _).1 (bit_length d) (by simpa using hn) (error_size hd hkd)

theorem inputLaw_error (hd : 2 ≤ d) :
    Close (lawError ((d:ℝ)^14) (truncRadius d) (finitePrecision d))
      (wrap (sigma_pos hd) (modulus d)) ((inputLaw d).map (fun x => (x.val:ZMod (modulus d)))) := by
  have he : 1 ≤ (d:ℚ)^14 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
  have hp : 0 < (↑((d:ℚ)^14):ℝ) := by exact_mod_cast (zero_lt_one.trans_le he)
  have hh := Numeric.computed_gaussian he (2*d^2) (truncRadius d) (modulus d) hp
  simpa only [lawError,finitePrecision,Nat.cast_pow,Nat.cast_ofNat,Rat.cast_pow,
    Rat.cast_natCast,inputLaw] using hh

structure Device (d n k N : ℕ) where
  code : Prepared d n k N
  sampler : code.Sampler (d^2)

theorem device_exists (hd : 6 ≤ d) (hkd : k ≤ d) (hn : 9*qBits d*(N+1) ≤ n) :
    Nonempty (Device d n k N) := by
  obtain ⟨U⟩ := prepare hd hkd hn
  obtain ⟨R⟩ := U.sampler_exists (d^2)
  exact ⟨⟨U,R⟩⟩

namespace Device
variable (U : Device d n k N) {X Ω : Type} [Fintype X] [Fintype Ω]
    (ν : Law Ω) (eval : X → Cube (Fin n) → Ω → Bool)
    (A : Learner (Cube (Fin n)) X m)

def test := U.code.detector ν eval A U.sampler

theorem valid : Test (U.test ν eval A) :=
  U.code.detector_test ν eval A U.sampler

theorem gap [Nonempty (Weight (Fin N) k)] (hd : 2 ≤ d)
    (hr : 9*qBits d*(k+1) ≤ r)
    (hs : ∀ f : Cube (Fin n) → Bool, IsJunta f r →
      2/3-1/20 ≤ success ν eval A (labeled f) (1/4))
    (hl : tableLoss d k m + 2*implementationLoss m (d^2) ≤ 1/10) :
    1/2 ≤ sparseAdv (sigma_pos hd) k (U.test ν eval A) :=
  U.code.detector_advantage ν eval A U.sampler (sigma_pos hd) (inputLaw_error hd) hr hs hl

end Device
end Juntas.LWE
