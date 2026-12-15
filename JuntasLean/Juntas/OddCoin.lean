import Juntas.XorNoise

/-! Distribution of the bit added to a planted response, including
the independent final correction. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
variable {p η : ℝ} {k : ℕ} {J : Type} [Fintype J] [DecidableEq J]

theorem sign_determines (μ ν : Law Bool) (h : μ.mean signBit = ν.mean signBit) : μ = ν := by
  have hu := μ.total
  have hv := ν.total
  simp [Law.mean,signBit] at h hu hv
  exact Law.ext (fun x => by cases x <;> linarith)

theorem coin_sign (hp : 0 ≤ p) (hp' : p ≤ 1) : (coin p hp hp').mean signBit = 1-2*p := by
  simp [Law.mean,signBit,coin]
  ring

def bitsError (J : Type) [Fintype J] [DecidableEq J] (h : Valid p η k) :=
  (errors J p h.nonneg (by linarith [h.small])).prodLaw (coin (extra p η k) h.extra_pos h.extra_le)

def errorSum (z : Cube J × Bool) := vote univ z.1 ^^ z.2

theorem error_law (h : Valid p η k) (hk : Fintype.card J = k) :
    (bitsError J h).map errorSum = coin η h.target_pos h.target_le := by
  apply sign_determines
  rw [bitsError,Law.mean_map,Law.mean_prodLaw,coin_sign]
  simp only [errorSum,signBit_xor,Law.mean_smul,coin_sign,Law.mean_mul]
  have he : (errors J p h.nonneg (by linarith [h.small])).mean (fun z => signBit (vote univ z)) =
      (1-2*p)^k := by
    simp only [vote_sign,errors]
    rw [Law.mean_piLaw _ (fun _ x => signBit x)]
    simp only [coin_sign,prod_const,card_univ,hk]
  rw [he]
  exact h.adjustment

end Juntas.XOR
