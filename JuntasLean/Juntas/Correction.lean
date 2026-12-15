import Juntas.SignedCube
import Juntas.CapsMass
import Juntas.WordNoise
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The exact signed correction for capped word noise. -/
noncomputable section
open Finset Real
namespace Juntas.Decoding
variable {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hη : η < 1/2)

def correction (ι : Type) [Fintype ι] [DecidableEq ι] (h₀ : 0 ≤ η)
    (h₁ : η ≤ 1) (hη : η < 1/2) :
    Signed shift (errors ι η h₀ h₁) ((errors ι η h₀ h₁).map (capErrors 2)) where
  k := conv (inverseNoise η) ((errors ι η h₀ h₁).map (capErrors 2)).w
  total := by rw [conv_total,inv_mass hη,Law.total,one_mul]
  correct y := by
    change conv (errors ι η h₀ h₁).w (conv (inverseNoise η) _) y = _
    rw [conv_assoc,inverse_identity h₀ h₁ hη,conv_delta]
  left x y := by rw [← shift_assoc,shift_cancel,zeros_shift]
  right := shift_involutive

def excess (b : ℕ) (η : ℝ) :=
  (2:ℝ) * b.choose 3 * η^3 * (1/(1-2*η))^b

theorem correction_mass (ι : Type) [Fintype ι] [DecidableEq ι] :
    absMass (correction ι h₀ h₁ hη).k ≤ 1 + excess (Fintype.card ι) η := by
  have hh : conv (inverseNoise η) (errors ι η h₀ h₁).w = delta := by
    rw [conv_comm,inverse_identity h₀ h₁ hη]
  let μ := errors ι η h₀ h₁
  refine le_trans (conv_deviation _ _ ((μ.map (capErrors 2)).w) hh) ?_
  apply add_le_add_right
  have hn : 0 ≤ absMass (inverseNoise (ι := ι) η) :=
    sum_nonneg (fun _ _ => abs_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left (cap_deviation h₀ h₁ ι) hn) ?_
  rw [inv_norm h₀ hη,excess]
  exact le_of_eq (by ring)

def allRaw (J : Type) [Fintype J] [DecidableEq J] :=
  Law.piLaw (fun _ : J => errors Bits η h₀ h₁)

def rowAdd {J : Type} (a b : J → Word) (j : J) := shift (a j) (b j)

def signedRow (J : Type) [Fintype J] [DecidableEq J] (h₀ : 0 ≤ η)
    (h₁ : η ≤ 1) (hη : η < 1/2) :
    Signed rowAdd (allRaw h₀ h₁ J) (allNoise h₀ h₁ J) :=
  (correction Bits h₀ h₁ hη).power J

theorem row_mass (J : Type) [Fintype J] [DecidableEq J] :
    absMass (signedRow J h₀ h₁ hη).k ≤ exp (Fintype.card J * excess 512 η) := by
  rw [signedRow,Signed.power_mass,exp_nat_mul]
  have he := correction_mass h₀ h₁ hη Bits
  rw [Fintype.card_fin] at he
  exact pow_le_pow_left₀ (correction Bits h₀ h₁ hη).mass_pos.le
    (he.trans (by linarith [Real.add_one_le_exp (excess 512 η)])) _

theorem row_sampling (J : Type) [Fintype J] [DecidableEq J] :
    (signedRow J h₀ h₁ hη).sample = Law.piLaw (fun _ : J => (correction Bits h₀ h₁ hη).sample) := by
  ext z
  change |∏ i, (correction Bits h₀ h₁ hη).k (z i)| /
    absMass ((correction Bits h₀ h₁ hη).power J).k =
    ∏ i, |(correction Bits h₀ h₁ hη).k (z i)| / absMass (correction Bits h₀ h₁ hη).k
  rw [Signed.power_mass,Finset.abs_prod,prod_div_distrib,prod_const,card_univ]

end Juntas.Decoding
