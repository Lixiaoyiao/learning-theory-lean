import Juntas.FiniteRow
import Juntas.FiniteNoise
import Juntas.SupportDraw

/-! A fully specified transposed-matrix test with explicit finite
tables for the postprocessing, matrix fillers, secret and hybrid
index. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
open Gaussian
variable {d N q k m : ℕ} [NeZero q]

def rowError (d N m : ℕ) :=
  2*m*(((N:ℝ)+1)*auxLoss d) + 2*(1/(2:ℝ)^(d^2))

def boundedOptions (d N q m k : ℕ) [NeZero q] [NeZero (N.choose k)] [NeZero m] :
    Options (Fin N) q m k where
  main := auxiliary d q ((d:ℚ)^14)
  extra := auxiliary d q (2*k*(d:ℚ)^14)
  weight := Sampling.drawSupport N k (d^2)
  index := Sampling.draw m (d^2)

variable [NeZero (N.choose k)] [Nonempty (Weight (Fin N) k)] [NeZero m]
    {g : (Fin m → Response (Fin N) q) → ℝ}

theorem bounded_row_error (hd : 2 ≤ d) (hk : 0 < k) (hkd : k ≤ d) (hg : Test g)
    (A : Public (Fin d) (Fin N) q) (z : Response (Fin N) q) :
    |rowTest (sigma_pos hd) hk (Fin d) g A z -
      (boundedOptions d N q m k).run g A z| ≤ rowError d N m := by
  have ha := (boundedOptions d N q m k).close hg (sigma_pos hd) hk
    (aux_nonneg d) (by positivity : (0:ℝ) ≤ 1/2^(d^2))
    (primary_close hd) (extra_close hd hk hkd) (Sampling.draw_support N k (d^2))
    (Sampling.draw_close _ _) A z
  simpa only [rowError,Fintype.card_fin] using ha

theorem finite_advantage (hd : 2 ≤ d) (hk : 0 < k) (hkd : k ≤ d) (hg : Test g)
    (hs : 1/2 ≤ sparseAdv (sigma_pos hd) k g)
    (he : matrixGap d N q k m ((d:ℝ)^14) + 4*m*rowError d N m ≤ 1/10) :
    1/(5*m) ≤ advantage (Law.uniform _)
      (lweChallenge (I := Fin d) (wrap (sigma_pos hd) q)) randomResponse
      ((boundedOptions d N q m k).run g) := by
  have hm := NeZero.pos m
  have hl : 6 ≤ (d:ℝ)^14 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ d by exact_mod_cast hd) 14
    norm_num at hh
    linarith
  have h₀ := sparse_secret_reduction (I := Fin d) (sigma_pos hd) hk hl hm hg
  rw [Fintype.card_fin,Fintype.card_fin,div_le_iff₀ (by positivity)] at h₀
  have hh := advantage_near (Law.uniform _) (lweChallenge (wrap (sigma_pos hd) q))
    randomResponse (D := rowTest (sigma_pos hd) hk (Fin d) g)
    (D' := (boundedOptions d N q m k).run g) (bounded_row_error hd hk hkd hg)
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hh).2 (Nat.cast_nonneg (α := ℝ) m)
  rw [div_le_iff₀ (by positivity)]
  linarith only [he,h₀,h₁,hs]

end Juntas.LWE
