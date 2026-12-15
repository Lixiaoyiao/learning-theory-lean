import Juntas.BlockParameters
import Juntas.SparseWitness
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Noise precision and bit budgets in the binary reduction. The
extra factor of two leaves a constant advantage margin for sampling
approximations. -/
noncomputable section
open Real
namespace Juntas.Trade
variable {N r m b s' q M : ℕ} {s v : ℝ}

def precision (N : ℕ) := Nat.clog 16 N
def noise (N : ℕ) := 1/(2:ℝ)^precision N

theorem ceiling_exact (N : ℕ) : precision N = (Nat.clog 2 N + 3)/4 := by
  have he (k : ℕ) : precision N ≤ k ↔ (Nat.clog 2 N + 3)/4 ≤ k := by
    rw [precision,Nat.clog_le_iff_le_pow (by decide),
      show (16:ℕ)^k = 2^(4*k) by rw [pow_mul]; rfl,← Nat.clog_le_iff_le_pow (by decide)]
    omega
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem precision_bound (N : ℕ) : N ≤ 2^(4*precision N) := by
  rw [pow_mul]
  exact Nat.le_pow_clog (by decide : 1 < 16) _

theorem precision_le (N : ℕ) : precision N ≤ N :=
  Nat.clog_le_of_le_pow ((show N ≤ 2^N from Nat.lt_two_pow_self.le).trans
    (Nat.pow_le_pow_left (by decide) _))

theorem noise_nonneg (N : ℕ) : 0 ≤ noise N := by unfold noise; positivity

theorem noise_le (N : ℕ) : noise N ≤ 1 :=
  (div_le_one (by positivity : (0:ℝ)<2^precision N)).mpr (one_le_pow₀ (by norm_num))

structure Fits (N r : ℕ) (s : ℝ) : Prop extends Parameters r s where
  enough : 100000 ≤ N
  relevance : 2^r ≤ N^2

namespace Fits
variable (h : Fits N r s)
include h

theorem size : r ≤ 8*precision N := by
  have hh := h.relevance.trans (Nat.pow_le_pow_left (precision_bound N) 2)
  rw [← pow_mul] at hh
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  omega

theorem noise_ok : 128 ≤ precision N ∧ 2*blocks r s+1 ≤ precision N := by
  have h₁ := h.size
  have h₂ := h.compatible
  have h₃ := h.large
  omega

theorem secret_size : weight r s ≤ Nat.log 2 N := by
  apply Nat.le_log_of_pow_le (by decide)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (by have := h.sparse.2.2.2; omega : weight r s*2 ≤ r)).trans
    h.relevance

theorem pad : blocks r s*(N+1) ≤ N^2 :=
  sparse_size (by have := h.enough; omega) (by
    have := h.noise_ok.2
    have := precision_le N
    omega)

end Fits

theorem budget_power (hn : 100000 ≤ N) (hv : 1 ≤ v)
    (hb : 1024*(v+1) ≤ (b:ℝ)) (hm : (m:ℝ) ≤ ((N^2:ℕ):ℝ)^v)
    (hM : M ≤ m+checkCount q+2000) (hq : q ≤ N^2) :
    (6*(2*M))^512 ≤ N^b := by
  have hn' : (100000:ℝ) ≤ N := by exact_mod_cast hn
  have hn₀ : (1:ℝ) ≤ N := by linarith
  have he : ((N^2:ℕ):ℝ) ≤ ((N^2:ℕ):ℝ)^v :=
    Real.self_le_rpow_of_one_le (by exact_mod_cast one_le_pow₀ (by omega : 1 ≤ N)) hv
  have hq' : (q:ℝ) ≤ ((N^2:ℕ):ℝ)^v := (by exact_mod_cast hq : (q:ℝ) ≤ ((N^2:ℕ):ℝ)).trans he
  have ht : 1 ≤ ((N^2:ℕ):ℝ)^v := le_trans (by exact_mod_cast one_le_pow₀ (n := 2) (by omega : 1 ≤ N)) he
  have hl : ((6*(2*M):ℕ):ℝ) ≤ 100000*((N^2:ℕ):ℝ)^v := by
    have hh : 6*(2*M) ≤ 12*(m+512*(q+8)+2000) := by unfold checkCount at hM; omega
    have hh' := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast at hh' ⊢
    push_cast at hm hq' ht
    linarith
  have hx := hl.trans (mul_le_mul_of_nonneg_right hn' (by positivity))
  have hx' : ((6*(2*M):ℕ):ℝ) ≤ (N:ℝ)^(1+2*v) := by
    rw [rpow_add (by linarith : (0:ℝ)<N),rpow_one,rpow_mul (by positivity : (0:ℝ) ≤ N),rpow_ofNat]
    simpa only [Nat.cast_pow] using hx
  have hy := pow_le_pow_left₀ (by positivity) hx' 512
  rw [← Real.rpow_mul_natCast (by positivity)] at hy
  have hz := hy.trans (Real.rpow_le_rpow_of_exponent_le hn₀
    (show (1+2*v)*(512:ℕ) ≤ (b:ℝ) by push_cast; linarith))
  rw [Real.rpow_natCast] at hz
  exact_mod_cast hz

end Juntas.Trade
