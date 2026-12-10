import LeanPapers.LowRankCuts.RandomTableDNF
import Mathlib.Data.Nat.Log

/-! A logarithmic ancillary width gives an inverse-polynomial bad-table probability. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

def plantedAuxiliaryWidth (N : ℕ) : ℕ := 4*Nat.clog 2 N+8

theorem plantedAuxiliaryWidth_tableSize {N : ℕ} (hN : 2 ≤ N) :
    256*N^4 ≤ 2^plantedAuxiliaryWidth N ∧ 2^plantedAuxiliaryWidth N ≤ 4096*N^4 := by
  have hPow : 2^plantedAuxiliaryWidth N = 256*(2^Nat.clog 2 N)^4 := by
    unfold plantedAuxiliaryWidth
    rw [pow_add, mul_comm 4, pow_mul]
    norm_num [Nat.mul_comm]
  rw [hPow]
  have hLow := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) N
  have hHigh : 2^Nat.clog 2 N ≤ 2*N := by
    have hpos := Nat.clog_pos (by decide : 1 < (2:ℕ)) hN
    have hlt := Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) hN
    rw [← Nat.succ_pred_eq_of_pos hpos,pow_succ]
    omega
  refine ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLow _),?_⟩
  calc
    _ ≤ 256*(2*N)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHigh _)
    _ = _ := by ring

noncomputable section

theorem plantedAuxiliaryWidth_tail_bound {N s : ℕ} {ν : ℝ}
    (hN : 2 ≤ N) (hs : s ≤ N) (hν : 0 < ν) (hInv : ν⁻¹ ≤ N) :
    let k := plantedAuxiliaryWidth N
    2*((3^k+1:ℕ):ℝ)^s * Real.exp (-(2:ℝ)^k*ν^2/2) ≤ (N:ℝ)⁻¹ := by
  let k := plantedAuxiliaryWidth N
  have hN₂ : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hK : (k:ℝ)+1 ≤ 9*N := by
    have hk : k+1 ≤ 9*N := by
      have hclog : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
      unfold k plantedAuxiliaryWidth
      omega
    exact_mod_cast hk
  have hSize : 256*(N:ℝ)^4 ≤ (2:ℝ)^k := by
    exact_mod_cast (plantedAuxiliaryWidth_tableSize hN).1
  have hNv : 1 ≤ (N:ℝ)*ν := by
    exact (div_le_iff₀ hν).mp (by simpa only [one_div] using hInv)
  have hRate : 128*(N:ℝ)^2 ≤ (2:ℝ)^k*ν^2/2 := by
    calc
      _ ≤ 128*(N:ℝ)^2*((N:ℝ)*ν)^2 := by
        have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hNv 2
        simpa only [one_pow,mul_one] using mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 128*(N:ℝ)^2)
      _ = 256*(N:ℝ)^4*ν^2/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSize (sq_nonneg ν)) zero_le_two
  have hLogSize : ((3^k+1:ℕ):ℝ)^s ≤ Real.exp (2*((k:ℝ)+1)*s) := by
    have hStep : ((3^k+1:ℕ):ℝ) ≤ (3:ℝ)^(k+1) := by
      push_cast
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := k)]
    have hThree : (3:ℝ) ≤ Real.exp 2 := by
      simpa only [show (2:ℝ)+1 = 3 by norm_num] using Real.add_one_le_exp (2:ℝ)
    calc
      _ ≤ ((3:ℝ)^(k+1))^s := pow_le_pow_left₀ (by positivity) hStep _
      _ ≤ ((Real.exp 2)^(k+1))^s := pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (by norm_num) hThree _) _
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; push_cast; congr 1; ring
  have hExpo : 1+2*((k:ℝ)+1)*s-(2:ℝ)^k*ν^2/2 ≤ -(N:ℝ) := by
    have hs' : (s:ℝ) ≤ N := by exact_mod_cast hs
    have hk0 : 0 ≤ (k:ℝ)+1 := by positivity
    have hKN : ((k:ℝ)+1)*s ≤ 9*(N:ℝ)^2 := by
      have h := mul_le_mul hK hs' (Nat.cast_nonneg _) (by positivity : 0 ≤ 9*(N:ℝ))
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hN₂) (show 0 ≤ (N:ℝ) by positivity)]
  change _ ≤ (N:ℝ)⁻¹
  calc
    _ ≤ Real.exp 1*Real.exp (2*((k:ℝ)+1)*s)*Real.exp (-(2:ℝ)^k*ν^2/2) := by
      have hTwo : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hTwo hLogSize (by positivity) (by positivity)) (by positivity)
    _ = Real.exp (1+2*((k:ℝ)+1)*s-(2:ℝ)^k*ν^2/2) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(N:ℝ)) := Real.exp_le_exp.mpr hExpo
    _ ≤ _ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (N:ℝ)])

theorem plantedAuxiliaryWidth_randomTable_failure {N s : ℕ} {ν : ℝ}
    (hN : 2 ≤ N) (hs : s ≤ N) (hν : 0 < ν) (hInv : ν⁻¹ ≤ N) :
    let k := plantedAuxiliaryWidth N
    eventMass (fun g : Cube (Cube (Fin k)) =>
      ∃ c ∈ smallDNFClass (Fin k) s, ν < |correlation (tableLabel g) c|) ≤ (N:ℝ)⁻¹ := by
  let k := plantedAuxiliaryWidth N
  have h := randomTable_smallDNF_corr_tail (J := Fin k) s hν
  rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h.trans (plantedAuxiliaryWidth_tail_bound hN hs hν hInv)

theorem plantedAuxiliaryWidth_generalization_tail {N : ℕ} {ν : ℝ}
    (hN : 2 ≤ N) (hν : 0 < ν) (hInv : ν⁻¹ ≤ N) :
    2*Real.exp (-(2:ℝ)^plantedAuxiliaryWidth N*ν^2/2) ≤ (N:ℝ)⁻¹ := by
  simpa only [pow_zero,mul_one] using
    (plantedAuxiliaryWidth_tail_bound (s := 0) hN (Nat.zero_le _) hν hInv)

end

end LeanPapers.LowRankCuts
