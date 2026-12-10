import LeanPapers.LowRankCuts.DNFTrainingQueries

/-! The integer resource bound in the exponential-logarithmic form of B.1. -/

namespace LeanPapers.LowRankCuts

theorem rationalDyadicLogCap_le_logarithmic {q : ℚ} (hq : 1 ≤ q) :
    (rationalDyadicLogCap q:ℝ) ≤ 2+2*Real.log (q:ℝ) := by
  let z := ⌈q⌉₊
  let j := Nat.log 2 z
  have hz : 0 < z := Nat.ceil_pos.mpr (zero_lt_one.trans_le hq)
  have hpow : (2:ℝ)^j ≤ (z:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hz.ne'
  have hc : (z:ℚ) ≤ 2*q := (Nat.ceil_lt_add_one (zero_le_one.trans hq)).le.trans (by linarith)
  have hc' : (z:ℝ) ≤ 2*(q:ℝ) := by exact_mod_cast hc
  have hq' : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hqpos : 0 < (q:ℝ) := zero_lt_one.trans_le hq'
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^j) (hpow.trans hc')
  rw [Real.log_pow,Real.log_mul (by norm_num) hqpos.ne'] at hlog
  have hlower : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg hq'
  have h₂ : ((j:ℝ)-1)*Real.log 2 ≤ Real.log (q:ℝ) := by linarith
  have hj : (j:ℝ) ≤ 1+2*Real.log (q:ℝ) := by
    by_cases h : (j:ℝ) ≤ 1
    · linarith
    · have hn := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hlower)
      nlinarith only [h₂,hn]
  unfold rationalDyadicLogCap
  push_cast
  change (j:ℝ)+1 ≤ _
  linarith

theorem rationalDNFTrainingQueries_manuscript_bound (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n s k : ℕ,
    ∀ ε : ℚ, 0 < ε → ε ≤ 1/2 →
    ∀ (f : Cube (Fin (n+1)) → ℚ) (t : RationalDNFTrainingTape n s r k ε),
      ((rationalDNFTrainingQueries n s r k ε f t).length:ℝ) ≤
        Real.exp (C*(1+(k:ℝ)+Real.log (8/(ε:ℝ))^2+Real.log ((s:ℝ)+1)+Real.log ((n:ℝ)+2))) := by
  obtain ⟨c,hc⟩ := rationalDNFTrainingQueries_quasipolynomial r
  refine ⟨32*((c:ℝ)+1),by positivity,fun n s k ε hε hεU f t => ?_⟩
  let L := rationalDNFLogPrecision (ε/8)
  let S := dnfWidthInputLog s
  let N := rationalDyadicLogCap (((n+1:ℕ):ℚ)+1)
  let E := 2*L^2+4*(k+S+1)+N
  let u := Real.log (8/(ε:ℝ))
  let v := Real.log ((s:ℝ)+1)
  let w := Real.log ((n:ℝ)+2)
  have h₁ : 1 ≤ 1/(ε/8:ℚ) := (one_le_div₀ (by positivity)).mpr (by linarith)
  have hLraw := rationalDyadicLogCap_le_logarithmic h₁
  have he : ((1/(ε/8:ℚ):ℚ):ℝ) = 8/(ε:ℝ) := by push_cast; ring
  rw [he] at hLraw
  have hL : (L:ℝ) ≤ 2+2*u := hLraw
  have hS : (S:ℝ) ≤ 2+2*v := by
    have h := rationalDyadicLogCap_le_logarithmic (q := (s:ℚ)+1)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
    push_cast at h
    exact h
  have hN : (N:ℝ) ≤ 2+2*w := by
    have he : (((n+1:ℕ):ℚ)+1) = (n:ℚ)+2 := by push_cast; ring
    unfold N w
    rw [he]
    have h := rationalDyadicLogCap_le_logarithmic (q := (n:ℚ)+2)
      (by linarith [Nat.cast_nonneg (α := ℚ) n])
    push_cast at h
    exact h
  have hLs : (L:ℝ)^2 ≤ 8*(1+u^2) := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2).trans (by nlinarith [sq_nonneg (u-1)])
  have hv : 0 ≤ v := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hw : 0 ≤ w := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hE : (E:ℝ) ≤ 32*(1+(k:ℝ)+u^2+v+w) := by
    unfold E
    push_cast
    linarith only [hLs,hS,hN,hv,hw,sq_nonneg u,Nat.cast_nonneg (α := ℝ) k]
  have hcount : ((rationalDNFTrainingQueries n s r k ε f t).length:ℝ) ≤ (2:ℝ)^(c*E) := by
    have ht := hc n s k ε hε f t
    change (rationalDNFTrainingQueries n s r k ε f t).length ≤ 2^(c*E) at ht
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (show ((rationalDNFTrainingQueries n s r k ε f t).length:ℝ) ≤ ((2^(c*E):ℕ):ℝ) from Nat.cast_le.mpr ht)
  refine hcount.trans ?_
  have hExp : (2:ℝ)^(c*E) = Real.exp ((c*E:ℕ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [hExp]
  apply Real.exp_le_exp.mpr
  push_cast
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h := mul_le_of_le_one_right (show 0 ≤ (c:ℝ)*(E:ℝ) by positivity) hlog
  have h' := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α := ℝ) c)
  have hnon : 0 ≤ 1+(k:ℝ)+u^2+v+w := by linarith [sq_nonneg u,Nat.cast_nonneg (α := ℝ) k]
  change _ ≤ 32*((c:ℝ)+1)*(1+(k:ℝ)+u^2+v+w)
  nlinarith [mul_nonneg (show (0:ℝ) ≤ 32 by norm_num) hnon]

end LeanPapers.LowRankCuts
