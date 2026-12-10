import LeanPapers.LowRankCuts.DNFFullSerial

/-! Sharp enough confidence accounting for the unchanged DNF schedule on a
finite source of fair random bits. -/

namespace LeanPapers.LowRankCuts

theorem logarithmicBoostConfidence_seventeen_twentyfourths : logarithmicBoostConfidenceBudget (17/24) := by
  intro η
  let M := boostCap η
  let A := Nat.log 2 (6*M)+1
  let N := 6*M*(A+1)
  have hM : 0 < M := by dsimp [M, boostCap]; omega
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  have hweak : (1/2:ℝ)^A ≤ 1/(6*(M:ℝ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      geometric_failure_at_logarithmic_count (p := 1/2) (by norm_num) le_rfl (show 0 < 6*M by positivity)
  have hf : (1/2 : ℝ)^(Nat.log 2 N+1) ≤ 1/(N:ℝ) :=
    geometric_failure_at_logarithmic_count (p := 1/2) (by norm_num) le_rfl (show 0 < N by unfold N; positivity)
  have hg : (3/4:ℝ)^(Nat.log 2 N+1) ≤ 3/4 := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (pow_le_one₀ (n := Nat.log 2 N) (by norm_num) (by norm_num)) (by norm_num : (0:ℝ) ≤ 3/4)
  have hval : (19/32:ℝ)^(2*(Nat.log 2 N+1)) ≤ (1/(N:ℝ))*(3/4) := by
    rw [pow_mul]
    calc
      _ ≤ ((1/2:ℝ)*(3/4))^(Nat.log 2 N+1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (1/2:ℝ)^(Nat.log 2 N+1)*(3/4:ℝ)^(Nat.log 2 N+1) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul hf hg (by positivity) (by positivity)
  have hval' : ((A:ℝ)+1)*(19/32:ℝ)^(2*(Nat.log 2 N+1)) ≤ 1/(8*(M:ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hval (show 0 ≤ ((A:ℝ)+1) by positivity)
    have he : ((A:ℝ)+1)*((1/(N:ℝ))*(3/4)) = 1/(8*(M:ℝ)) := by
      dsimp [N]
      push_cast
      field_simp
      ring
    rwa [he] at h
  change (M:ℝ)*((1/2:ℝ)^A+((A:ℝ)+1)*(19/32:ℝ)^(2*(Nat.log 2 N+1))) ≤ 1 - 17/24
  refine (mul_le_mul_of_nonneg_left (add_le_add hweak hval') hMp.le).trans_eq ?_
  field_simp
  ring

/-- The unchanged training schedule, fed by its capped fixed-length fair
input with five additional attempts at each rejection step, attains the paper's two-thirds
probability without conditioning on successful tape generation. -/
theorem dnfFullSerialTraining_probability_two_thirds (n s r k : ℕ) (hr : 0 < r) {ε : ℚ}
    (hε : 0 < ε) (hε' : ε < 1/2) (f : Cube (Fin (n+1)) → Bool) :
    let cap := dnfFairTrainingCap n s r k ε 5
    let codec := dnfFairTrainingCodec(n,s,r,k,ε,cap)
    let labels := rationalBit ∘ f
    (2/3 : ℝ) ≤ eventMass (fun bits : Cube (Fin codec.width) =>
      match (dnfFullSerialTraining(n,s,r,k,ε,cap,f,bits)).value with
      | none => False
      | some model =>
        signedError (realCast labels) (realCast (fun x => (model x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' boundedReadClass (n+1) s r k) + (ε : ℝ)) := by
  have h := dnfFullSerialTraining_probability_withConfidence n s r k hr hε hε' f 5
    (17/24) (by norm_num) logarithmicBoostConfidence_seventeen_twentyfourths
  dsimp only at h ⊢
  simp only [Nat.cast_one] at h
  exact (by norm_num : (2/3:ℝ) ≤ (17/24)*(1-(1/2:ℝ)^5)).trans h

end LeanPapers.LowRankCuts


