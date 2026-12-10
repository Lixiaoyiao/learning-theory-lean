import LeanPapers.LowRankCuts.BinaryDNFDrawSchedule

/-! The binary DNF schedule and capped fair sampler use one common set of registers. -/

namespace LeanPapers.LowRankCuts

/-- The scalar inputs on which the binary integer schedule depends. -/
structure BinaryDNFDrawRatios.Represents {b : ℕ} (p : BinaryDNFDrawRatios b)
    (n s r k : ℕ) (ε : ℚ) : Prop where
  dimension : binaryValue b p.dimension = n+1
  precision : (binaryValue b p.precisionNumerator : ℚ)/(binaryValue b p.precisionDenominator : ℚ) =
    rationalCommonDNFPrecision (n+1) s r k (ε/8)
  hitRatio : (binaryValue b p.hitNumerator : ℚ)/(binaryValue b p.hitDenominator : ℚ) =
    commonDNFHit k (ε/8)/rationalCommonDNFNorm s r k (ε/8)
  precisionNumerator_pos : 0 < binaryValue b p.precisionNumerator
  precisionDenominator_pos : 0 < binaryValue b p.precisionDenominator
  hitNumerator_pos : 0 < binaryValue b p.hitNumerator
  hitDenominator_pos : 0 < binaryValue b p.hitDenominator

private theorem graphSamples_of_ratio {D n s r k P Q : ℕ} {γ : ℚ}
    (hD : D = n+1) (hP : 0 < P) (hQ : 0 < Q)
    (hEq : (P : ℚ)/(Q : ℚ) = rationalCommonDNFPrecision (n+1) s r k γ) :
    rationalCommonDNFGraphSamples (n+1) s r k γ =
      ⌈((D*(D+1)*Q^2*4:ℕ):ℚ)/((P^2:ℕ):ℚ)⌉₊+1 := by
  unfold rationalCommonDNFGraphSamples
  rw [← hEq,← hD]
  congr 2
  have hp : (P:ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  have hq : (Q:ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  push_cast
  field_simp [hp,hq]
  ring

private theorem trialCount_of_ratio {s r k A B : ℕ} {γ : ℚ} (hA : 0 < A) (hB : 0 < B)
    (hEq : (A:ℚ)/(B:ℚ) = commonDNFHit k γ/rationalCommonDNFNorm s r k γ) :
    rationalDNFTrialCount s r k γ = ⌈((B*56:ℕ):ℚ)/((A*15:ℕ):ℚ)⌉₊+1 := by
  unfold rationalDNFTrialCount
  have hRewrite : 15*commonDNFHit k γ/(8*rationalCommonDNFNorm s r k γ) =
      15*(commonDNFHit k γ/rationalCommonDNFNorm s r k γ)/8 := by
    rw [mul_comm (8:ℚ),div_mul_eq_div_div,mul_div_assoc]
  rw [hRewrite,← hEq]
  congr 2
  have ha : (A:ℚ) ≠ 0 := by exact_mod_cast hA.ne'
  have hb : (B:ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  push_cast
  field_simp [ha,hb]
  norm_num

private theorem boostCount_of_ratio {s r k A B : ℕ} {ε : ℚ} (hA : 0 < A) (hB : 0 < B)
    (hEq : (A:ℚ)/(B:ℚ) = commonDNFHit k (ε/8)/rationalCommonDNFNorm s r k (ε/8)) :
    rationalBoostCap (rationalDNFAgnosticStep s r k ε) =
      ⌈((B^4*2^20:ℕ):ℚ)/((A^4:ℕ):ℚ)⌉₊+1 := by
  unfold rationalBoostCap rationalDNFAgnosticStep rationalCommonDNFTrialScore
  rw [← hEq]
  congr 2
  have ha : (A:ℚ) ≠ 0 := by exact_mod_cast hA.ne'
  have hb : (B:ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  push_cast
  field_simp [ha,hb]
  ring

/-- The integer schedule computed from the two supplied scalar ratios is
the actual rational DNF training schedule. -/
theorem binaryDNFDrawSchedule_realizes {b n s r k : ℕ} {ε : ℚ} (p : BinaryDNFDrawRatios b)
    (h : p.Represents n s r k ε) : (binaryDNFDrawSchedule p).value.Represents n s r k ε := by
  obtain ⟨hd,hg,ht,hc,hr,_⟩ := binaryDNFDrawSchedule_spec p h.precisionNumerator_pos h.hitNumerator_pos
  have hGraph := graphSamples_of_ratio h.dimension h.precisionNumerator_pos h.precisionDenominator_pos h.precision
  have hTrials := trialCount_of_ratio h.hitNumerator_pos h.hitDenominator_pos h.hitRatio
  have hRounds := boostCount_of_ratio h.hitNumerator_pos h.hitDenominator_pos h.hitRatio
  refine ⟨hd.trans h.dimension,hg.trans hGraph.symm,ht.trans hTrials.symm,?_,hr.trans hRounds.symm⟩
  exact hc.trans (congrArg (fun M => Nat.log 2 (6*M)+1) hRounds.symm)

structure BinaryPreparedDNFFairDraws (b : ℕ) where
  schedule : BinaryDNFDrawParameters (binaryDNFDrawScheduleWidth b)
  draws : BinaryWord (binaryDNFDrawWidth (binaryDNFDrawScheduleWidth b))
  cap : BinaryWord (binaryDNFDrawWidth (binaryDNFDrawScheduleWidth b)+1)

/-- The scalar ratios and slack produce the schedule, the number of
biased draws, and the rejection cap in one binary computation. -/
def binaryPrepareDNFFairDraws {b : ℕ} (p : BinaryDNFDrawRatios b) (slack : BinaryWord b) :
    BinaryWork (BinaryPreparedDNFFairDraws b) :=
  let schedule := binaryDNFDrawSchedule p
  let out := binaryDNFDrawCountAndCap schedule.value (binaryWiden b slack (3*b+24))
  ⟨⟨schedule.value,out.value.1,out.value.2⟩,schedule.gates+out.gates⟩

attribute [local irreducible] binaryDNFDrawSchedule binaryDNFDrawCountAndCap

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
/-- Exact binary preparation through the fair-training cap. Only the
dimension and two upstream positive rational quantities are inputs. -/
theorem binaryPrepareDNFFairDraws_spec {b n s r k : ℕ} {ε : ℚ} (p : BinaryDNFDrawRatios b)
    (h : p.Represents n s r k ε) (slack : BinaryWord b) :
    let W := binaryDNFDrawScheduleWidth b
    let V := binaryDNFDrawWidth W
    let out := binaryPrepareDNFFairDraws p slack
    out.value.schedule.Represents n s r k ε ∧
      binaryValue V out.value.draws = dnfFairTrainingBiasedDraws n s r k ε ∧
      binaryValue (V+1) out.value.cap = dnfFairTrainingCap n s r k ε (binaryValue b slack) ∧
      out.gates = binaryDNFDrawScheduleGateCount W+V*(10+18*W)+(V+1)*(5*(V+1)+1) ∧
      (dnfFairTrainingBiasedDraws n s r k ε : ℝ)*(1/2:ℝ)^(binaryValue (V+1) out.value.cap) ≤
        (1/2:ℝ)^(binaryValue b slack) := by
  let W := binaryDNFDrawScheduleWidth b
  let schedule := binaryDNFDrawSchedule p
  let S := binaryWiden b slack (3*b+24)
  have hS : binaryValue W S = binaryValue b slack := binaryWiden_value _ _ _
  have hSchedule : schedule.value.Represents n s r k ε :=
    binaryDNFDrawSchedule_realizes (n := n) (s := s) (r := r) (k := k) (ε := ε) p h
  obtain ⟨hd,hc,hg,hr⟩ := binaryDNFDrawCountAndCap_spec (b := W) (n := n) (s := s)
    (r := r) (k := k) (ε := ε) schedule.value hSchedule S
  rw [hS] at hc hr
  have hsg : schedule.gates = binaryDNFDrawScheduleGateCount W :=
    (binaryDNFDrawSchedule_spec p h.precisionNumerator_pos h.hitNumerator_pos).2.2.2.2.2
  refine ⟨hSchedule,hd,hc,?_,hr⟩
  change schedule.gates+(binaryDNFDrawCountAndCap schedule.value S).gates = _
  rw [hsg,hg,add_assoc]

end LeanPapers.LowRankCuts
