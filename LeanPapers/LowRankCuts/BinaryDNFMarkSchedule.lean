import LeanPapers.LowRankCuts.BinaryDNFDegreeSchedule
import LeanPapers.LowRankCuts.DNFGraphResource

/-! Binary calibration of the clipping threshold, graph degree cap and mark radius. -/

namespace LeanPapers.LowRankCuts

open BinaryScalarFormula

private def markNoiseFormula (d : ℕ) : BinaryScalarFormula :=
  .apply .sub (.constant 1) (.apply .div (.constant 1)
    (.apply .mul (.constant 8) (.constant (d+1))))

private def markDecayFormula (d : ℕ) : BinaryScalarFormula :=
  .apply .sub (.constant 1) (markNoiseFormula d)

private def markThresholdFormula {b : ℕ} (ε : BinaryFraction b) (C : BinaryScalarFormula)
    (r d : ℕ) : BinaryScalarFormula :=
  let γ : BinaryScalarFormula := .apply .div (.wire b ε) (.constant 8)
  let M : BinaryScalarFormula := .power (.apply .div (.constant 2) (.power γ 5)) (dnfGraphMomentExponent r)
  let A : BinaryScalarFormula := .power (.apply .div γ (.apply .mul (.constant 64) M)) 2
  let B : BinaryScalarFormula := .power (.power (markNoiseFormula d) 2) d
  let width : BinaryScalarFormula := .apply .mul (.constant r) (.apply .mul (.constant r) C)
  .apply .div (.apply .mul (.apply .mul A B) (markDecayFormula d))
    (.apply .mul (.constant 4) (.apply .add width (.constant 1)))

private def binarySelectFraction {w : ℕ} (z : Bool) (a b : BinaryFraction w) :
    BinaryWork (BinaryFraction w) :=
  let n := binaryMux z w a.numerator b.numerator
  let d := binaryMux z w a.denominator b.denominator
  ⟨⟨binaryMuxBit z a.negative b.negative,n.value,d.value⟩,n.gates+d.gates+4⟩

private theorem binarySelectFraction_spec {w : ℕ} (z : Bool) (a b : BinaryFraction w) :
    let out := binarySelectFraction z a b
    out.value = (if z then a else b) ∧ out.gates = 8*w+4 := by
  obtain ⟨hn,hng⟩ := binaryMux_spec z w a.numerator b.numerator
  obtain ⟨hd,hdg⟩ := binaryMux_spec z w a.denominator b.denominator
  constructor
  · change (⟨binaryMuxBit z a.negative b.negative,
      (binaryMux z w a.numerator b.numerator).value,
      (binaryMux z w a.denominator b.denominator).value⟩ : BinaryFraction w) = _
    rw [hn,hd,binaryMuxBit_eq]
    cases z <;> cases a <;> cases b <;> rfl
  · change (binaryMux z w a.numerator b.numerator).gates+(binaryMux z w a.denominator b.denominator).gates+4 = _
    rw [hng,hdg]
    omega

private def binaryClipOne {w : ℕ} (a : BinaryFraction w) : BinaryWork (BinaryFraction w) :=
  let one := binaryNaturalLiteral w 1
  let t := binaryFractionLt a one
  let m := binarySelectFraction t.value a one
  ⟨m.value,t.gates+m.gates⟩

private theorem binaryClipOne_spec {w : ℕ} (a : BinaryFraction w) (ha : a.Valid) :
    let out := binaryClipOne a
    out.value.interpret = min 1 a.interpret ∧ out.value.Valid ∧
      out.gates = binaryComparisonGateBound w+(8*w+4) := by
  have hw : 0 < w := by
    by_contra! h
    have hz : w = 0 := by omega
    subst w
    exact (Nat.not_lt_zero _) ha
  let one := binaryNaturalLiteral w 1
  obtain ⟨ho,hov⟩ := binaryNaturalLiteral_spec hw (one_lt_pow₀ (by decide) hw.ne')
  have hone : one.interpret = 1 := hov
  let t := binaryFractionLt a one
  obtain ⟨ht,htg⟩ := binaryFractionLt_spec a one ha ho
  obtain ⟨hm,hmg⟩ := binarySelectFraction_spec t.value a one
  have hT : t.value = true ↔ a.interpret < 1 := by rw [← hone]; exact ht
  constructor
  · change (binarySelectFraction t.value a one).value.interpret = _
    rw [hm]
    by_cases h : a.interpret < 1
    · simp [hT.mpr h,min_eq_right h.le]
    · have hf := Bool.eq_false_of_not_eq_true (fun hz => h (hT.mp hz))
      simp [hf,min_eq_left (le_of_not_gt h),hone]
  constructor
  · change (binarySelectFraction t.value a one).value.Valid
    rw [hm]
    split
    · exact ha
    · exact ho
  · change t.gates+(binarySelectFraction t.value a one).gates = _
    rw [htg,hmg,binaryComparisonGateBound]

private def markCeilingFormula {w : ℕ} (τ : BinaryFraction w) (d : ℕ) : BinaryScalarFormula :=
  .apply .div (.apply .div (.constant 1) (markDecayFormula d)) (.wire w τ)

private def markRadiusFormula {w : ℕ} (x : BinaryWord w) : BinaryScalarFormula :=
  let q := naturalWire w x
  .apply .mul (.constant 32) (.apply .add (.power (.apply .add q (.constant 1)) 2) (.constant 1))

private theorem markRadiusFormula_valid {w : ℕ} (x : BinaryWord w) : (markRadiusFormula x).Valid := by
  simp [markRadiusFormula,Valid]

private theorem markRadiusFormula_value {w : ℕ} (x : BinaryWord w) :
    (markRadiusFormula x).rationalValue = 32*(((binaryValue w x:ℚ)+1)^2+1) := by
  simp [markRadiusFormula,rationalValue,RationalOp.eval]

private theorem actualRadius_eq (s r k : ℕ) (γ : ℚ) :
    let Q := ⌈(1-rationalCommonDNFNoise s r k γ)⁻¹/rationalCommonDNFThreshold s r k γ⌉₊
    32*(((Q:ℚ)+1)^2+1) = rationalDNFMarkRadius s r k γ := by
  simp only [rationalDNFMarkRadius,rationalDNFCenterRate,rationalDNFBagDegree,div_div_eq_mul_div,
    div_one,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  ring

def binaryDNFMarkRadiusFromGraphDegree {b : ℕ} (ε : BinaryFraction b) (s r d : ℕ) :
    BinaryWork (Σ w, BinaryFraction w) :=
  let f := binaryDNFWidthCutoffFormula ε s
  let c := binaryFormulaLogCap f
  let raw := markThresholdFormula ε (naturalWire f.width c.value) r d
  let τ := raw.execute
  let clip := binaryClipOne τ.value
  let e := markCeilingFormula clip.value d
  let q := binaryFormulaCeil e
  let radius := (markRadiusFormula q.value).execute
  ⟨⟨_,radius.value⟩,c.gates+τ.gates+clip.gates+q.gates+radius.gates⟩

def binaryDNFMarkRadiusGateBound {b : ℕ} (ε : BinaryFraction b) (s r d : ℕ) : ℕ :=
  let f := binaryDNFWidthCutoffFormula ε s
  let c := binaryFormulaLogCap f
  let raw := markThresholdFormula ε (naturalWire f.width c.value) r d
  let clip := binaryClipOne raw.execute.value
  let e := markCeilingFormula clip.value d
  let radius := markRadiusFormula (binaryFormulaCeil e).value
  binaryFormulaLogGateBound f+raw.gateBound+(binaryComparisonGateBound raw.width+(8*raw.width+4))+
    (e.gateBound+binaryCeilDivGateCount e.width)+radius.gateBound

attribute [local irreducible] BinaryScalarFormula.execute binaryFormulaLogCap binaryFormulaCeil binaryClipOne

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
theorem binaryDNFMarkRadiusFromGraphDegree_spec {b : ℕ} (ε : BinaryFraction b) (s r k d : ℕ)
    (hd : ε.Valid) (hp : 0 < ε.interpret) (hD : d = rationalDNFDegree s r k (ε.interpret/8)) :
    let out := binaryDNFMarkRadiusFromGraphDegree ε s r d
    out.value.2.interpret = rationalDNFMarkRadius s r k (ε.interpret/8) ∧ out.value.2.Valid ∧
      out.gates ≤ binaryDNFMarkRadiusGateBound ε s r d := by
  let γ := ε.interpret/8
  let f := binaryDNFWidthCutoffFormula ε s
  let c := binaryFormulaLogCap f
  let C := naturalWire f.width c.value
  let raw := markThresholdFormula ε C r d
  let τ := raw.execute
  let clip := binaryClipOne τ.value
  let e := markCeilingFormula clip.value d
  let q := binaryFormulaCeil e
  let F := markRadiusFormula q.value
  obtain ⟨hc,hcg⟩ := binaryDNFWidthCutoffFormula_spec ε s hd hp
  have hC : C.rationalValue = (rationalDNFWidthCutoff s γ : ℚ) :=
    (naturalWire_value _ _).trans (congrArg (Nat.cast : ℕ → ℚ) hc)
  have hRaw : raw.Valid := by
    simp [raw,markThresholdFormula,markDecayFormula,markNoiseFormula,Valid,hd,C]
  obtain ⟨hτ,hτd,hτg⟩ := raw.execute_spec hRaw
  obtain ⟨hclip,hclipd,hclipg⟩ := binaryClipOne_spec τ.value hτd
  have hClip : clip.value.interpret = rationalCommonDNFThreshold s r k γ := by
    rw [hclip,hτ]
    simp [raw,markThresholdFormula,markDecayFormula,markNoiseFormula,rationalValue,RationalOp.eval,
      rationalCommonDNFThreshold,rationalDNFGraphThreshold,rationalDNFGraphTarget,rationalCommonDNFNoise,
      rationalDNFGraphNoise,rationalDNFGraphMomentBound,rationalDNFWidth,hC,hD,γ]
  have hEValid : e.Valid := by
    simpa [e,markCeilingFormula,markDecayFormula,markNoiseFormula,Valid] using hclipd
  have hv : e.rationalValue = (1-rationalCommonDNFNoise s r k γ)⁻¹/rationalCommonDNFThreshold s r k γ := by
    simp [e,markCeilingFormula,markDecayFormula,markNoiseFormula,rationalValue,RationalOp.eval,hClip,
      rationalCommonDNFNoise,rationalDNFGraphNoise,hD,one_div,γ]
  have hγ : 0 < γ := div_pos hp (by norm_num)
  have hM : 0 < rationalDNFGraphMomentBound r γ :=
    pow_pos (div_pos (by norm_num : (0:ℚ) < 2) (pow_pos hγ 5)) _
  have hTarget : 0 < rationalCommonDNFThreshold s r k γ :=
    (rationalDNFGraphThreshold_inv_le hγ hM (rationalDNFDegree s r k γ) (r*rationalDNFWidth s r γ)).1
  have hInverse : 0 ≤ (1-rationalCommonDNFNoise s r k γ)⁻¹ := by
    rw [rationalCommonDNFNoise,rationalDNFGraphNoise_inv_sub,← hD]
    exact mul_nonneg (by norm_num : (0:ℚ) ≤ 8) (add_nonneg (Nat.cast_nonneg d) zero_le_one)
  have hEv : 0 ≤ e.rationalValue := by
    rw [hv]
    exact div_nonneg hInverse hTarget.le
  obtain ⟨hq,hqg⟩ := binaryFormulaCeil_spec e hEValid hEv
  have hF : F.Valid := markRadiusFormula_valid q.value
  obtain ⟨hO,hOd,hOg⟩ := F.execute_spec hF
  refine ⟨hO.trans ?_,hOd,Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hcg hτg) hclipg.le) hqg) hOg⟩
  have hQ : binaryValue e.width q.value =
      ⌈(1-rationalCommonDNFNoise s r k γ)⁻¹/rationalCommonDNFThreshold s r k γ⌉₊ := by
    exact hq.trans (congrArg (fun y : ℚ => ⌈y⌉₊) hv)
  have hFv : F.rationalValue = 32*(((binaryValue e.width q.value:ℚ)+1)^2+1) :=
    markRadiusFormula_value q.value
  rw [hFv,hQ]
  exact actualRadius_eq s r k γ

/-- Actual binary calibration from dimension and accuracy, using the declared term,
read and head bounds to select the schedule. -/
def binaryDNFCalibratedScalarInputs {b : ℕ} (dimension : BinaryWord b) (ε : BinaryFraction b)
    (s r k : ℕ) : BinaryWork (Σ w, BinaryDNFScalarInputs w) :=
  let deg := binaryDNFDegreeSchedule ε s r k
  let d := binaryValue deg.value.1.1 deg.value.1.2
  let l := binaryValue deg.value.2.1 deg.value.2.2
  let R := binaryDNFMarkRadiusFromGraphDegree ε s r d
  let z : BinaryDNFScalarInputs (b+R.value.1) :=
    ⟨binaryWiden b dimension R.value.1,binaryPadFraction (Nat.le_add_right _ _) ε,
      binaryPadFraction (Nat.le_add_left _ _) R.value.2,d,l⟩
  ⟨⟨_,z⟩,deg.gates+R.gates⟩

attribute [local irreducible] binaryDNFDegreeSchedule binaryDNFMarkRadiusFromGraphDegree

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem binaryDNFCalibratedScalarInputs_spec {b n : ℕ} (dimension : BinaryWord b) (ε : BinaryFraction b)
    (s r k : ℕ) (hN : binaryValue b dimension = n+1) (hε : ε.Valid) (hp : 0 < ε.interpret) :
    let out := binaryDNFCalibratedScalarInputs dimension ε s r k
    out.value.2.Represents n s r k ε.interpret ∧
      out.gates ≤ binaryDNFDegreeScheduleGateBound ε s r k+
        binaryDNFMarkRadiusGateBound ε s r (rationalDNFDegree s r k (ε.interpret/8)) := by
  let deg := binaryDNFDegreeSchedule ε s r k
  let d := binaryValue deg.value.1.1 deg.value.1.2
  let R := binaryDNFMarkRadiusFromGraphDegree ε s r d
  obtain ⟨hD,hL,hG⟩ := binaryDNFDegreeSchedule_spec ε s r k hε hp
  obtain ⟨hR,hRV,hRG⟩ := binaryDNFMarkRadiusFromGraphDegree_spec ε s r k d hε hp hD
  obtain ⟨hA,hAV⟩ := binaryPadFraction_spec (Nat.le_add_right b R.value.1) ε
  obtain ⟨hB,hBV⟩ := binaryPadFraction_spec (Nat.le_add_left R.value.1 b) R.value.2
  have hDR : d = rationalDNFDegree s r k (ε.interpret/8) := hD
  have hBound : R.gates ≤ binaryDNFMarkRadiusGateBound ε s r (rationalDNFDegree s r k (ε.interpret/8)) :=
    hRG.trans (le_of_eq (congrArg (binaryDNFMarkRadiusGateBound ε s r) hDR))
  exact ⟨⟨(binaryWiden_value b dimension R.value.1).trans hN,hA,hAV.mpr hε,hB.trans hR,hBV.mpr hRV,hD,hL⟩,
    Nat.add_le_add hG hBound⟩

end LeanPapers.LowRankCuts
