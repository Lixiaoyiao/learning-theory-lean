import LeanPapers.LowRankCuts.BinaryDNFScalarSchedule

/-! Binary calibration of the logarithmic truncation and graph degrees. -/

namespace LeanPapers.LowRankCuts

private theorem fraction_magnitude_of_nonneg {b : ℕ} (a : BinaryFraction b)
    (h : 0 ≤ a.interpret) :
    (binaryValue b a.numerator : ℚ)/(binaryValue b a.denominator : ℚ) = a.interpret := by
  cases hs : a.negative
  · simp [BinaryFraction.interpret,hs]
  · have hn : (0:ℚ) ≤ (binaryValue b a.numerator : ℚ)/(binaryValue b a.denominator : ℚ) := by positivity
    simp [BinaryFraction.interpret,hs,neg_div] at h ⊢
    linarith

def binaryFormulaCeil (f : BinaryScalarFormula) : BinaryWork (BinaryWord f.width) :=
  let a := f.execute
  let out := binaryCeilDiv f.width a.value.numerator a.value.denominator
  ⟨out.value,a.gates+out.gates⟩

attribute [local irreducible] BinaryScalarFormula.execute binaryCeilDiv binaryWordBitLength

theorem binaryFormulaCeil_spec (f : BinaryScalarFormula) (h : f.Valid)
    (hn : 0 ≤ f.rationalValue) :
    let out := binaryFormulaCeil f
    binaryValue f.width out.value = ⌈f.rationalValue⌉₊ ∧
      out.gates ≤ f.gateBound+binaryCeilDivGateCount f.width := by
  obtain ⟨hv,hd,hg⟩ := f.execute_spec h
  have hm := fraction_magnitude_of_nonneg f.execute.value (hv ▸ hn)
  obtain ⟨hc,hgc⟩ := binaryCeilDiv_spec f.width f.execute.value.numerator f.execute.value.denominator hd
  rw [hm,hv] at hc
  exact ⟨hc,Nat.add_le_add hg hgc.le⟩

def binaryFormulaLogCap (f : BinaryScalarFormula) : BinaryWork (BinaryWord f.width) :=
  let a := binaryFormulaCeil f
  let q := binaryWordBitLength f.width f.width a.value
  ⟨q.value.1,a.gates+q.gates⟩

def binaryFormulaLogGateBound (f : BinaryScalarFormula) : ℕ :=
  f.gateBound+binaryCeilDivGateCount f.width+f.width*(5*f.width+1)

theorem binaryFormulaLogCap_spec (f : BinaryScalarFormula) (h : f.Valid)
    (hp : 0 < f.rationalValue) :
    let out := binaryFormulaLogCap f
    binaryValue f.width out.value = rationalDyadicLogCap f.rationalValue ∧
      out.gates ≤ binaryFormulaLogGateBound f := by
  obtain ⟨hc,hcg⟩ := binaryFormulaCeil_spec f h hp.le
  obtain ⟨hv,_,hg⟩ := binaryWordBitLength_spec f.width f.width (binaryFormulaCeil f).value Nat.lt_two_pow_self
  rw [hc,if_neg (Nat.ceil_pos.mpr hp).ne'] at hv
  exact ⟨hv,Nat.add_le_add hcg hg.le⟩

namespace BinaryScalarFormula

private def sum (a b : BinaryScalarFormula) := BinaryScalarFormula.apply .add a b
private def product (a b : BinaryScalarFormula) := BinaryScalarFormula.apply .mul a b
private def quotient (a b : BinaryScalarFormula) := BinaryScalarFormula.apply .div a b

end BinaryScalarFormula

open BinaryScalarFormula

private def accuracyScaleFormula {b : ℕ} (ε : BinaryFraction b) : BinaryScalarFormula :=
  (wire b ε).quotient (.constant 8)

def binaryDNFLogPrecisionFormula {b : ℕ} (ε : BinaryFraction b) : BinaryScalarFormula :=
  (constant 1).quotient (accuracyScaleFormula ε)

def binaryDNFWidthCutoffFormula {b : ℕ} (ε : BinaryFraction b) (s : ℕ) : BinaryScalarFormula :=
  (constant (s+1)).quotient (.power (accuracyScaleFormula ε) 12)

private theorem binaryDNFLogPrecisionFormula_spec {b : ℕ} (ε : BinaryFraction b)
    (hd : ε.Valid) (hp : 0 < ε.interpret) :
    let e := binaryDNFLogPrecisionFormula ε
    binaryValue e.width (binaryFormulaLogCap e).value = rationalDNFLogPrecision (ε.interpret/8) ∧
      (binaryFormulaLogCap e).gates ≤ binaryFormulaLogGateBound e := by
  let e := binaryDNFLogPrecisionFormula ε
  have hvalid : e.Valid := by simp [e,binaryDNFLogPrecisionFormula,accuracyScaleFormula,quotient,Valid,hd]
  have hv : e.rationalValue = 1/(ε.interpret/8) := rfl
  obtain ⟨hb,hg⟩ := binaryFormulaLogCap_spec e hvalid (hv ▸ by positivity)
  exact ⟨hb.trans (congrArg rationalDyadicLogCap hv),hg⟩

theorem binaryDNFWidthCutoffFormula_spec {b : ℕ} (ε : BinaryFraction b) (s : ℕ)
    (hd : ε.Valid) (hp : 0 < ε.interpret) :
    let e := binaryDNFWidthCutoffFormula ε s
    binaryValue e.width (binaryFormulaLogCap e).value = rationalDNFWidthCutoff s (ε.interpret/8) ∧
      (binaryFormulaLogCap e).gates ≤ binaryFormulaLogGateBound e := by
  let e := binaryDNFWidthCutoffFormula ε s
  have hvalid : e.Valid := by simp [e,binaryDNFWidthCutoffFormula,accuracyScaleFormula,quotient,Valid,hd]
  have hv : e.rationalValue = ((s:ℚ)+1)/(ε.interpret/8)^12 := by
    simp [e,binaryDNFWidthCutoffFormula,accuracyScaleFormula,quotient,rationalValue,RationalOp.eval]
  obtain ⟨hb,hg⟩ := binaryFormulaLogCap_spec e hvalid (hv ▸ by positivity)
  exact ⟨hb.trans (congrArg rationalDyadicLogCap hv),hg⟩

private def commonLogFormula (L : BinaryScalarFormula) := (constant 1).sum ((constant 5).product L)

private def massFormula (L : BinaryScalarFormula) (r : ℕ) :=
  (constant (2*r)).product (commonLogFormula L)

private def logTailFormula (L : BinaryScalarFormula) := (constant 20).product L

private def shortWidthFormula (L : BinaryScalarFormula) (r : ℕ) :=
  (constant (r+1)).sum ((constant (4*dnfGraphConjugate r)).product
    (((constant (dnfGraphDependentCoefficient r+1)).sum
      ((constant (dnfGraphDependentExponent r+1)).product (commonLogFormula L))).sum (logTailFormula L)))

private def shortDegreeFormula (L : BinaryScalarFormula) (r : ℕ) :=
  ((massFormula L r).product (.constant (3^(r*12)))).sum (logTailFormula L)

def binaryDNFLongDegreeFormula (L : BinaryScalarFormula) (r : ℕ) : BinaryScalarFormula :=
  ((massFormula L r).product (.constant (24+3^(r*12)))).sum (logTailFormula L)

def binaryDNFGraphDegreeFormula (L C : BinaryScalarFormula) (r k : ℕ) : BinaryScalarFormula :=
  (((shortDegreeFormula L r).product (shortWidthFormula L r)).sum
    ((binaryDNFLongDegreeFormula L r).product ((constant r).product C))).sum (.constant k)

private theorem binaryDNFLongDegreeFormula_spec (L : BinaryScalarFormula) (r : ℕ) (γ : ℚ)
    (hd : L.Valid) (hv : L.rationalValue = (rationalDNFLogPrecision γ : ℚ)) :
    let e := binaryDNFLongDegreeFormula L r
    binaryValue e.width (binaryFormulaCeil e).value = rationalDNFLongDegree r γ ∧
      (binaryFormulaCeil e).gates ≤ e.gateBound+binaryCeilDivGateCount e.width := by
  let e := binaryDNFLongDegreeFormula L r
  have hvalid : e.Valid := by simp [e,binaryDNFLongDegreeFormula,massFormula,commonLogFormula,
    logTailFormula,sum,product,Valid,hd]
  have he : e.rationalValue = (rationalDNFLongDegree r γ : ℚ) := by
    simp [e,binaryDNFLongDegreeFormula,massFormula,commonLogFormula,logTailFormula,sum,product,
      rationalValue,RationalOp.eval,hv,rationalDNFLongDegree,rationalDNFDenseMass]
  obtain ⟨hb,hg⟩ := binaryFormulaCeil_spec e hvalid (he ▸ by positivity)
  exact ⟨hb.trans (by rw [he,Nat.ceil_natCast]),hg⟩

private theorem binaryDNFGraphDegreeFormula_spec (L C : BinaryScalarFormula) (s r k : ℕ) (γ : ℚ)
    (hL : L.Valid) (hC : C.Valid) (hLv : L.rationalValue = (rationalDNFLogPrecision γ : ℚ))
    (hCv : C.rationalValue = (rationalDNFWidthCutoff s γ : ℚ)) :
    let e := binaryDNFGraphDegreeFormula L C r k
    binaryValue e.width (binaryFormulaCeil e).value = rationalDNFDegree s r k γ ∧
      (binaryFormulaCeil e).gates ≤ e.gateBound+binaryCeilDivGateCount e.width := by
  let e := binaryDNFGraphDegreeFormula L C r k
  have hvalid : e.Valid := by simp [e,binaryDNFGraphDegreeFormula,binaryDNFLongDegreeFormula,
    shortDegreeFormula,shortWidthFormula,massFormula,commonLogFormula,logTailFormula,sum,product,Valid,hL,hC]
  have hv : e.rationalValue = (rationalDNFDegree s r k γ : ℚ) := by
    simp [e,binaryDNFGraphDegreeFormula,binaryDNFLongDegreeFormula,shortDegreeFormula,shortWidthFormula,
      massFormula,commonLogFormula,logTailFormula,sum,product,rationalValue,RationalOp.eval,hLv,hCv,
      rationalDNFDegree,rationalDNFShortDegree,rationalDNFLongDegree,rationalDNFShortWidth,
      rationalDNFDenseMass,rationalDNFWidth]
  obtain ⟨hb,hg⟩ := binaryFormulaCeil_spec e hvalid (hv ▸ by positivity)
  exact ⟨hb.trans (by rw [hv,Nat.ceil_natCast]),hg⟩

private def logRegister (e : BinaryScalarFormula) : BinaryScalarFormula :=
  naturalWire e.width (binaryFormulaLogCap e).value

/-- Graph and long-term degrees from the original accuracy and declared term, read and head bounds. -/
def binaryDNFDegreeSchedule {b : ℕ} (ε : BinaryFraction b) (s r k : ℕ) :
    BinaryWork ((Σ w, BinaryWord w) × (Σ w, BinaryWord w)) :=
  let e := binaryDNFLogPrecisionFormula ε
  let f := binaryDNFWidthCutoffFormula ε s
  let l := binaryDNFLongDegreeFormula (logRegister e) r
  let g := binaryDNFGraphDegreeFormula (logRegister e) (logRegister f) r k
  let p := binaryFormulaCeil g
  let q := binaryFormulaCeil l
  ⟨(⟨g.width,p.value⟩,⟨l.width,q.value⟩),
    (binaryFormulaLogCap e).gates+(binaryFormulaLogCap f).gates+p.gates+q.gates⟩

def binaryDNFDegreeScheduleGateBound {b : ℕ} (ε : BinaryFraction b) (s r k : ℕ) : ℕ :=
  let e := binaryDNFLogPrecisionFormula ε
  let f := binaryDNFWidthCutoffFormula ε s
  let l := binaryDNFLongDegreeFormula (logRegister e) r
  let g := binaryDNFGraphDegreeFormula (logRegister e) (logRegister f) r k
  binaryFormulaLogGateBound e+binaryFormulaLogGateBound f+
    (g.gateBound+binaryCeilDivGateCount g.width)+(l.gateBound+binaryCeilDivGateCount l.width)

attribute [local irreducible] binaryFormulaCeil binaryFormulaLogCap

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem binaryDNFDegreeSchedule_spec {b : ℕ} (ε : BinaryFraction b) (s r k : ℕ)
    (hd : ε.Valid) (hp : 0 < ε.interpret) :
    let out := binaryDNFDegreeSchedule ε s r k
    binaryValue out.value.1.1 out.value.1.2 = rationalDNFDegree s r k (ε.interpret/8) ∧
      binaryValue out.value.2.1 out.value.2.2 = rationalDNFLongDegree r (ε.interpret/8) ∧
      out.gates ≤ binaryDNFDegreeScheduleGateBound ε s r k := by
  let e := binaryDNFLogPrecisionFormula ε
  let f := binaryDNFWidthCutoffFormula ε s
  let L := logRegister e
  let C := logRegister f
  obtain ⟨he,heg⟩ := binaryDNFLogPrecisionFormula_spec ε hd hp
  obtain ⟨hf,hfg⟩ := binaryDNFWidthCutoffFormula_spec ε s hd hp
  have hL : L.Valid := naturalWire_valid _ _
  have hC : C.Valid := naturalWire_valid _ _
  have hLv : L.rationalValue = (rationalDNFLogPrecision (ε.interpret/8) : ℚ) :=
    (naturalWire_value _ _).trans (congrArg (Nat.cast : ℕ → ℚ) he)
  have hCv : C.rationalValue = (rationalDNFWidthCutoff s (ε.interpret/8) : ℚ) :=
    (naturalWire_value _ _).trans (congrArg (Nat.cast : ℕ → ℚ) hf)
  obtain ⟨hl,hlg⟩ := binaryDNFLongDegreeFormula_spec L r (ε.interpret/8) hL hLv
  obtain ⟨hg,hgg⟩ := binaryDNFGraphDegreeFormula_spec L C s r k (ε.interpret/8) hL hC hLv hCv
  exact ⟨hg,hl,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add heg hfg) hgg) hlg⟩

end LeanPapers.LowRankCuts
