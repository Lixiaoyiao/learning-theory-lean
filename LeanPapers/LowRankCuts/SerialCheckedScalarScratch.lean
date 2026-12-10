import LeanPapers.LowRankCuts.SerialBinaryReductionScratch

/-! The serial arithmetic, normalization, and checked store of a scalar register. -/

namespace LeanPapers.LowRankCuts

private def serialFractionPair (n : ℕ) (negative : Bool) (a b c d : BinaryWord n) :
    SerialArithmeticWork (BinaryFraction (fractionWidth n)) :=
  let x := serialWideProduct n a b
  let y := serialWideProduct n c d
  ⟨⟨⟨negative,x.arithmetic.value,y.arithmetic.value⟩,x.arithmetic.gates+y.arithmetic.gates+1⟩,
    4*n+2*fractionWidth n+4+max x.peakBits y.peakBits⟩

private theorem serialFractionPair_peak (n : ℕ) (sign : Bool) (a b c d : BinaryWord n) :
    (serialFractionPair n sign a b c d).peakBits ≤ 5*n+10*fractionWidth n+22 := by
  have hp := max_le (serialWideProduct_spec n a b).2 (serialWideProduct_spec n c d).2
  exact (Nat.add_le_add_left hp _).trans_eq (by unfold serialWideProductPeakBits; ring)

private def serialRationalWide {n : ℕ} (op : RationalOp) (a b : BinaryFraction n) :
    SerialArithmeticWork (BinaryFraction (fractionWidth n)) :=
  match op with
  | .add => serialFractionAdd a b
  | .sub =>
    let r := serialFractionAdd a b.negate
    ⟨⟨r.arithmetic.value,r.arithmetic.gates+1⟩,r.peakBits+1⟩
  | .mul => serialFractionPair n (Bool.xor a.negative b.negative) a.numerator b.numerator a.denominator b.denominator
  | .div =>
    let zero := serialWordZeroTest n b.numerator
    if zero.arithmetic.value then
      ⟨⟨binaryFractionZero (fractionWidth n),zero.arithmetic.gates⟩,
        max (2*fractionWidth n+1) (4*n+2+zero.peakBits)⟩
    else
      let p := serialFractionPair n (Bool.xor a.negative b.negative) a.numerator b.denominator a.denominator b.numerator
      ⟨⟨p.arithmetic.value,zero.arithmetic.gates+p.arithmetic.gates⟩,max (4*n+2+zero.peakBits) p.peakBits⟩

def serialRationalWidePeakBits (n : ℕ) : ℕ := 9*n+18*fractionWidth n+44

private theorem serialRationalWide_spec {n : ℕ} (op : RationalOp) (a b : BinaryFraction n) :
    (serialRationalWide op a b).arithmetic = op.executeWide a b ∧
      (serialRationalWide op a b).peakBits ≤ serialRationalWidePeakBits n := by
  have hw (x y : BinaryWord n) := (serialWideProduct_spec n x y).1
  cases op with
  | add =>
    obtain ⟨he,hp⟩ := serialFractionAdd_spec a b
    exact ⟨he,hp.trans (by unfold serialFractionAddPeakBits serialRationalWidePeakBits; omega)⟩
  | sub =>
    obtain ⟨he,hp⟩ := serialFractionAdd_spec a b.negate
    constructor
    · simp only [serialRationalWide,RationalOp.executeWide,he]
    · change (serialFractionAdd a b.negate).peakBits+1 ≤ _
      unfold serialFractionAddPeakBits at hp
      unfold serialRationalWidePeakBits
      omega
  | mul =>
    refine ⟨?_,(serialFractionPair_peak _ _ _ _ _ _).trans (by unfold serialRationalWidePeakBits; omega)⟩
    simp only [serialRationalWide,RationalOp.executeWide,serialFractionPair,binaryFractionMul,hw]
  | div =>
    let z := serialWordZeroTest n b.numerator
    obtain ⟨hz,hzp⟩ := serialWordZeroTest_spec n b.numerator
    change z.arithmetic = _ at hz
    change z.peakBits ≤ _ at hzp
    cases h : z.arithmetic.value with
    | false =>
      have h' : (binaryZeroTest n b.numerator).value = false := hz ▸ h
      have hp := serialFractionPair_peak n (Bool.xor a.negative b.negative)
        a.numerator b.denominator a.denominator b.numerator
      simp only [serialRationalWide,RationalOp.executeWide,show serialWordZeroTest n b.numerator = z from rfl,
        h,h',Bool.false_eq_true,if_false]
      refine ⟨?_,max_le ?_ (hp.trans (by unfold serialRationalWidePeakBits; omega))⟩
      · simp only [serialFractionPair,binaryFractionDiv,hw,hz]
      · unfold serialRationalWidePeakBits
        omega
    | true =>
      have h' : (binaryZeroTest n b.numerator).value = true := hz ▸ h
      simp only [serialRationalWide,RationalOp.executeWide,show serialWordZeroTest n b.numerator = z from rfl,
        h',if_true,hz]
      exact ⟨trivial,max_le (by unfold serialRationalWidePeakBits; omega)
        (by unfold serialRationalWidePeakBits; omega)⟩

/-- Inspect each removed high bit and form the checked low word. The fixed
scan checks all high positions, including after a failed fit. -/
private def serialNarrow (n : ℕ) : (k : ℕ) → BinaryWord (n+k) → SerialArithmeticWork (Option (BinaryWord n))
  | 0,x => ⟨⟨some x,0⟩,n⟩
  | k+1,x =>
    let hi := binaryPopHigh (n+k) x
    let rest := serialNarrow n k hi.1
    ⟨⟨if hi.2 then none else rest.arithmetic.value,rest.arithmetic.gates+1⟩,
      max (3*(n+k+1)+2) (1+rest.peakBits)⟩

private theorem serialNarrow_spec (n k : ℕ) (x : BinaryWord (n+k)) :
    (serialNarrow n k x).arithmetic = ⟨binaryNarrow n k x,k⟩ ∧
      (serialNarrow n k x).peakBits ≤ 4*(n+k)+3 := by
  induction k with
  | zero => exact ⟨rfl,by change n ≤ 4*(n+0)+3; omega⟩
  | succ k ih =>
    let hi := binaryPopHigh (n+k) x
    let rest := serialNarrow n k hi.1
    obtain ⟨hr,hp⟩ := ih hi.1
    change rest.arithmetic = _ at hr
    change rest.peakBits ≤ _ at hp
    refine ⟨?_,?_⟩
    · change BinaryWork.mk (if hi.2 then none else rest.arithmetic.value) (rest.arithmetic.gates+1) = _
      rw [hr,binaryNarrow]
    · change max (3*(n+k+1)+2) (1+rest.peakBits) ≤ _
      exact max_le (by omega) (by omega)

private def serialFractionNarrow (n k : ℕ) (x : BinaryFraction (n+k)) :
    SerialArithmeticWork (Option (BinaryFraction n)) :=
  let a := serialNarrow n k x.numerator
  let b := serialNarrow n k x.denominator
  let v := do
    let num ← a.arithmetic.value
    let den ← b.arithmetic.value
    pure ⟨x.negative,num,den⟩
  ⟨⟨v,a.arithmetic.gates+b.arithmetic.gates⟩,4*(n+k)+4+max a.peakBits b.peakBits⟩

private theorem serialFractionNarrow_spec (n k : ℕ) (x : BinaryFraction (n+k)) :
    (serialFractionNarrow n k x).arithmetic = ⟨x.narrow n k,2*k⟩ ∧
      (serialFractionNarrow n k x).peakBits ≤ 8*(n+k)+7 := by
  obtain ⟨ha,hap⟩ := serialNarrow_spec n k x.numerator
  obtain ⟨hb,hbp⟩ := serialNarrow_spec n k x.denominator
  refine ⟨?_,?_⟩
  · simp only [serialFractionNarrow,BinaryFraction.narrow,ha,hb,two_mul]
  · exact (Nat.add_le_add_left (max_le hap hbp) _).trans_eq (by ring)

def serialFractionStore (n : ℕ) (r : BinaryWork (BinaryFraction (fractionWidth n))) :
    SerialArithmeticWork (Option (BinaryFraction n)) :=
  let red := serialFractionReduce r.value
  let narrow := serialFractionNarrow n (n+1) red.arithmetic.value
  ⟨⟨narrow.arithmetic.value,r.gates+red.arithmetic.gates+narrow.arithmetic.gates⟩,
    4*fractionWidth n+6+max red.peakBits narrow.peakBits⟩

def serialFractionStorePeakBits (n : ℕ) : ℕ := 33*fractionWidth n+61

theorem serialFractionStore_spec (n : ℕ) (r : BinaryWork (BinaryFraction (fractionWidth n))) :
    (serialFractionStore n r).arithmetic = binaryStore n r ∧
      (serialFractionStore n r).peakBits ≤ serialFractionStorePeakBits n := by
  let red := serialFractionReduce r.value
  let nar := serialFractionNarrow n (n+1) red.arithmetic.value
  obtain ⟨hr,hrp⟩ := serialFractionReduce_spec r.value
  obtain ⟨hn,hnp⟩ := serialFractionNarrow_spec n (n+1) red.arithmetic.value
  change red.arithmetic = _ at hr
  change nar.arithmetic = _ at hn
  refine ⟨?_,?_⟩
  · change BinaryWork.mk nar.arithmetic.value (r.gates+red.arithmetic.gates+nar.arithmetic.gates) = _
    rw [hn,hr,binaryStore,binaryReduceAfter]
  · change 4*fractionWidth n+6+max red.peakBits nar.peakBits ≤ _
    change red.peakBits ≤ 29*fractionWidth n+55 at hrp
    change nar.peakBits ≤ 8*fractionWidth n+7 at hnp
    have hmax := max_le hrp (hnp.trans (by omega : 8*fractionWidth n+7 ≤ 29*fractionWidth n+55))
    exact (Nat.add_le_add_left hmax _).trans_eq (by unfold serialFractionStorePeakBits; ring)

/-- Run a checked scalar operation with an explicit scratch bound for both
its wide operation and its Euclidean normalization. -/
def serialRationalExecute {n : ℕ} (op : RationalOp) (a b : BinaryFraction n) :
    SerialArithmeticWork (Option (BinaryFraction n)) :=
  let wide := serialRationalWide op a b
  let store := serialFractionStore n wide.arithmetic
  ⟨store.arithmetic,max wide.peakBits store.peakBits⟩

def serialRegisterInstructionScratchBits (n : ℕ) : ℕ :=
  max (serialRationalWidePeakBits n) (serialFractionStorePeakBits n)

theorem serialRationalExecute_spec {n : ℕ} (op : RationalOp) (a b : BinaryFraction n) :
    (serialRationalExecute op a b).arithmetic = op.execute a b ∧
      (serialRationalExecute op a b).peakBits ≤ serialRegisterInstructionScratchBits n := by
  obtain ⟨hw,hwp⟩ := serialRationalWide_spec op a b
  obtain ⟨hs,hsp⟩ := serialFractionStore_spec n (serialRationalWide op a b).arithmetic
  refine ⟨?_,max_le_max hwp hsp⟩
  change (serialFractionStore n (serialRationalWide op a b).arithmetic).arithmetic = _
  rw [hs,hw,RationalOp.execute]

end LeanPapers.LowRankCuts
