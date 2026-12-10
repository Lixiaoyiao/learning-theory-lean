import LeanPapers.LowRankCuts.SerialCheckedScalarScratch
import LeanPapers.LowRankCuts.BinaryBoostValidation

/-! The scalar operations used by one boosting score and residual. -/

namespace LeanPapers.LowRankCuts

def scratchCheckedOperation {w : ℕ} (op : RationalOp) (a b : BinaryFraction w) :
    SerialArithmeticWork (BinaryFraction w) :=
  let r := serialRationalExecute op a b
  ⟨⟨r.arithmetic.value.getD (binaryFractionZero w),r.arithmetic.gates⟩,r.peakBits+registerCellWidth w⟩

def scratchCheckedOperationPeak (w : ℕ) : ℕ := serialRegisterInstructionScratchBits w+registerCellWidth w

theorem scratchCheckedOperation_spec {w : ℕ} (op : RationalOp) (a b : BinaryFraction w) :
    (scratchCheckedOperation op a b).arithmetic = binaryCheckedOperation op a b ∧
      (scratchCheckedOperation op a b).peakBits ≤ scratchCheckedOperationPeak w := by
  obtain ⟨he,hp⟩ := serialRationalExecute_spec op a b
  exact ⟨by simp only [scratchCheckedOperation,binaryCheckedOperation,he],Nat.add_le_add_right hp _⟩

def scratchClip {w : ℕ} (a : BinaryFraction w) : SerialArithmeticWork (BinaryFraction w) :=
  let pos := BinaryFraction.encodeRat w 1
  let neg := pos.negate
  let lo := serialFractionLt a neg
  let hi := serialFractionLt pos a
  ⟨⟨if lo.arithmetic.value then neg else if hi.arithmetic.value then pos else a,
      lo.arithmetic.gates+hi.arithmetic.gates+1⟩,
    3*registerCellWidth w+1+max lo.peakBits hi.peakBits⟩

def scratchClipPeak (w : ℕ) : ℕ := 3*registerCellWidth w+1+serialFractionComparisonPeakBits w

theorem scratchClip_spec {w : ℕ} (a : BinaryFraction w) :
    (scratchClip a).arithmetic = binaryClip a ∧ (scratchClip a).peakBits ≤ scratchClipPeak w := by
  obtain ⟨hl,hlp⟩ := serialFractionLt_spec a (BinaryFraction.encodeRat w 1).negate
  obtain ⟨hh,hhp⟩ := serialFractionLt_spec (BinaryFraction.encodeRat w 1) a
  exact ⟨by simp only [scratchClip,binaryClip,hl,hh],Nat.add_le_add_left (max_le hlp hhp) _⟩

def scratchSigned {w : ℕ} (a : BinaryFraction w) : SerialArithmeticWork (BinaryFraction w) :=
  let cmp := serialFractionLt a (binaryFractionZero w)
  let pos := BinaryFraction.encodeRat w 1
  ⟨⟨if cmp.arithmetic.value then pos.negate else pos,cmp.arithmetic.gates+1⟩,
    3*registerCellWidth w+1+cmp.peakBits⟩

theorem scratchSigned_spec {w : ℕ} (a : BinaryFraction w) :
    (scratchSigned a).arithmetic = binarySigned a ∧ (scratchSigned a).peakBits ≤ scratchClipPeak w := by
  obtain ⟨he,hp⟩ := serialFractionLt_spec a (binaryFractionZero w)
  exact ⟨by simp only [scratchSigned,binarySigned,he],Nat.add_le_add_left hp _⟩

def scratchBoostUpdate {w : ℕ} (η a h : BinaryFraction w) : SerialArithmeticWork (BinaryFraction w) :=
  let product := scratchCheckedOperation .mul η h
  let next := scratchCheckedOperation .add a product.arithmetic.value
  let out := scratchClip next.arithmetic.value
  ⟨⟨out.arithmetic.value,product.arithmetic.gates+next.arithmetic.gates+out.arithmetic.gates⟩,
    6*registerCellWidth w+max product.peakBits (max next.peakBits out.peakBits)⟩

def scratchBoostUpdatePeak (w : ℕ) : ℕ :=
  6*registerCellWidth w+max (scratchCheckedOperationPeak w) (scratchClipPeak w)

theorem scratchBoostUpdate_spec {w : ℕ} (η a h : BinaryFraction w) :
    (scratchBoostUpdate η a h).arithmetic = binaryBoostUpdate η a h ∧
      (scratchBoostUpdate η a h).peakBits ≤ scratchBoostUpdatePeak w := by
  let p := scratchCheckedOperation .mul η h
  let q := scratchCheckedOperation .add a p.arithmetic.value
  let c := scratchClip q.arithmetic.value
  obtain ⟨hp,hpp⟩ := scratchCheckedOperation_spec .mul η h
  obtain ⟨hq,hqp⟩ := scratchCheckedOperation_spec .add a p.arithmetic.value
  obtain ⟨hc,hcp⟩ := scratchClip_spec q.arithmetic.value
  change p.arithmetic = _ at hp
  change q.arithmetic = _ at hq
  change c.arithmetic = _ at hc
  refine ⟨?_,Nat.add_le_add_left (max_le (hpp.trans (le_max_left _ _)) (max_le
    (hqp.trans (le_max_left _ _)) (hcp.trans (le_max_right _ _)))) _⟩
  change BinaryWork.mk c.arithmetic.value (p.arithmetic.gates+q.arithmetic.gates+c.arithmetic.gates) = _
  rw [hc,hq,hp,binaryBoostUpdate]

def scratchResidualAt {w : ℕ} (label score : BinaryFraction w) : SerialArithmeticWork (BinaryFraction w) :=
  let sub := scratchCheckedOperation .sub label score
  let half := scratchCheckedOperation .div sub.arithmetic.value (BinaryFraction.encodeRat w 2)
  ⟨⟨half.arithmetic.value,sub.arithmetic.gates+half.arithmetic.gates⟩,
    4*registerCellWidth w+max sub.peakBits half.peakBits⟩

def scratchResidualAtPeak (w : ℕ) : ℕ := 4*registerCellWidth w+scratchCheckedOperationPeak w

theorem scratchResidualAt_spec {w : ℕ} (label score : BinaryFraction w) :
    (scratchResidualAt label score).arithmetic = binaryResidualAt label score ∧
      (scratchResidualAt label score).peakBits ≤ scratchResidualAtPeak w := by
  let s := scratchCheckedOperation .sub label score
  let h := scratchCheckedOperation .div s.arithmetic.value (BinaryFraction.encodeRat w 2)
  obtain ⟨hs,hsp⟩ := scratchCheckedOperation_spec .sub label score
  obtain ⟨hh,hhp⟩ := scratchCheckedOperation_spec .div s.arithmetic.value (BinaryFraction.encodeRat w 2)
  change s.arithmetic = _ at hs
  change h.arithmetic = _ at hh
  refine ⟨?_,Nat.add_le_add_left (max_le hsp hhp) _⟩
  change BinaryWork.mk h.arithmetic.value (s.arithmetic.gates+h.arithmetic.gates) = _
  rw [hh,hs,binaryResidualAt]

/-- Retain the left sample value while evaluating the right sample and
account for their checked product. -/
def scratchProductWork {w : ℕ} (a b : SerialArithmeticWork (BinaryFraction w)) :
    SerialArithmeticWork (BinaryFraction w) :=
  let product := scratchCheckedOperation .mul a.arithmetic.value b.arithmetic.value
  ⟨⟨product.arithmetic.value,a.arithmetic.gates+b.arithmetic.gates+product.arithmetic.gates⟩,
    max (max a.peakBits (registerCellWidth w+b.peakBits))
      (2*registerCellWidth w+product.peakBits)⟩

def scratchProductArena (w : ℕ) : ℕ := 2*registerCellWidth w+scratchCheckedOperationPeak w

theorem scratchProductWork_spec {w : ℕ} (a b : SerialArithmeticWork (BinaryFraction w)) :
    (scratchProductWork a b).arithmetic = binaryProductWork a.arithmetic b.arithmetic ∧
      (scratchProductWork a b).peakBits ≤ max a.peakBits b.peakBits+scratchProductArena w := by
  obtain ⟨hv,hp⟩ := scratchCheckedOperation_spec .mul a.arithmetic.value b.arithmetic.value
  constructor
  · simp only [scratchProductWork,binaryProductWork,hv]
  · change max (max a.peakBits (registerCellWidth w+b.peakBits))
      (2*registerCellWidth w+(scratchCheckedOperation .mul a.arithmetic.value b.arithmetic.value).peakBits) ≤ _
    have ha : a.peakBits ≤ max a.peakBits b.peakBits := le_max_left _ _
    have hb : b.peakBits ≤ max a.peakBits b.peakBits := le_max_right _ _
    unfold scratchProductArena
    exact max_le (max_le (by omega) (by omega)) (by omega)

end LeanPapers.LowRankCuts
