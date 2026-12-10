import LeanPapers.LowRankCuts.BinaryRegisters

/-! Fixed-width scalar instructions and their exact rational semantics. -/

namespace LeanPapers.LowRankCuts

inductive RationalOp where
  | add
  | sub
  | mul
  | div

def RationalOp.eval : RationalOp → ℚ → ℚ → ℚ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b

def binaryFractionZero (n : ℕ) : BinaryFraction n :=
  ⟨false, binaryZero n, binaryEncode n 1⟩

theorem binaryFractionZero_spec {n : ℕ} (hn : 0 < n) :
    (binaryFractionZero n).interpret = 0 ∧ (binaryFractionZero n).Valid := by
  have hp : 1 < (2 : ℕ) ^ n := (one_lt_pow₀ (by decide) hn.ne')
  unfold binaryFractionZero BinaryFraction.interpret BinaryFraction.Valid
  rw [binaryEncode_value n 1 hp, binaryValue_zero]
  norm_num

def RationalOp.executeWide {n : ℕ} (op : RationalOp) (a b : BinaryFraction n) :
    BinaryWork (BinaryFraction (fractionWidth n)) :=
  match op with
  | .add => binaryFractionAdd a b
  | .sub =>
    let s := binaryFractionAdd a b.negate
    ⟨s.value, s.gates + 1⟩
  | .mul => binaryFractionMul a b
  | .div =>
    let z := binaryZeroTest n b.numerator
    if z.value then ⟨binaryFractionZero (fractionWidth n), z.gates⟩
    else
      let q := binaryFractionDiv a b
      ⟨q.value, z.gates + q.gates⟩

def wideOperationGateBound (n : ℕ) : ℕ :=
  18 * fractionWidth n * n + 27 * fractionWidth n + 7 + 2 * n

theorem RationalOp.executeWide_spec {n : ℕ} (op : RationalOp) (a b : BinaryFraction n)
    (ha : a.Valid) (hb : b.Valid) :
    let r := op.executeWide a b
    r.value.interpret = op.eval a.interpret b.interpret ∧ r.value.Valid ∧
      r.gates ≤ wideOperationGateBound n := by
  cases op with
  | add =>
    obtain ⟨hv, hpos, hg⟩ := binaryFractionAdd_spec a b ha hb
    refine ⟨hv, hpos, ?_⟩
    change (binaryFractionAdd a b).gates ≤ _
    rw [hg, wideOperationGateBound]
    omega
  | sub =>
    obtain ⟨hv, hpos, hg⟩ := binaryFractionAdd_spec a b.negate ha hb
    refine ⟨hv.trans ?_, hpos, ?_⟩
    · change a.interpret + b.negate.interpret = a.interpret - b.interpret
      rw [b.negate_value, sub_eq_add_neg]
    change (binaryFractionAdd a b.negate).gates + 1 ≤ _
    rw [hg, wideOperationGateBound]
    omega
  | mul =>
    obtain ⟨hv, hpos, hg⟩ := binaryFractionMul_spec a b ha hb
    refine ⟨hv, hpos, ?_⟩
    change (binaryFractionMul a b).gates ≤ _
    rw [hg, wideOperationGateBound]
    nlinarith
  | div =>
    let z := binaryZeroTest n b.numerator
    obtain ⟨hz, hzg⟩ := binaryZeroTest_spec n b.numerator
    dsimp only [RationalOp.executeWide, RationalOp.eval]
    split
    · rename_i he
      have hzero := hz.mp he
      have hbzero : b.interpret = 0 := by simp [BinaryFraction.interpret, hzero]
      obtain ⟨hv, hc⟩ := binaryFractionZero_spec
        (n := fractionWidth n) (by unfold fractionWidth; omega)
      refine ⟨hv.trans (by rw [hbzero, div_zero]), hc, ?_⟩
      change (binaryZeroTest n b.numerator).gates ≤ _
      rw [hzg, wideOperationGateBound]
      omega
    · rename_i he
      have hbn : 0 < binaryValue n b.numerator := Nat.pos_of_ne_zero (fun h => he (hz.mpr h))
      obtain ⟨hv, hc, hg⟩ := binaryFractionDiv_spec a b ha hbn
      refine ⟨hv, hc, ?_⟩
      change (binaryZeroTest n b.numerator).gates + (binaryFractionDiv a b).gates ≤ _
      rw [hzg, hg, wideOperationGateBound]
      nlinarith

def RationalOp.execute {n : ℕ} (op : RationalOp) (a b : BinaryFraction n) :
    BinaryWork (Option (BinaryFraction n)) := binaryStore n (op.executeWide a b)

def registerOperationGateBound (n : ℕ) : ℕ := wideOperationGateBound n + binaryStoreOverhead n

theorem RationalOp.execute_spec {n : ℕ} (op : RationalOp) (a b : BinaryFraction n)
    (ha : a.Valid) (hb : b.Valid) (hfit : RationalWordFits n (op.eval a.interpret b.interpret)) :
    ∃ c, (op.execute a b).value = some c ∧ c.Valid ∧
      c.interpret = op.eval a.interpret b.interpret ∧ (op.execute a b).gates ≤ registerOperationGateBound n := by
  obtain ⟨hv, hvalid, hcost⟩ := op.executeWide_spec a b ha hb
  have hh : RationalWordFits n (op.executeWide a b).value.interpret := hv.symm ▸ hfit
  obtain ⟨c, hsome, hc, he, hg⟩ := binaryStore_spec n _ hvalid hh
  exact ⟨c, hsome, hc, he.trans hv, hg.trans_le (Nat.add_le_add_right hcost _)⟩

end LeanPapers.LowRankCuts
