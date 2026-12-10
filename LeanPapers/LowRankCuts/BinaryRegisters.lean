import LeanPapers.LowRankCuts.BinaryFractionKernel
import LeanPapers.LowRankCuts.RationalTemporaryBounds

/-! Checked, fixed-width registers containing normalized signed fractions. -/

namespace LeanPapers.LowRankCuts

def binaryNarrow (n : ℕ) : (k : ℕ) → BinaryWord (n + k) → Option (BinaryWord n)
  | 0, x => some x
  | k + 1, x =>
    let hi := binaryPopHigh (n + k) x
    if hi.2 then none else binaryNarrow n k hi.1

theorem binaryNarrow_sound (n k : ℕ) (x : BinaryWord (n + k)) (y : BinaryWord n)
    (h : binaryNarrow n k x = some y) : binaryValue n y = binaryValue (n + k) x := by
  induction k with
  | zero =>
    have he : x = y := Option.some.inj h
    rw [he]
    rfl
  | succ k ih =>
    let hi := binaryPopHigh (n + k) x
    have hv := binaryPopHigh_value (n + k) x
    change (if hi.2 then none else binaryNarrow n k hi.1) = some y at h
    cases hc : hi.2
    · have he : binaryNarrow n k hi.1 = some y := by simpa only [hc, Bool.false_eq_true, if_false] using h
      have hval : binaryValue (n + k + 1) x = binaryValue (n + k) hi.1 + 2 ^ (n + k) * binaryBit hi.2 := hv
      change binaryValue n y = binaryValue (n + k + 1) x
      rw [ih hi.1 he, hval, hc, binaryBit, mul_zero, add_zero]
    · simp [hc] at h

theorem binaryNarrow_complete (n k : ℕ) (x : BinaryWord (n + k))
    (h : binaryValue (n + k) x < 2 ^ n) : ∃ y, binaryNarrow n k x = some y := by
  induction k with
  | zero => exact ⟨x, rfl⟩
  | succ k ih =>
    let hi := binaryPopHigh (n + k) x
    change binaryValue (n + k + 1) x < 2 ^ n at h
    have hv : binaryValue (n + k + 1) x = binaryValue (n + k) hi.1 + 2 ^ (n + k) * binaryBit hi.2 :=
      binaryPopHigh_value (n + k) x
    have hp : 2 ^ n ≤ (2 : ℕ) ^ (n + k) := pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _)
    have hc : hi.2 = false := by
      apply Bool.eq_false_of_not_eq_true
      intro ht
      rw [ht, binaryBit, mul_one] at hv
      omega
    have hh : binaryValue (n + k) hi.1 < 2 ^ n := by
      rw [hc, binaryBit, mul_zero, add_zero] at hv
      exact hv ▸ h
    obtain ⟨y, hy⟩ := ih hi.1 hh
    refine ⟨y, ?_⟩
    change (if hi.2 then none else binaryNarrow n k hi.1) = _
    simp only [hc, Bool.false_eq_true, if_false, hy]

def BinaryFraction.narrow (n k : ℕ) (x : BinaryFraction (n + k)) : Option (BinaryFraction n) := do
  let num ← binaryNarrow n k x.numerator
  let den ← binaryNarrow n k x.denominator
  pure ⟨x.negative, num, den⟩

theorem BinaryFraction.narrow_spec (n k : ℕ) (x : BinaryFraction (n + k))
    (hn : binaryValue (n + k) x.numerator < 2 ^ n)
    (hd : binaryValue (n + k) x.denominator < 2 ^ n) :
    ∃ y, x.narrow n k = some y ∧ y.interpret = x.interpret ∧ (x.Valid → y.Valid) := by
  obtain ⟨a, ha⟩ := binaryNarrow_complete n k x.numerator hn
  obtain ⟨b, hb⟩ := binaryNarrow_complete n k x.denominator hd
  have hv := binaryNarrow_sound n k x.numerator a ha
  have hw := binaryNarrow_sound n k x.denominator b hb
  refine ⟨⟨x.negative, a, b⟩, ?_, ?_, ?_⟩
  · simp [BinaryFraction.narrow, ha, hb]
  · simp only [BinaryFraction.interpret, hv, hw]
  · intro h
    change 0 < binaryValue n b
    rw [hw]
    exact h

def RationalWordFits (n : ℕ) (x : ℚ) : Prop := x.num.natAbs < 2 ^ n ∧ x.den < 2 ^ n

theorem RationalEncodingBound.wordFits {n : ℕ} {x : ℚ} (h : RationalEncodingBound n n x) :
    RationalWordFits (n + 1) x := by
  have hpow : (2 : ℕ) ^ n < 2 ^ (n + 1) := by
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    omega
  exact ⟨h.2.trans_lt hpow, h.1.trans_lt hpow⟩

theorem BinaryFraction.reduced_components {n : ℕ} (x : BinaryFraction n) (hx : x.Valid)
    (hc : Nat.Coprime (binaryValue n x.numerator) (binaryValue n x.denominator)) :
    x.interpret.num.natAbs = binaryValue n x.numerator ∧
      x.interpret.den = binaryValue n x.denominator := by
  let a := binaryValue n x.numerator
  let b := binaryValue n x.denominator
  let v : ℤ := if x.negative then -(a : ℤ) else a
  have hv : v.natAbs = a := by cases h : x.negative <;> simp [v, h]
  let q : ℚ := Rat.mk' v b (Nat.ne_of_gt hx) (by rw [hv]; exact hc)
  have hq : q = x.interpret := by
    rw [← Rat.num_div_den q]
    change (v : ℚ) / (b : ℚ) =
      (if x.negative then -1 else 1) * (a : ℚ) / (b : ℚ)
    cases h : x.negative <;> simp [v, h]
  rw [← hq]
  exact ⟨hv, rfl⟩

def binaryStore (n : ℕ) (r : BinaryWork (BinaryFraction (fractionWidth n))) :
    BinaryWork (Option (BinaryFraction n)) :=
  let z := binaryReduceAfter r
  ⟨z.value.narrow n (n + 1), z.gates + 2 * (n + 1)⟩

def binaryStoreOverhead (n : ℕ) : ℕ :=
  let w := fractionWidth n
  2 * w * binaryEuclidStepGates w + 2 * (w * (11 * (w + 1) + 1)) + 2 * (n + 1)

theorem binaryStore_spec (n : ℕ) (r : BinaryWork (BinaryFraction (fractionWidth n)))
    (hr : r.value.Valid) (hfit : RationalWordFits n r.value.interpret) :
    ∃ y, (binaryStore n r).value = some y ∧ y.Valid ∧
      y.interpret = r.value.interpret ∧ (binaryStore n r).gates = r.gates + binaryStoreOverhead n := by
  let z := binaryReduceAfter r
  obtain ⟨hv, hvalid, hc, hg⟩ := binaryReduceAfter_spec r hr
  have hred := z.value.reduced_components hvalid hc
  have hf : RationalWordFits n z.value.interpret := hv.symm ▸ hfit
  rw [RationalWordFits, hred.1, hred.2] at hf
  obtain ⟨y, hy, hyval, hyvalid⟩ := BinaryFraction.narrow_spec n (n + 1) z.value hf.1 hf.2
  refine ⟨y, hy, hyvalid hvalid, hyval.trans hv, ?_⟩
  unfold binaryStore binaryStoreOverhead
  dsimp only
  rw [hg]
  omega

end LeanPapers.LowRankCuts
