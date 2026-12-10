import LeanPapers.LowRankCuts.BinaryGCD
import Mathlib.Data.Rat.Lemmas

/-! A wide signed-fraction kernel with verified binary products and reduction. -/

namespace LeanPapers.LowRankCuts

def binaryWiden (n : ℕ) (x : BinaryWord n) : (k : ℕ) → BinaryWord (n + k)
  | 0 => x
  | k + 1 => binaryZeroExtend (n + k) (binaryWiden n x k)

@[simp] theorem binaryWiden_value (n : ℕ) (x : BinaryWord n) (k : ℕ) :
    binaryValue (n + k) (binaryWiden n x k) = binaryValue n x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change binaryValue ((n + k) + 1) (binaryZeroExtend (n + k) (binaryWiden n x k)) = _
    rw [binaryZeroExtend_value, ih]

def fractionWidth (n : ℕ) : ℕ := n + (n + 1)

def binaryWideProduct (n : ℕ) (a b : BinaryWord n) : BinaryWork (BinaryWord (fractionWidth n)) :=
  binaryMul (fractionWidth n) (binaryWiden n b (n + 1)) n a

theorem binaryWideProduct_spec (n : ℕ) (a b : BinaryWord n) :
    binaryValue (fractionWidth n) (binaryWideProduct n a b).value = binaryValue n a * binaryValue n b ∧
      (binaryWideProduct n a b).gates = 6 * fractionWidth n * n := by
  obtain ⟨hv, hg⟩ := binaryMul_spec (fractionWidth n) (binaryWiden n b (n + 1)) n a
  have h : binaryValue n a * binaryValue n b < (2 : ℕ) ^ fractionWidth n := by
    unfold fractionWidth
    rw [pow_add, pow_succ]
    have ha := binaryValue_lt n a
    have hb := binaryValue_lt n b
    have hh := Nat.mul_le_mul ha.le hb.le
    have hc : 0 < (2 : ℕ) ^ n * (2 : ℕ) ^ n := by positivity
    nlinarith
  refine ⟨?_, hg⟩
  have hw : binaryValue (fractionWidth n) (binaryWiden n b (n + 1)) = binaryValue n b :=
    binaryWiden_value n b (n + 1)
  rw [binaryWideProduct, hv, hw, Nat.mod_eq_of_lt h]

structure BinaryFraction (n : ℕ) where
  negative : Bool
  numerator : BinaryWord n
  denominator : BinaryWord n

def BinaryFraction.interpret {n : ℕ} (f : BinaryFraction n) : ℚ :=
  (if f.negative then -1 else 1) * (binaryValue n f.numerator : ℚ) /
    (binaryValue n f.denominator : ℚ)

def BinaryFraction.Valid {n : ℕ} (f : BinaryFraction n) : Prop :=
  0 < binaryValue n f.denominator

def binaryFractionMul {n : ℕ} (a b : BinaryFraction n) : BinaryWork (BinaryFraction (fractionWidth n)) :=
  let num := binaryWideProduct n a.numerator b.numerator
  let den := binaryWideProduct n a.denominator b.denominator
  ⟨⟨Bool.xor a.negative b.negative, num.value, den.value⟩, num.gates + den.gates + 1⟩

theorem binaryFractionMul_spec {n : ℕ} (a b : BinaryFraction n)
    (ha : a.Valid) (hb : b.Valid) :
    let w := binaryFractionMul a b
    w.value.interpret = a.interpret * b.interpret ∧ w.value.Valid ∧
      w.gates = 12 * fractionWidth n * n + 1 := by
  let num := binaryWideProduct n a.numerator b.numerator
  let den := binaryWideProduct n a.denominator b.denominator
  obtain ⟨hn, hng⟩ := binaryWideProduct_spec n a.numerator b.numerator
  obtain ⟨hd, hdg⟩ := binaryWideProduct_spec n a.denominator b.denominator
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [binaryFractionMul, BinaryFraction.interpret]
    rw [hn, hd]
    simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
    cases a.negative <;> cases b.negative <;> simp <;> ring
  · change 0 < binaryValue (fractionWidth n) den.value
    rw [hd]
    exact Nat.mul_pos ha hb
  · change num.gates + den.gates + 1 = _
    rw [hng, hdg]
    ring

def binaryFractionDiv {n : ℕ} (a b : BinaryFraction n) : BinaryWork (BinaryFraction (fractionWidth n)) :=
  let num := binaryWideProduct n a.numerator b.denominator
  let den := binaryWideProduct n a.denominator b.numerator
  ⟨⟨Bool.xor a.negative b.negative, num.value, den.value⟩, num.gates + den.gates + 1⟩

theorem binaryFractionDiv_spec {n : ℕ} (a b : BinaryFraction n) (ha : a.Valid)
    (hb : 0 < binaryValue n b.numerator) :
    let w := binaryFractionDiv a b
    w.value.interpret = a.interpret / b.interpret ∧ w.value.Valid ∧
      w.gates = 12 * fractionWidth n * n + 1 := by
  let num := binaryWideProduct n a.numerator b.denominator
  let den := binaryWideProduct n a.denominator b.numerator
  obtain ⟨hn, hng⟩ := binaryWideProduct_spec n a.numerator b.denominator
  obtain ⟨hd, hdg⟩ := binaryWideProduct_spec n a.denominator b.numerator
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [binaryFractionDiv, BinaryFraction.interpret]
    rw [hn, hd]
    simp only [Nat.cast_mul, div_div_eq_mul_div]
    cases a.negative <;> cases b.negative <;> simp <;> ring
  · change 0 < binaryValue (fractionWidth n) den.value
    rw [hd]
    exact Nat.mul_pos ha hb
  · change num.gates + den.gates + 1 = _
    rw [hng, hdg]
    ring

def binaryFractionReduce {n : ℕ} (a : BinaryFraction n) : BinaryWork (BinaryFraction n) :=
  let work := binaryReduce n a.numerator a.denominator
  ⟨⟨a.negative, work.value.1, work.value.2⟩, work.gates⟩

theorem binaryFractionReduce_spec {n : ℕ} (a : BinaryFraction n) (ha : a.Valid) :
    let w := binaryFractionReduce a
    w.value.interpret = a.interpret ∧ w.value.Valid ∧
      Nat.Coprime (binaryValue n w.value.numerator) (binaryValue n w.value.denominator) ∧
      w.gates = 2 * n * binaryEuclidStepGates n + 2 * (n * (11 * (n + 1) + 1)) := by
  let num := binaryValue n a.numerator
  let den := binaryValue n a.denominator
  let g := Nat.gcd num den
  obtain ⟨hn, hd, hg⟩ := binaryReduce_spec n a.numerator a.denominator ha
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right _ ha
  have hden : 0 < den / g := Nat.div_gcd_pos_of_pos_right _ ha
  have hqn : (num / g) * g = num := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hqd : (den / g) * g = den := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  refine ⟨?_, ?_, ?_, hg⟩
  · dsimp only [binaryFractionReduce, BinaryFraction.interpret]
    rw [hn, hd]
    change _ * ((num / g : ℕ) : ℚ) / ((den / g : ℕ) : ℚ) = _ * (num : ℚ) / (den : ℚ)
    have ha' : (den : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : ((den / g : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
    have hx : ((num / g : ℕ) : ℚ) * (g : ℚ) = (num : ℚ) := by exact_mod_cast hqn
    have hy : ((den / g : ℕ) : ℚ) * (g : ℚ) = (den : ℚ) := by exact_mod_cast hqd
    field_simp [ha', hb']
    rw [← hx, ← hy]
    ring
  · change 0 < binaryValue n (binaryReduce n a.numerator a.denominator).value.2
    rw [hd]
    exact hden
  · change Nat.Coprime (binaryValue n (binaryReduce n a.numerator a.denominator).value.1)
      (binaryValue n (binaryReduce n a.numerator a.denominator).value.2)
    rw [hn, hd]
    exact Nat.coprime_div_gcd_div_gcd hpos

def binaryMuxBit (sel a b : Bool) : Bool := (sel && a) || (!sel && b)

theorem binaryMuxBit_eq (sel a b : Bool) : binaryMuxBit sel a b = if sel then a else b := by
  cases sel <;> simp [binaryMuxBit]

theorem binaryWideProduct_value_lt {n : ℕ} (a b : BinaryWord n) :
    binaryValue (fractionWidth n) (binaryWideProduct n a b).value < (2 : ℕ) ^ (n + n) := by
  rw [(binaryWideProduct_spec n a b).1, pow_add]
  have ha := binaryValue_lt n a
  have hb := binaryValue_lt n b
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact (Nat.mul_le_mul_right _ ha.le).trans_lt (Nat.mul_lt_mul_of_pos_left hb hp)

def binaryFractionAdd {n : ℕ} (a b : BinaryFraction n) : BinaryWork (BinaryFraction (fractionWidth n)) :=
  let w := fractionWidth n
  let x := binaryWideProduct n a.numerator b.denominator
  let y := binaryWideProduct n b.numerator a.denominator
  let den := binaryWideProduct n a.denominator b.denominator
  let sum := binaryAdd w x.value y.value false
  let xy := binarySub w x.value y.value false
  let yx := binarySub w y.value x.value false
  let lt := xy.value.2
  let diff := binaryMux lt w yx.value.1 xy.value.1
  let same := !(Bool.xor a.negative b.negative)
  let mag := binaryMux same w sum.value.1 diff.value
  ⟨⟨binaryMuxBit lt b.negative a.negative, mag.value, den.value⟩,
    x.gates + y.gates + den.gates + sum.gates + xy.gates + yx.gates + diff.gates + mag.gates + 6⟩

private theorem signedMagnitude_add (a b : ℕ) (α β : Bool) :
    (if (if (decide (a < b) : Bool) then β else α) then -1 else 1) *
      ((if !(Bool.xor α β) then a + b else if a < b then b - a else a - b : ℕ) : ℚ) =
      (if α then -1 else 1) * (a : ℚ) + (if β then -1 else 1) * (b : ℚ) := by
  by_cases h : a < b
  · have ht : a ≤ b := h.le
    cases α <;> cases β <;> simp [h, Nat.cast_sub ht] <;> ring
  · have ht : b ≤ a := le_of_not_gt h
    cases α <;> cases β <;> simp [h, Nat.cast_sub ht] <;> ring

theorem binaryFractionAdd_spec {n : ℕ} (a b : BinaryFraction n) (ha : a.Valid) (hb : b.Valid) :
    let out := binaryFractionAdd a b
    out.value.interpret = a.interpret + b.interpret ∧ out.value.Valid ∧
      out.gates = 18 * fractionWidth n * n + 27 * fractionWidth n + 6 := by
  let w := fractionWidth n
  let x := binaryWideProduct n a.numerator b.denominator
  let y := binaryWideProduct n b.numerator a.denominator
  let den := binaryWideProduct n a.denominator b.denominator
  let sum := binaryAdd w x.value y.value false
  let xy := binarySub w x.value y.value false
  let yx := binarySub w y.value x.value false
  let lt := xy.value.2
  let diff := binaryMux lt w yx.value.1 xy.value.1
  let same := !(Bool.xor a.negative b.negative)
  let mag := binaryMux same w sum.value.1 diff.value
  obtain ⟨hx, hxg⟩ := binaryWideProduct_spec n a.numerator b.denominator
  obtain ⟨hy, hyg⟩ := binaryWideProduct_spec n b.numerator a.denominator
  obtain ⟨hden, hdg⟩ := binaryWideProduct_spec n a.denominator b.denominator
  have hsum : binaryValue w sum.value.1 = binaryValue w x.value + binaryValue w y.value := by
    have hxlt := binaryWideProduct_value_lt a.numerator b.denominator
    have hylt := binaryWideProduct_value_lt b.numerator a.denominator
    have hlt : binaryValue w x.value + binaryValue w y.value < (2 : ℕ) ^ w := by
      have hW : (2 : ℕ) ^ w = 2 ^ (n + n) * 2 := by unfold w fractionWidth; rw [← Nat.add_assoc, pow_succ]
      rw [hW]
      change binaryValue w x.value < _ at hxlt
      change binaryValue w y.value < _ at hylt
      omega
    have hv := binaryAdd_mod w x.value y.value false
    rw [binaryBit, add_zero, Nat.mod_eq_of_lt hlt] at hv
    exact hv
  have hl : lt = decide (binaryValue w x.value < binaryValue w y.value) := by
    exact Bool.eq_iff_iff.mpr ((binarySub_borrow_iff w x.value y.value).trans decide_eq_true_iff.symm)
  have hdiff : binaryValue w diff.value =
      if binaryValue w x.value < binaryValue w y.value then
        binaryValue w y.value - binaryValue w x.value else binaryValue w x.value - binaryValue w y.value := by
    have hm : diff.value = (if lt then yx.value.1 else xy.value.1) := (binaryMux_spec _ _ _ _).1
    rw [hm, hl]
    simp only [decide_eq_true_iff]
    split
    · exact binarySub_value_of_le _ _ _ (Nat.le_of_lt ‹_›)
    · exact binarySub_value_of_le _ _ _ (le_of_not_gt ‹_›)
  have hmag : binaryValue w mag.value = if same then
      binaryValue w x.value + binaryValue w y.value else
      if binaryValue w x.value < binaryValue w y.value then
        binaryValue w y.value - binaryValue w x.value else binaryValue w x.value - binaryValue w y.value := by
    have hm : mag.value = (if same then sum.value.1 else diff.value) := (binaryMux_spec _ _ _ _).1
    rw [hm]
    split
    · exact hsum
    · exact hdiff
  have hsign : (if binaryMuxBit lt b.negative a.negative then -1 else (1 : ℚ)) *
      (binaryValue w mag.value : ℚ) =
      (if a.negative then -1 else 1) * (binaryValue w x.value : ℚ) +
        (if b.negative then -1 else 1) * (binaryValue w y.value : ℚ) := by
    rw [binaryMuxBit_eq, hl, hmag]
    exact signedMagnitude_add _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · change (if binaryMuxBit lt b.negative a.negative then -1 else (1 : ℚ)) *
      (binaryValue w mag.value : ℚ) / (binaryValue w den.value : ℚ) = _
    rw [hsign]
    change binaryValue w x.value = _ at hx
    change binaryValue w y.value = _ at hy
    change binaryValue w den.value = _ at hden
    rw [hx, hy, hden]
    unfold BinaryFraction.interpret
    push_cast
    have ha' : (binaryValue n a.denominator : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (binaryValue n b.denominator : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp [ha', hb']
  · change 0 < binaryValue w den.value
    rw [hden]
    exact Nat.mul_pos ha hb
  · change x.gates + y.gates + den.gates + sum.gates + xy.gates + yx.gates + diff.gates + mag.gates + 6 = _
    change x.gates = _ at hxg
    change y.gates = _ at hyg
    change den.gates = _ at hdg
    unfold sum xy yx diff mag
    rw [hxg, hyg, hdg, (binaryAdd_spec _ _ _ _).2, (binarySub_spec _ _ _ _).2,
      (binarySub_spec _ _ _ _).2, (binaryMux_spec _ _ _ _).2, (binaryMux_spec _ _ _ _).2]
    ring

def BinaryFraction.negate {n : ℕ} (a : BinaryFraction n) : BinaryFraction n :=
  { a with negative := !a.negative }

theorem BinaryFraction.negate_value {n : ℕ} (a : BinaryFraction n) :
    a.negate.interpret = -a.interpret := by
  cases h : a.negative <;> simp [BinaryFraction.negate, BinaryFraction.interpret, h, neg_div]

theorem BinaryFraction.neg_iff {n : ℕ} (a : BinaryFraction n) (ha : a.Valid) :
    a.interpret < 0 ↔ a.negative = true ∧ 0 < binaryValue n a.numerator := by
  have hd : (0 : ℚ) < (binaryValue n a.denominator : ℚ) := by exact_mod_cast ha
  unfold BinaryFraction.interpret
  rw [div_lt_iff₀ hd, zero_mul]
  cases a.negative <;> simp

def binaryFractionLt {n : ℕ} (a b : BinaryFraction n) : BinaryWork Bool :=
  let difference := binaryFractionAdd a b.negate
  let z := binaryZeroTest (fractionWidth n) difference.value.numerator
  ⟨difference.value.negative && !z.value, difference.gates + z.gates + 3⟩

theorem binaryFractionLt_spec {n : ℕ} (a b : BinaryFraction n) (ha : a.Valid) (hb : b.Valid) :
    ((binaryFractionLt a b).value = true ↔ a.interpret < b.interpret) ∧
      (binaryFractionLt a b).gates = 18 * fractionWidth n * n + 29 * fractionWidth n + 9 := by
  let dif := binaryFractionAdd a b.negate
  let z := binaryZeroTest (fractionWidth n) dif.value.numerator
  obtain ⟨hv, hpos, hs⟩ := binaryFractionAdd_spec a b.negate ha hb
  have hz : z.value = true ↔ binaryValue (fractionWidth n) dif.value.numerator = 0 :=
    (binaryZeroTest_spec _ _).1
  have hzg : z.gates = 2 * fractionWidth n := (binaryZeroTest_spec _ _).2
  have hsub : dif.value.interpret = a.interpret - b.interpret := by
    exact hv.trans (by rw [b.negate_value, sub_eq_add_neg])
  have hneg := dif.value.neg_iff hpos
  refine ⟨?_, ?_⟩
  · change (dif.value.negative && !z.value) = true ↔ _
    rw [← sub_neg, ← hsub, hneg]
    have hiff : (!z.value) = true ↔ z.value ≠ true := by cases z.value <;> simp
    rw [Bool.and_eq_true, hiff]
    constructor
    · rintro ⟨hn, he⟩
      exact ⟨hn, Nat.pos_of_ne_zero (fun hh => he (hz.mpr hh))⟩
    · rintro ⟨hn, hp⟩
      exact ⟨hn, fun hh => hp.ne' (hz.mp hh)⟩
  · change dif.gates + z.gates + 3 = _
    rw [hs, hzg]
    ring

def binaryReduceAfter {n : ℕ} (r : BinaryWork (BinaryFraction n)) : BinaryWork (BinaryFraction n) :=
  let reduced := binaryFractionReduce r.value
  ⟨reduced.value, r.gates + reduced.gates⟩

theorem binaryReduceAfter_spec {n : ℕ} (r : BinaryWork (BinaryFraction n)) (hr : r.value.Valid) :
    let w := binaryReduceAfter r
    w.value.interpret = r.value.interpret ∧ w.value.Valid ∧
      Nat.Coprime (binaryValue n w.value.numerator) (binaryValue n w.value.denominator) ∧
      w.gates = r.gates + (2 * n * binaryEuclidStepGates n + 2 * (n * (11 * (n + 1) + 1))) := by
  obtain ⟨hv, hvalid, hcoprime, hg⟩ := binaryFractionReduce_spec r.value hr
  exact ⟨hv, hvalid, hcoprime, congrArg (r.gates + ·) hg⟩

end LeanPapers.LowRankCuts
