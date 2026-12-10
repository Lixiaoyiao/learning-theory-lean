import LeanPapers.LowRankCuts.BinaryArithmetic

/-! Schoolbook products and restoring division in the explicit Boolean model. -/

namespace LeanPapers.LowRankCuts

def binaryZeroExtend : (n : ℕ) → BinaryWord n → BinaryWord (n + 1)
  | 0, _ => (false, ())
  | n + 1, x => (x.1, binaryZeroExtend n x.2)

@[simp] theorem binaryZeroExtend_value (n : ℕ) (x : BinaryWord n) :
    binaryValue (n + 1) (binaryZeroExtend n x) = binaryValue n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change binaryBit x.1 + 2 * binaryValue (n + 1) (binaryZeroExtend n x.2) =
      binaryBit x.1 + 2 * binaryValue n x.2
    rw [ih]

def binaryPopHigh : (n : ℕ) → BinaryWord (n + 1) → BinaryWord n × Bool
  | 0, x => ((), x.1)
  | n + 1, x =>
    let hi := binaryPopHigh n x.2
    ((x.1, hi.1), hi.2)

theorem binaryPopHigh_value (n : ℕ) (x : BinaryWord (n + 1)) :
    binaryValue (n + 1) x = binaryValue n (binaryPopHigh n x).1 + 2 ^ n * binaryBit (binaryPopHigh n x).2 := by
  induction n with
  | zero => simp [binaryValue, binaryPopHigh]
  | succ n ih =>
    let y := binaryPopHigh n x.2
    change binaryBit x.1 + 2 * binaryValue (n + 1) x.2 =
      binaryBit x.1 + 2 * binaryValue n y.1 + 2 ^ (n + 1) * binaryBit y.2
    have h : binaryValue (n + 1) x.2 = binaryValue n y.1 + 2 ^ n * binaryBit y.2 := ih x.2
    rw [h, pow_succ']
    ring

theorem binaryPopHigh_mod (n : ℕ) (x : BinaryWord (n + 1)) :
    binaryValue n (binaryPopHigh n x).1 = binaryValue (n + 1) x % 2 ^ n := by
  rw [binaryPopHigh_value n x, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (binaryValue_lt _ _)]

theorem binaryAdd_mod (n : ℕ) (a b : BinaryWord n) (c : Bool) :
    binaryValue n (binaryAdd n a b c).value.1 =
      (binaryValue n a + binaryValue n b + binaryBit c) % 2 ^ n := by
  have h := (binaryAdd_spec n a b c).1
  rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (binaryValue_lt _ _)]

def binaryMask (sel : Bool) : (n : ℕ) → BinaryWord n → BinaryWork (BinaryWord n)
  | 0, _ => ⟨(), 0⟩
  | n + 1, x =>
    let lo := sel && x.1
    let hi := binaryMask sel n x.2
    ⟨(lo, hi.value), 1 + hi.gates⟩

theorem binaryMask_spec (sel : Bool) (n : ℕ) (x : BinaryWord n) :
    binaryValue n (binaryMask sel n x).value = binaryBit sel * binaryValue n x ∧
      (binaryMask sel n x).gates = n := by
  induction n with
  | zero => simp [binaryMask, binaryValue]
  | succ n ih =>
    obtain ⟨hv, hg⟩ := ih x.2
    constructor
    · change binaryBit (sel && x.1) + 2 * binaryValue n (binaryMask sel n x.2).value =
        binaryBit sel * (binaryBit x.1 + 2 * binaryValue n x.2)
      rw [hv]
      cases sel <;> simp [binaryBit]
    · change 1 + (binaryMask sel n x.2).gates = n + 1
      omega

def binaryMux (sel : Bool) : (n : ℕ) → BinaryWord n → BinaryWord n → BinaryWork (BinaryWord n)
  | 0, _, _ => ⟨(), 0⟩
  | n + 1, a, b =>
    let lo := (sel && a.1) || (!sel && b.1)
    let hi := binaryMux sel n a.2 b.2
    ⟨(lo, hi.value), 4 + hi.gates⟩

theorem binaryMux_spec (sel : Bool) (n : ℕ) (a b : BinaryWord n) :
    (binaryMux sel n a b).value = (if sel then a else b) ∧ (binaryMux sel n a b).gates = 4 * n := by
  induction n with
  | zero => cases sel <;> cases a <;> cases b <;> simp [binaryMux]
  | succ n ih =>
    obtain ⟨hv, hg⟩ := ih a.2 b.2
    constructor
    · change (((sel && a.1) || (!sel && b.1)), (binaryMux sel n a.2 b.2).value) = _
      rw [hv]
      cases sel <;> simp
    · change 4 + (binaryMux sel n a.2 b.2).gates = 4 * (n + 1)
      omega

def binaryMul (n : ℕ) (b : BinaryWord n) :
    (k : ℕ) → BinaryWord k → BinaryWork (BinaryWord n)
  | 0, _ => ⟨binaryZero n, 0⟩
  | k + 1, a =>
    let p := binaryMul n b k a.2
    let shifted := (binaryPopHigh n (false, p.value)).1
    let row := binaryMask a.1 n b
    let sum := binaryAdd n shifted row.value false
    ⟨sum.value.1, p.gates + row.gates + sum.gates⟩

theorem binaryMul_spec (n : ℕ) (b : BinaryWord n) (k : ℕ) (a : BinaryWord k) :
    binaryValue n (binaryMul n b k a).value = (binaryValue k a * binaryValue n b) % 2 ^ n ∧
      (binaryMul n b k a).gates = 6 * n * k := by
  induction k with
  | zero => simp [binaryMul, binaryValue]
  | succ k ih =>
    let p := binaryMul n b k a.2
    let shifted := (binaryPopHigh n (false, p.value)).1
    let row := binaryMask a.1 n b
    let sum := binaryAdd n shifted row.value false
    obtain ⟨hv, hg⟩ := ih a.2
    have hs : binaryValue n shifted = (2 * binaryValue n p.value) % 2 ^ n := by
      simp only [shifted, binaryPopHigh_mod, binaryValue, binaryBit, zero_add]
    obtain ⟨hr, hrg⟩ := binaryMask_spec a.1 n b
    constructor
    · change binaryValue n sum.value.1 = _
      unfold sum
      rw [binaryAdd_mod, hs, hr]
      simp only [binaryBit, add_zero, binaryValue]
      change (2 * binaryValue n p.value % 2 ^ n + binaryBit a.1 * binaryValue n b) % 2 ^ n =
        ((binaryBit a.1 + 2 * binaryValue k a.2) * binaryValue n b) % 2 ^ n
      change binaryValue n p.value = _ at hv
      rw [hv, Nat.mul_mod_mod, Nat.mod_add_mod]
      congr 1
      ring
    · change p.gates + row.gates + sum.gates = _
      change p.gates = _ at hg
      unfold sum row
      rw [hg, (binaryAdd_spec _ _ _ _).2, hrg]
      ring

def binaryDivStep (n : ℕ) (d r : BinaryWord n) (b : Bool) :
    BinaryWork (Bool × BinaryWord n) :=
  let x : BinaryWord (n + 1) := (b, r)
  let sub := binarySub (n + 1) x (binaryZeroExtend n d) false
  let bit := !sub.value.2
  let keep := binaryMux bit (n + 1) sub.value.1 x
  ⟨(bit, (binaryPopHigh n keep.value).1), sub.gates + 1 + keep.gates⟩

theorem binaryDivStep_spec (n : ℕ) (d r : BinaryWord n) (b : Bool)
    (hr : binaryValue n r < binaryValue n d) :
    let step := binaryDivStep n d r b
    binaryBit b + 2 * binaryValue n r =
      binaryValue n d * binaryBit step.value.1 + binaryValue n step.value.2 ∧
      binaryValue n step.value.2 < binaryValue n d ∧ step.gates = 11 * (n + 1) + 1 := by
  let x : BinaryWord (n + 1) := (b, r)
  let D := binaryZeroExtend n d
  let sub := binarySub (n + 1) x D false
  let bit := !sub.value.2
  let keep := binaryMux bit (n + 1) sub.value.1 x
  have hd : binaryValue (n + 1) D = binaryValue n d := binaryZeroExtend_value _ _
  have hx : binaryValue (n + 1) x = binaryBit b + 2 * binaryValue n r := rfl
  have hb : binaryBit b ≤ 1 := by cases b <;> decide
  have hxlt : binaryValue (n + 1) x < 2 * binaryValue n d := by omega
  have hbrr : sub.value.2 = true ↔ binaryValue (n + 1) x < binaryValue n d := by
    rw [← hd]
    exact binarySub_borrow_iff _ _ _
  obtain ⟨hkeep, hkg⟩ := binaryMux_spec bit (n + 1) sub.value.1 x
  change keep.value = (if bit then sub.value.1 else x) at hkeep
  change keep.gates = 4 * (n + 1) at hkg
  have hg : sub.gates = 7 * (n + 1) := (binarySub_spec _ _ _ _).2
  change binaryValue (n + 1) x = binaryValue n d * binaryBit bit +
    binaryValue n (binaryPopHigh n keep.value).1 ∧
    binaryValue n (binaryPopHigh n keep.value).1 < binaryValue n d ∧
    sub.gates + 1 + keep.gates = 11 * (n + 1) + 1
  have hresult : binaryValue (n + 1) x = binaryValue n d * binaryBit bit +
      binaryValue (n + 1) keep.value ∧ binaryValue (n + 1) keep.value < binaryValue n d := by
    cases h : sub.value.2
    · have hlo : binaryValue n d ≤ binaryValue (n + 1) x := by
        have hn : sub.value.2 ≠ true := by simp [h]
        exact le_of_not_gt (fun hh => hn (hbrr.mpr hh))
      have hsub := binarySub_value_of_le (n + 1) x D (by rwa [hd])
      change binaryValue (n + 1) sub.value.1 = _ at hsub
      have hk : keep.value = sub.value.1 := by simpa only [bit, h, Bool.not_false, if_true] using hkeep
      rw [hk, hsub, hd]
      simp only [bit, h, Bool.not_false, binaryBit, mul_one]
      exact ⟨by omega, by omega⟩
    · have hk : keep.value = x := by
        simpa only [bit, h, Bool.not_true, Bool.false_eq_true, if_false] using hkeep
      rw [hk]
      simp only [bit, h, Bool.not_true, binaryBit, mul_zero, zero_add, true_and]
      exact hbrr.mp h
  have hrn := (binaryPopHigh_mod n keep.value).trans
    (Nat.mod_eq_of_lt (hresult.2.trans (binaryValue_lt n d)))
  rw [hrn]
  exact ⟨hresult.1, hresult.2, by omega⟩

def binaryDiv (n : ℕ) (d : BinaryWord n) :
    (k : ℕ) → BinaryWord k → BinaryWork (BinaryWord k × BinaryWord n)
  | 0, _ => ⟨((), binaryZero n), 0⟩
  | k + 1, a =>
    let prev := binaryDiv n d k a.2
    let step := binaryDivStep n d prev.value.2 a.1
    ⟨((step.value.1, prev.value.1), step.value.2), prev.gates + step.gates⟩

theorem binaryDiv_spec (n : ℕ) (d : BinaryWord n) (hd : 0 < binaryValue n d) (k : ℕ) (a : BinaryWord k) :
    let p := binaryDiv n d k a
    binaryValue k a = binaryValue n d * binaryValue k p.value.1 + binaryValue n p.value.2 ∧
      binaryValue n p.value.2 < binaryValue n d ∧ p.gates = k * (11 * (n + 1) + 1) := by
  induction k with
  | zero => simp [binaryDiv, binaryValue, hd]
  | succ k ih =>
    let prev := binaryDiv n d k a.2
    let step := binaryDivStep n d prev.value.2 a.1
    obtain ⟨hv, hr, hg⟩ := ih a.2
    change binaryValue k a.2 = binaryValue n d * binaryValue k prev.value.1 + binaryValue n prev.value.2 at hv
    change prev.gates = _ at hg
    obtain ⟨hsv, hsr, hsg⟩ := binaryDivStep_spec n d prev.value.2 a.1 hr
    change binaryBit a.1 + 2 * binaryValue n prev.value.2 = _ at hsv
    refine ⟨?_, hsr, ?_⟩
    · change binaryBit a.1 + 2 * binaryValue k a.2 =
        binaryValue n d * (binaryBit step.value.1 + 2 * binaryValue k prev.value.1) + binaryValue n step.value.2
      rw [hv]
      nlinarith
    · change prev.gates + step.gates = _
      change step.gates = _ at hsg
      rw [hg, hsg]
      ring

theorem binaryDiv_value (n : ℕ) (d : BinaryWord n) (hd : 0 < binaryValue n d) (k : ℕ) (a : BinaryWord k) :
    let p := binaryDiv n d k a
    binaryValue k p.value.1 = binaryValue k a / binaryValue n d ∧
      binaryValue n p.value.2 = binaryValue k a % binaryValue n d := by
  let p := binaryDiv n d k a
  obtain ⟨hv, hr, _⟩ := binaryDiv_spec n d hd k a
  have h : binaryValue k a / binaryValue n d = binaryValue k p.value.1 ∧
      binaryValue k a % binaryValue n d = binaryValue n p.value.2 :=
    (Nat.div_mod_unique hd).2 ⟨by rw [hv, Nat.add_comm], hr⟩
  exact ⟨h.1.symm, h.2.symm⟩

end LeanPapers.LowRankCuts
