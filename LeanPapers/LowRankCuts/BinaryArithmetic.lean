import LeanPapers.LowRankCuts.Sampling

/-! Exact fixed-width binary circuits built from Boolean gates. -/

namespace LeanPapers.LowRankCuts

abbrev BinaryWord (n : ℕ) := Samples Bool n

structure BinaryWork (A : Type*) where
  value : A
  gates : ℕ

def binaryBit : Bool → ℕ
  | false => 0
  | true => 1

def binaryValue : (n : ℕ) → BinaryWord n → ℕ
  | 0, _ => 0
  | n + 1, w => binaryBit w.1 + 2 * binaryValue n w.2

theorem binaryValue_lt (n : ℕ) (w : BinaryWord n) : binaryValue n w < 2 ^ n := by
  induction n with
  | zero => norm_num [binaryValue]
  | succ n ih =>
    have h := ih w.2
    change binaryBit w.1 + 2 * binaryValue n w.2 < _
    rw [pow_succ]
    cases w.1 <;> simp only [binaryBit] <;> omega

def binaryZero : (n : ℕ) → BinaryWord n
  | 0 => ()
  | n + 1 => (false, binaryZero n)

@[simp] theorem binaryValue_zero (n : ℕ) : binaryValue n (binaryZero n) = 0 := by
  induction n <;> simp [binaryValue, binaryZero, binaryBit, *]

def binaryEncode : (n : ℕ) → ℕ → BinaryWord n
  | 0, _ => ()
  | n + 1, a => (decide (a % 2 = 1), binaryEncode n (a / 2))

theorem binaryEncode_value (n : ℕ) (a : ℕ) (h : a < 2 ^ n) :
    binaryValue n (binaryEncode n a) = a := by
  induction n generalizing a with
  | zero =>
    change a < 1 at h
    change 0 = a
    omega
  | succ n ih =>
    rw [pow_succ] at h
    change binaryBit (decide (a % 2 = 1)) + 2 * binaryValue n (binaryEncode n (a / 2)) = a
    rw [ih (a / 2) (by omega)]
    have hx := Nat.div_add_mod a 2
    have hb : a % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases he : a % 2 = 1 <;> simp only [he, decide_true, decide_false, binaryBit] <;> omega

def binaryFullAdd (a b carry : Bool) : Bool × Bool :=
  let x := Bool.xor a b
  (Bool.xor x carry, (a && b) || (x && carry))

theorem binaryFullAdd_value (a b carry : Bool) :
    binaryBit (binaryFullAdd a b carry).1 + 2 * binaryBit (binaryFullAdd a b carry).2 =
      binaryBit a + binaryBit b + binaryBit carry := by
  cases a <;> cases b <;> cases carry <;> decide

def binaryFullSub (a b borrow : Bool) : Bool × Bool :=
  let x := Bool.xor a b
  (Bool.xor x borrow, ((!a) && b) || ((!x) && borrow))

theorem binaryFullSub_value (a b borrow : Bool) :
    binaryBit a + 2 * binaryBit (binaryFullSub a b borrow).2 =
      binaryBit b + binaryBit borrow + binaryBit (binaryFullSub a b borrow).1 := by
  cases a <;> cases b <;> cases borrow <;> decide

def binaryAdd : (n : ℕ) → BinaryWord n → BinaryWord n → Bool → BinaryWork (BinaryWord n × Bool)
  | 0, _, _, c => ⟨((), c), 0⟩
  | n + 1, a, b, c =>
    let low := binaryFullAdd a.1 b.1 c
    let high := binaryAdd n a.2 b.2 low.2
    ⟨((low.1, high.value.1), high.value.2), high.gates + 5⟩

def binarySub : (n : ℕ) → BinaryWord n → BinaryWord n → Bool → BinaryWork (BinaryWord n × Bool)
  | 0, _, _, c => ⟨((), c), 0⟩
  | n + 1, a, b, c =>
    let low := binaryFullSub a.1 b.1 c
    let high := binarySub n a.2 b.2 low.2
    ⟨((low.1, high.value.1), high.value.2), high.gates + 7⟩

theorem binaryAdd_spec (n : ℕ) (a b : BinaryWord n) (c : Bool) :
    let s := binaryAdd n a b c
    binaryValue n s.value.1 + 2 ^ n * binaryBit s.value.2 =
      binaryValue n a + binaryValue n b + binaryBit c ∧ s.gates = 5 * n := by
  induction n generalizing c with
  | zero => simp [binaryAdd, binaryValue]
  | succ n ih =>
    let l := binaryFullAdd a.1 b.1 c
    let h := binaryAdd n a.2 b.2 l.2
    obtain ⟨hv, hg⟩ := ih a.2 b.2 l.2
    change binaryValue n h.value.1 + 2 ^ n * binaryBit h.value.2 =
      binaryValue n a.2 + binaryValue n b.2 + binaryBit l.2 at hv
    change h.gates = 5 * n at hg
    have hl : binaryBit l.1 + 2 * binaryBit l.2 =
        binaryBit a.1 + binaryBit b.1 + binaryBit c := binaryFullAdd_value _ _ _
    constructor
    · change binaryBit l.1 + 2 * binaryValue n h.value.1 + 2 ^ (n + 1) * binaryBit h.value.2 =
        binaryBit a.1 + 2 * binaryValue n a.2 + (binaryBit b.1 + 2 * binaryValue n b.2) + binaryBit c
      rw [pow_succ']
      nlinarith
    · change h.gates + 5 = 5 * (n + 1)
      omega

theorem binarySub_spec (n : ℕ) (a b : BinaryWord n) (c : Bool) :
    let s := binarySub n a b c
    binaryValue n a + 2 ^ n * binaryBit s.value.2 =
      binaryValue n b + binaryBit c + binaryValue n s.value.1 ∧ s.gates = 7 * n := by
  induction n generalizing c with
  | zero => simp [binarySub, binaryValue]
  | succ n ih =>
    let l := binaryFullSub a.1 b.1 c
    let h := binarySub n a.2 b.2 l.2
    obtain ⟨hv, hg⟩ := ih a.2 b.2 l.2
    change binaryValue n a.2 + 2 ^ n * binaryBit h.value.2 =
      binaryValue n b.2 + binaryBit l.2 + binaryValue n h.value.1 at hv
    change h.gates = 7 * n at hg
    have hl : binaryBit a.1 + 2 * binaryBit l.2 =
        binaryBit b.1 + binaryBit c + binaryBit l.1 := binaryFullSub_value _ _ _
    constructor
    · change binaryBit a.1 + 2 * binaryValue n a.2 + 2 ^ (n + 1) * binaryBit h.value.2 =
        binaryBit b.1 + 2 * binaryValue n b.2 + binaryBit c + (binaryBit l.1 + 2 * binaryValue n h.value.1)
      rw [pow_succ']
      nlinarith
    · change h.gates + 7 = 7 * (n + 1)
      omega

theorem binarySub_borrow_iff (n : ℕ) (a b : BinaryWord n) :
    (binarySub n a b false).value.2 = true ↔ binaryValue n a < binaryValue n b := by
  obtain ⟨h, _⟩ := binarySub_spec n a b false
  change binaryValue n a + 2 ^ n * binaryBit (binarySub n a b false).value.2 =
    binaryValue n b + binaryBit false + binaryValue n (binarySub n a b false).value.1 at h
  have hlt := binaryValue_lt n (binarySub n a b false).value.1
  constructor
  · intro hc
    have he : binaryValue n a + 2 ^ n =
        binaryValue n b + binaryValue n (binarySub n a b false).value.1 := by
      simpa only [hc, binaryBit, mul_one, add_zero] using h
    omega
  · intro hab
    by_contra hc
    have hfalse := Bool.eq_false_of_not_eq_true hc
    have he : binaryValue n a =
        binaryValue n b + binaryValue n (binarySub n a b false).value.1 := by
      simpa only [hfalse, binaryBit, mul_zero, add_zero] using h
    omega

theorem binarySub_value_of_le (n : ℕ) (a b : BinaryWord n) (h : binaryValue n b ≤ binaryValue n a) :
    binaryValue n (binarySub n a b false).value.1 = binaryValue n a - binaryValue n b := by
  obtain ⟨hv, _⟩ := binarySub_spec n a b false
  have hc : (binarySub n a b false).value.2 = false :=
    Bool.eq_false_of_not_eq_true (fun ht => (not_lt_of_ge h) ((binarySub_borrow_iff n a b).mp ht))
  simp only [hc, binaryBit, mul_zero, add_zero] at hv
  omega

def binaryZeroTest : (n : ℕ) → BinaryWord n → BinaryWork Bool
  | 0, _ => ⟨true, 0⟩
  | n + 1, x =>
    let t := binaryZeroTest n x.2
    ⟨!x.1 && t.value, t.gates + 2⟩

theorem binaryZeroTest_spec (n : ℕ) (x : BinaryWord n) :
    ((binaryZeroTest n x).value = true ↔ binaryValue n x = 0) ∧ (binaryZeroTest n x).gates = 2 * n := by
  induction n with
  | zero => simp [binaryZeroTest, binaryValue]
  | succ n ih =>
    obtain ⟨hv, hg⟩ := ih x.2
    constructor
    · change ((!x.1) && (binaryZeroTest n x.2).value) = true ↔
        binaryBit x.1 + 2 * binaryValue n x.2 = 0
      cases x.1 <;> simp [binaryBit, hv]
    · change (binaryZeroTest n x.2).gates + 2 = 2 * (n + 1)
      omega

end LeanPapers.LowRankCuts
