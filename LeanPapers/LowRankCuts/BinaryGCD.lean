import LeanPapers.LowRankCuts.BinaryProductDivision

/-! Fixed-fuel Euclidean normalization in the explicit Boolean gate model. -/

namespace LeanPapers.LowRankCuts

def euclidStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2, p.1 % p.2)

def euclidIter : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | k + 1, p => euclidIter k (euclidStep p)

private theorem euclidStep_gcd (a b : ℕ) :
    Nat.gcd (euclidStep (a, b)).1 (euclidStep (a, b)).2 = Nat.gcd a b := by
  by_cases h : b = 0
  · simp [euclidStep, h]
  · change Nat.gcd (if b = 0 then (a, b) else (b, a % b)).1
      (if b = 0 then (a, b) else (b, a % b)).2 = _
    rw [if_neg h]
    change Nat.gcd b (a % b) = _
    rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm b a]

private theorem euclidIter_gcd (k : ℕ) (p : ℕ × ℕ) :
    Nat.gcd (euclidIter k p).1 (euclidIter k p).2 = Nat.gcd p.1 p.2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    change Nat.gcd (euclidIter k (euclidStep p)).1 (euclidIter k (euclidStep p)).2 = _
    rw [ih]
    exact euclidStep_gcd p.1 p.2

private theorem euclidTwo_small (n a b : ℕ) (hb : b < 2 ^ (n + 1)) :
    (euclidStep (euclidStep (a, b))).2 < 2 ^ n := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  by_cases hz : b = 0
  · simp [euclidStep, hz, hp]
  · have hbpos : 0 < b := Nat.pos_of_ne_zero hz
    have hrlt := Nat.mod_lt a hbpos
    rw [pow_succ] at hb
    by_cases hr : a % b = 0
    · simp [euclidStep, hz, hr, hp]
    · simp only [euclidStep, if_neg hz, if_neg hr]
      by_cases hhalf : 2 * (a % b) ≤ b
      · have h := Nat.mod_lt b (Nat.pos_of_ne_zero hr)
        omega
      · rw [Nat.mod_eq_sub_mod hrlt.le, Nat.mod_eq_of_lt (by omega)]
        omega

theorem euclidIter_stops (n a b : ℕ) (hb : b < 2 ^ n) :
    (euclidIter (2 * n) (a, b)).2 = 0 := by
  induction n generalizing a b with
  | zero =>
    change b < 1 at hb
    change b = 0
    omega
  | succ n ih =>
    let p := euclidStep (euclidStep (a, b))
    have h := euclidTwo_small n a b hb
    rw [Nat.mul_succ]
    exact ih p.1 p.2 h

def binaryEuclidStep (n : ℕ) (p : BinaryWord n × BinaryWord n) :
    BinaryWork (BinaryWord n × BinaryWord n) :=
  let z := binaryZeroTest n p.2
  let qr := binaryDiv n p.2 n p.1
  let a := binaryMux z.value n p.1 p.2
  let b := binaryMux z.value n p.2 qr.value.2
  ⟨(a.value, b.value), z.gates + qr.gates + a.gates + b.gates⟩

theorem binaryDiv_gates (n : ℕ) (d : BinaryWord n) (k : ℕ) (a : BinaryWord k) :
    (binaryDiv n d k a).gates = k * (11 * (n + 1) + 1) := by
  induction k with
  | zero => simp [binaryDiv]
  | succ k ih =>
    let p := binaryDiv n d k a.2
    let s := binaryDivStep n d p.value.2 a.1
    change p.gates + s.gates = _
    have hg : p.gates = _ := ih a.2
    have hs : s.gates = 11 * (n + 1) + 1 := by
      unfold s binaryDivStep
      dsimp only
      rw [(binarySub_spec _ _ _ _).2, (binaryMux_spec _ _ _ _).2]
      ring
    rw [hg, hs]
    ring

def binaryEuclidStepGates (n : ℕ) : ℕ := n * (11 * (n + 1) + 1) + 10 * n

theorem binaryEuclidStep_spec (n : ℕ) (p : BinaryWord n × BinaryWord n) :
    let out := binaryEuclidStep n p
    (binaryValue n out.value.1, binaryValue n out.value.2) =
      euclidStep (binaryValue n p.1, binaryValue n p.2) ∧ out.gates = binaryEuclidStepGates n := by
  let z := binaryZeroTest n p.2
  let qr := binaryDiv n p.2 n p.1
  have hz := (binaryZeroTest_spec n p.2).1
  constructor
  · dsimp only [binaryEuclidStep]
    rw [(binaryMux_spec _ _ _ _).1, (binaryMux_spec _ _ _ _).1]
    unfold euclidStep
    change (binaryValue n (if z.value then p.1 else p.2),
      binaryValue n (if z.value then p.2 else qr.value.2)) = _
    by_cases hd : binaryValue n p.2 = 0
    · have he : z.value = true := hz.mpr hd
      simp [he, hd]
    · have he : z.value = false := Bool.eq_false_of_not_eq_true (fun h => hd (hz.mp h))
      have hv : binaryValue n qr.value.2 = binaryValue n p.1 % binaryValue n p.2 :=
        (binaryDiv_value n p.2 (Nat.pos_of_ne_zero hd) n p.1).2
      simp [he, hd, hv]
  · dsimp only [binaryEuclidStep]
    rw [(binaryZeroTest_spec _ _).2, binaryDiv_gates, (binaryMux_spec _ _ _ _).2,
      (binaryMux_spec _ _ _ _).2]
    unfold binaryEuclidStepGates
    ring

def binaryEuclid (n : ℕ) :
    ℕ → BinaryWord n × BinaryWord n → BinaryWork (BinaryWord n × BinaryWord n)
  | 0, p => ⟨p, 0⟩
  | k + 1, p =>
    let step := binaryEuclidStep n p
    let next := binaryEuclid n k step.value
    ⟨next.value, step.gates + next.gates⟩

theorem binaryEuclid_spec (n k : ℕ) (p : BinaryWord n × BinaryWord n) :
    let out := binaryEuclid n k p
    (binaryValue n out.value.1, binaryValue n out.value.2) =
      euclidIter k (binaryValue n p.1, binaryValue n p.2) ∧ out.gates = k * binaryEuclidStepGates n := by
  induction k generalizing p with
  | zero => simp [binaryEuclid, euclidIter]
  | succ k ih =>
    let step := binaryEuclidStep n p
    obtain ⟨hv, hg⟩ := ih step.value
    obtain ⟨hsv, hsg⟩ := binaryEuclidStep_spec n p
    change (binaryValue n step.value.1, binaryValue n step.value.2) = _ at hsv
    constructor
    · change _ = euclidIter k (euclidStep (binaryValue n p.1, binaryValue n p.2))
      exact hv.trans (congrArg (euclidIter k) hsv)
    · change step.gates + (binaryEuclid n k step.value).gates = _
      change step.gates = _ at hsg
      rw [hg, hsg, Nat.succ_mul, Nat.add_comm]

def binaryGcd (n : ℕ) (a b : BinaryWord n) : BinaryWork (BinaryWord n) :=
  let state := binaryEuclid n (2 * n) (a, b)
  ⟨state.value.1, state.gates⟩

theorem binaryGcd_spec (n : ℕ) (a b : BinaryWord n) :
    binaryValue n (binaryGcd n a b).value = Nat.gcd (binaryValue n a) (binaryValue n b) ∧
      (binaryGcd n a b).gates = 2 * n * binaryEuclidStepGates n := by
  let p := (binaryValue n a, binaryValue n b)
  let q := euclidIter (2 * n) p
  obtain ⟨hv, hg⟩ := binaryEuclid_spec n (2 * n) (a, b)
  have hq : q.2 = 0 := euclidIter_stops n _ _ (binaryValue_lt n b)
  have hh : Nat.gcd q.1 q.2 = Nat.gcd p.1 p.2 := euclidIter_gcd _ _
  rw [hq, Nat.gcd_zero_right] at hh
  exact ⟨(congrArg Prod.fst hv).trans hh, hg⟩

def binaryReduce (n : ℕ) (a b : BinaryWord n) : BinaryWork (BinaryWord n × BinaryWord n) :=
  let gcd := binaryGcd n a b
  let num := binaryDiv n gcd.value n a
  let den := binaryDiv n gcd.value n b
  ⟨(num.value.1, den.value.1), gcd.gates + num.gates + den.gates⟩

theorem binaryReduce_spec (n : ℕ) (a b : BinaryWord n) (hb : 0 < binaryValue n b) :
    let p := binaryReduce n a b
    let g := Nat.gcd (binaryValue n a) (binaryValue n b)
    binaryValue n p.value.1 = binaryValue n a / g ∧
      binaryValue n p.value.2 = binaryValue n b / g ∧
      p.gates = 2 * n * binaryEuclidStepGates n + 2 * (n * (11 * (n + 1) + 1)) := by
  let gcd := binaryGcd n a b
  obtain ⟨hv, hwork⟩ := binaryGcd_spec n a b
  have hp : 0 < binaryValue n gcd.value := by
    change 0 < binaryValue n (binaryGcd n a b).value
    rw [hv]
    exact Nat.gcd_pos_of_pos_right _ hb
  refine ⟨(binaryDiv_value n gcd.value hp n a).1.trans (by rw [hv]),
    (binaryDiv_value n gcd.value hp n b).1.trans (by rw [hv]), ?_⟩
  dsimp only [binaryReduce]
  rw [hwork, binaryDiv_gates, binaryDiv_gates]
  ring

end LeanPapers.LowRankCuts
