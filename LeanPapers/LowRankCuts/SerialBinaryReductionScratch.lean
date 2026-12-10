import LeanPapers.LowRankCuts.SerialBinaryArithmeticScratch

/-! Serial restoring division and the Euclidean normalization loop. -/

namespace LeanPapers.LowRankCuts

private def serialDivStep (n : ℕ) (d r : BinaryWord n) (digit : Bool) :
    SerialArithmeticWork (Bool × BinaryWord n) :=
  let x : BinaryWord (n+1) := (digit,r)
  let sub := serialWordSub (n+1) x (binaryZeroExtend n d) false
  let bit := !sub.arithmetic.value.2
  let keep := serialWordMux bit (n+1) sub.arithmetic.value.1 x
  ⟨⟨(bit,(binaryPopHigh n keep.arithmetic.value).1),sub.arithmetic.gates+1+keep.arithmetic.gates⟩,
    4*(n+1)+6+max sub.peakBits keep.peakBits⟩

private theorem serialDivStep_spec (n : ℕ) (d r : BinaryWord n) (digit : Bool) :
    (serialDivStep n d r digit).arithmetic = binaryDivStep n d r digit ∧
      (serialDivStep n d r digit).peakBits ≤ 8*n+28 := by
  let x : BinaryWord (n+1) := (digit,r)
  let sub := serialWordSub (n+1) x (binaryZeroExtend n d) false
  let keep := serialWordMux (!sub.arithmetic.value.2) (n+1) sub.arithmetic.value.1 x
  obtain ⟨hsub,hsp⟩ := serialWordSub_spec (n+1) x (binaryZeroExtend n d) false
  obtain ⟨hkeep,hkp⟩ := serialWordMux_spec (!sub.arithmetic.value.2) (n+1) sub.arithmetic.value.1 x
  change sub.arithmetic = _ at hsub
  change sub.peakBits ≤ _ at hsp
  change keep.arithmetic = _ at hkeep
  change keep.peakBits ≤ _ at hkp
  refine ⟨?_,?_⟩
  · change BinaryWork.mk (!sub.arithmetic.value.2,(binaryPopHigh n keep.arithmetic.value).1)
      (sub.arithmetic.gates+1+keep.arithmetic.gates) = binaryDivStep n d r digit
    rw [hkeep,hsub,binaryDivStep]
  · change 4*(n+1)+6+max sub.peakBits keep.peakBits ≤ _
    have hmax : max sub.peakBits keep.peakBits ≤ 4*(n+1)+13 := by
      unfold serialRipplePeakBits at hsp hkp
      exact max_le hsp (hkp.trans (by omega))
    omega

/-- Execute the reference restoring division with serial subtraction and
mux. The descending traversal accounts for one pending digit per step. -/
def serialWordDiv (n : ℕ) (d : BinaryWord n) :
    (k : ℕ) → BinaryWord k → SerialArithmeticWork (BinaryWord k × BinaryWord n)
  | 0, _ => ⟨⟨((),binaryZero n),0⟩,n⟩
  | k+1, a =>
    let prior := serialWordDiv n d k a.2
    let step := serialDivStep n d prior.arithmetic.value.2 a.1
    ⟨⟨((step.arithmetic.value.1,prior.arithmetic.value.1),step.arithmetic.value.2),
      prior.arithmetic.gates+step.arithmetic.gates⟩,
      max (1+prior.peakBits) (2*(k+1)+3*n+4+step.peakBits)⟩

def serialWordDivPeakBits (n k : ℕ) : ℕ := 3*k+12*n+45

theorem serialWordDiv_spec (n : ℕ) (d : BinaryWord n) (k : ℕ) (a : BinaryWord k) :
    (serialWordDiv n d k a).arithmetic = binaryDiv n d k a ∧
      (serialWordDiv n d k a).peakBits ≤ serialWordDivPeakBits n k := by
  induction k with
  | zero => exact ⟨rfl,by change n ≤ 3*0+12*n+45; omega⟩
  | succ k ih =>
    let p := serialWordDiv n d k a.2
    let t := serialDivStep n d p.arithmetic.value.2 a.1
    obtain ⟨hp,hpp⟩ := ih a.2
    obtain ⟨ht,htp⟩ := serialDivStep_spec n d p.arithmetic.value.2 a.1
    change p.arithmetic = _ at hp
    change p.peakBits ≤ _ at hpp
    change t.arithmetic = _ at ht
    change t.peakBits ≤ _ at htp
    refine ⟨?_,?_⟩
    · change BinaryWork.mk ((t.arithmetic.value.1,p.arithmetic.value.1),t.arithmetic.value.2)
        (p.arithmetic.gates+t.arithmetic.gates) = _
      rw [ht,hp,binaryDiv]
      rfl
    · change max (1+p.peakBits) (2*(k+1)+3*n+4+t.peakBits) ≤ serialWordDivPeakBits n (k+1)
      unfold serialWordDivPeakBits at hpp ⊢
      exact max_le (by omega) (by omega)

private def serialEuclidStep (n : ℕ) (p : BinaryWord n × BinaryWord n) :
    SerialArithmeticWork (BinaryWord n × BinaryWord n) :=
  let z := serialWordZeroTest n p.2
  let qr := serialWordDiv n p.2 n p.1
  let a := serialWordMux z.arithmetic.value n p.1 p.2
  let b := serialWordMux z.arithmetic.value n p.2 qr.arithmetic.value.2
  ⟨⟨(a.arithmetic.value,b.arithmetic.value),z.arithmetic.gates+qr.arithmetic.gates+a.arithmetic.gates+b.arithmetic.gates⟩,
    6*n+4+max z.peakBits (max qr.peakBits (max a.peakBits b.peakBits))⟩

def serialEuclidPeakBits (n : ℕ) : ℕ := 22*n+50

private theorem serialEuclidStep_spec (n : ℕ) (p : BinaryWord n × BinaryWord n) :
    (serialEuclidStep n p).arithmetic = binaryEuclidStep n p ∧
      (serialEuclidStep n p).peakBits ≤ serialEuclidPeakBits n := by
  let z := serialWordZeroTest n p.2
  let qr := serialWordDiv n p.2 n p.1
  let a := serialWordMux z.arithmetic.value n p.1 p.2
  let b := serialWordMux z.arithmetic.value n p.2 qr.arithmetic.value.2
  obtain ⟨hz,hzp⟩ := serialWordZeroTest_spec n p.2
  obtain ⟨hq,hqp⟩ := serialWordDiv_spec n p.2 n p.1
  obtain ⟨ha,hap⟩ := serialWordMux_spec z.arithmetic.value n p.1 p.2
  obtain ⟨hb,hbp⟩ := serialWordMux_spec z.arithmetic.value n p.2 qr.arithmetic.value.2
  change z.arithmetic = _ at hz
  change qr.arithmetic = _ at hq
  change a.arithmetic = _ at ha
  change b.arithmetic = _ at hb
  refine ⟨?_,?_⟩
  · change BinaryWork.mk (a.arithmetic.value,b.arithmetic.value)
      (z.arithmetic.gates+qr.arithmetic.gates+a.arithmetic.gates+b.arithmetic.gates) = _
    rw [ha,hb,hz,hq,binaryEuclidStep]
  · change 6*n+4+max z.peakBits (max qr.peakBits (max a.peakBits b.peakBits)) ≤ _
    change z.peakBits ≤ _ at hzp
    change qr.peakBits ≤ _ at hqp
    change a.peakBits ≤ _ at hap
    change b.peakBits ≤ _ at hbp
    unfold serialWordDivPeakBits at hqp
    unfold serialRipplePeakBits at hap hbp
    have hmax : max z.peakBits (max qr.peakBits (max a.peakBits b.peakBits)) ≤ 15*n+45 :=
      max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
    unfold serialEuclidPeakBits
    omega

private def serialEuclidLoop (n : ℕ) : ℕ → (BinaryWord n × BinaryWord n) → ℕ → ℕ →
    SerialArithmeticWork (BinaryWord n × BinaryWord n)
  | 0,p,gates,peak => ⟨⟨p,gates⟩,max (2*n) peak⟩
  | k+1,p,gates,peak =>
    let out := serialEuclidStep n p
    serialEuclidLoop n k out.arithmetic.value (gates+out.arithmetic.gates) (max peak out.peakBits)

private theorem serialEuclidLoop_spec (n k : ℕ) (p : BinaryWord n × BinaryWord n) (gates peak : ℕ) :
    let out := serialEuclidLoop n k p gates peak
    let ref := binaryEuclid n k p
    out.arithmetic = ⟨ref.value,gates+ref.gates⟩ ∧ out.peakBits ≤ max peak (serialEuclidPeakBits n) := by
  induction k generalizing p gates peak with
  | zero =>
    simp only [serialEuclidLoop,binaryEuclid,add_zero,max_le_iff]
    exact ⟨trivial,(show 2*n ≤ serialEuclidPeakBits n by unfold serialEuclidPeakBits; omega).trans
      (le_max_right _ _),le_max_left _ _⟩
  | succ k ih =>
    let e := serialEuclidStep n p
    obtain ⟨he,hep⟩ := serialEuclidStep_spec n p
    obtain ⟨hv,hp⟩ := ih e.arithmetic.value (gates+e.arithmetic.gates) (max peak e.peakBits)
    refine ⟨?_,hp.trans ?_⟩
    · change e.arithmetic = _ at he
      change (serialEuclidLoop n k e.arithmetic.value (gates+e.arithmetic.gates) (max peak e.peakBits)).arithmetic = _
      rw [hv,he,binaryEuclid,add_assoc]
    · exact max_le (max_le (le_max_left _ _) (hep.trans (le_max_right _ _))) (le_max_right _ _)

def serialWordEuclid (n k : ℕ) (p : BinaryWord n × BinaryWord n) :
    SerialArithmeticWork (BinaryWord n × BinaryWord n) := serialEuclidLoop n k p 0 0

/-- The current Euclidean pair is reused and the bound has no dependence on fuel. -/
theorem serialWordEuclid_spec (n k : ℕ) (p : BinaryWord n × BinaryWord n) :
    (serialWordEuclid n k p).arithmetic = binaryEuclid n k p ∧
      (serialWordEuclid n k p).peakBits ≤ serialEuclidPeakBits n := by
  simpa only [serialWordEuclid,zero_add,zero_le,max_eq_right] using serialEuclidLoop_spec n k p 0 0

/-- Euclid followed by exact restoring quotients of both original words. -/
def serialWordReduce (n : ℕ) (a b : BinaryWord n) : SerialArithmeticWork (BinaryWord n × BinaryWord n) :=
  let gcd := serialWordEuclid n (2*n) (a,b)
  let na := serialWordDiv n gcd.arithmetic.value.1 n a
  let nb := serialWordDiv n gcd.arithmetic.value.1 n b
  ⟨⟨(na.arithmetic.value.1,nb.arithmetic.value.1),gcd.arithmetic.gates+na.arithmetic.gates+nb.arithmetic.gates⟩,
    7*n+4+max gcd.peakBits (max na.peakBits nb.peakBits)⟩

def serialWordReducePeakBits (n : ℕ) : ℕ := 29*n+54

theorem serialWordReduce_spec (n : ℕ) (a b : BinaryWord n) :
    (serialWordReduce n a b).arithmetic = binaryReduce n a b ∧
      (serialWordReduce n a b).peakBits ≤ serialWordReducePeakBits n := by
  let g := serialWordEuclid n (2*n) (a,b)
  let na := serialWordDiv n g.arithmetic.value.1 n a
  let nb := serialWordDiv n g.arithmetic.value.1 n b
  obtain ⟨hg,hgp⟩ := serialWordEuclid_spec n (2*n) (a,b)
  obtain ⟨ha,hap⟩ := serialWordDiv_spec n g.arithmetic.value.1 n a
  obtain ⟨hb,hbp⟩ := serialWordDiv_spec n g.arithmetic.value.1 n b
  change g.arithmetic = _ at hg
  change na.arithmetic = _ at ha
  change nb.arithmetic = _ at hb
  refine ⟨?_,?_⟩
  · change BinaryWork.mk (na.arithmetic.value.1,nb.arithmetic.value.1)
      (g.arithmetic.gates+na.arithmetic.gates+nb.arithmetic.gates) = _
    rw [ha,hb,hg,binaryReduce,binaryGcd]
  · change 7*n+4+max g.peakBits (max na.peakBits nb.peakBits) ≤ _
    change g.peakBits ≤ _ at hgp
    change na.peakBits ≤ _ at hap
    change nb.peakBits ≤ _ at hbp
    unfold serialWordDivPeakBits at hap hbp
    have hN : max g.peakBits (max na.peakBits nb.peakBits) ≤ serialEuclidPeakBits n :=
      max_le hgp (max_le (hap.trans (by unfold serialEuclidPeakBits; omega))
        (hbp.trans (by unfold serialEuclidPeakBits; omega)))
    exact (Nat.add_le_add_left hN _).trans_eq (by unfold serialWordReducePeakBits serialEuclidPeakBits; ring)

def serialFractionReduce {n : ℕ} (x : BinaryFraction n) : SerialArithmeticWork (BinaryFraction n) :=
  let r := serialWordReduce n x.numerator x.denominator
  ⟨⟨⟨x.negative,r.arithmetic.value.1,r.arithmetic.value.2⟩,r.arithmetic.gates⟩,r.peakBits+1⟩

theorem serialFractionReduce_spec {n : ℕ} (x : BinaryFraction n) :
    (serialFractionReduce x).arithmetic = binaryFractionReduce x ∧
      (serialFractionReduce x).peakBits ≤ 29*n+55 := by
  obtain ⟨hv,hp⟩ := serialWordReduce_spec n x.numerator x.denominator
  exact ⟨by simp only [serialFractionReduce,binaryFractionReduce,hv],Nat.add_le_add_right hp 1⟩

end LeanPapers.LowRankCuts
