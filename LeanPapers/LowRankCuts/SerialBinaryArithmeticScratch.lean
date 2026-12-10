import LeanPapers.LowRankCuts.SerialRegisterStore
import LeanPapers.LowRankCuts.BinaryPivotChoice

/-! Serial Boolean scratch tapes for the arithmetic used by fraction comparison. -/

namespace LeanPapers.LowRankCuts

/-- The peak counts live Boolean payload in word tapes and Boolean frames.
It is separate from the counter for arithmetic gates. -/
structure SerialArithmeticWork (A : Type*) where
  arithmetic : BinaryWork A
  peakBits : ℕ

private def rippleTape (step : Bool → Bool → Bool → Bool × Bool) (g : ℕ) :
    (n : ℕ) → List Bool → List Bool → Bool → SerialArithmeticWork (List Bool × Bool)
  | 0, _, _, c => ⟨⟨([],c),0⟩,1⟩
  | n+1, a::as, b::bs, c =>
    let low := step a b c
    let high := rippleTape step g n as bs low.2
    let here := (a::as).length+(b::bs).length+g+4
    ⟨⟨(low.1::high.arithmetic.value.1,high.arithmetic.value.2),high.arithmetic.gates+g⟩,
      max here (1+high.peakBits)⟩
  | _+1, _, _, c => ⟨⟨([],c),0⟩,1⟩

private def rippleReference (step : Bool → Bool → Bool → Bool × Bool) (g : ℕ) :
    (n : ℕ) → BinaryWord n → BinaryWord n → Bool → BinaryWork (BinaryWord n × Bool)
  | 0, _, _, c => ⟨((),c),0⟩
  | n+1, a, b, c =>
    let low := step a.1 b.1 c
    let high := rippleReference step g n a.2 b.2 low.2
    ⟨((low.1,high.value.1),high.value.2),high.gates+g⟩

private theorem rippleTape_spec (step : Bool → Bool → Bool → Bool × Bool) (g n : ℕ)
    (a b : BinaryWord n) (c : Bool) :
    let tape := rippleTape step g n (encodeRegisterWord n a) (encodeRegisterWord n b) c
    let out := rippleReference step g n a b c
    tape.arithmetic = ⟨(encodeRegisterWord n out.value.1,out.value.2),out.gates⟩ ∧
      tape.peakBits ≤ 2*n+g+4 := by
  induction n generalizing c with
  | zero => simp [rippleTape,rippleReference,encodeRegisterWord]
  | succ n ih =>
    let low := step a.1 b.1 c
    obtain ⟨hv,hp⟩ := ih a.2 b.2 low.2
    simp only [encodeRegisterWord,rippleTape,rippleReference]
    change (let tape := rippleTape step g n (encodeRegisterWord n a.2) (encodeRegisterWord n b.2) low.2
      let ref := rippleReference step g n a.2 b.2 low.2
      BinaryWork.mk (low.1::tape.arithmetic.value.1,tape.arithmetic.value.2) (tape.arithmetic.gates+g) =
        ⟨(low.1::encodeRegisterWord n ref.value.1,ref.value.2),ref.gates+g⟩ ∧
      max ((a.1::encodeRegisterWord n a.2).length+(b.1::encodeRegisterWord n b.2).length+g+4)
        (1+tape.peakBits) ≤ 2*(n+1)+g+4)
    change (rippleTape step g n (encodeRegisterWord n a.2) (encodeRegisterWord n b.2) low.2).arithmetic = _ at hv
    change (rippleTape step g n (encodeRegisterWord n a.2) (encodeRegisterWord n b.2) low.2).peakBits ≤ _ at hp
    simp only [hv,List.length_cons,encodeRegisterWord_length,max_le_iff]
    exact ⟨trivial,by omega,by omega⟩

/-- Word input and output codecs reuse the sequential register representation. -/
def serialRipplePeakBits (n g : ℕ) : ℕ := 4*n+g+6

private def serialRipple (step : Bool → Bool → Bool → Bool × Bool) (g n : ℕ)
    (a b : BinaryWord n) (c : Bool) : SerialArithmeticWork (BinaryWord n × Bool) :=
  let x := encodeRegisterWord n a
  let y := encodeRegisterWord n b
  let t := rippleTape step g n x y c
  let z := serialReadRegisterWord n t.arithmetic.value.1
  let result := (z.value.map Prod.fst).getD (binaryZero n)
  ⟨⟨(result,t.arithmetic.value.2),t.arithmetic.gates⟩,
    max (2*n+x.length+y.length+2) (max t.peakBits (t.arithmetic.value.1.length+n+1))⟩

private theorem serialRipple_spec (step : Bool → Bool → Bool → Bool × Bool) (g n : ℕ)
    (a b : BinaryWord n) (c : Bool) :
    let out := serialRipple step g n a b c
    out.arithmetic = rippleReference step g n a b c ∧ out.peakBits ≤ serialRipplePeakBits n g := by
  let t := rippleTape step g n (encodeRegisterWord n a) (encodeRegisterWord n b) c
  let ref := rippleReference step g n a b c
  obtain ⟨ht,hp⟩ := rippleTape_spec step g n a b c
  change t.arithmetic = ⟨(encodeRegisterWord n ref.value.1,ref.value.2),ref.gates⟩ at ht
  change t.peakBits ≤ 2*n+g+4 at hp
  have hd := serialReadRegisterWord_encode n ref.value.1 []
  rw [List.append_nil] at hd
  change BinaryWork.mk
    (( (serialReadRegisterWord n t.arithmetic.value.1).value.map Prod.fst).getD (binaryZero n),
      t.arithmetic.value.2) t.arithmetic.gates = ref ∧
    max (2*n+(encodeRegisterWord n a).length+(encodeRegisterWord n b).length+2)
      (max t.peakBits (t.arithmetic.value.1.length+n+1)) ≤ serialRipplePeakBits n g
  simp only [ht,hd,Option.map_some,Option.getD_some,encodeRegisterWord_length,max_le_iff,serialRipplePeakBits]
  exact ⟨trivial,by omega,by omega,by omega⟩

def serialWordAdd (n : ℕ) (a b : BinaryWord n) (c : Bool) :
    SerialArithmeticWork (BinaryWord n × Bool) := serialRipple binaryFullAdd 5 n a b c

def serialWordSub (n : ℕ) (a b : BinaryWord n) (c : Bool) :
    SerialArithmeticWork (BinaryWord n × Bool) := serialRipple binaryFullSub 7 n a b c

private theorem rippleReference_add (n : ℕ) (a b : BinaryWord n) (c : Bool) :
    rippleReference binaryFullAdd 5 n a b c = binaryAdd n a b c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [rippleReference,binaryAdd,ih]

private theorem rippleReference_sub (n : ℕ) (a b : BinaryWord n) (c : Bool) :
    rippleReference binaryFullSub 7 n a b c = binarySub n a b c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [rippleReference,binarySub,ih]

theorem serialWordAdd_spec (n : ℕ) (a b : BinaryWord n) (c : Bool) :
    (serialWordAdd n a b c).arithmetic = binaryAdd n a b c ∧
      (serialWordAdd n a b c).peakBits ≤ serialRipplePeakBits n 5 := by
  simpa only [serialWordAdd,rippleReference_add] using serialRipple_spec binaryFullAdd 5 n a b c

theorem serialWordSub_spec (n : ℕ) (a b : BinaryWord n) (c : Bool) :
    (serialWordSub n a b c).arithmetic = binarySub n a b c ∧
      (serialWordSub n a b c).peakBits ≤ serialRipplePeakBits n 7 := by
  simpa only [serialWordSub,rippleReference_sub] using serialRipple_spec binaryFullSub 7 n a b c

private def muxRipple (a b c : Bool) : Bool × Bool := (binaryMuxBit c a b,c)

private def maskRipple (a _ c : Bool) : Bool × Bool := (c && a,c)

def serialWordMux (c : Bool) (n : ℕ) (a b : BinaryWord n) : SerialArithmeticWork (BinaryWord n) :=
  let o := serialRipple muxRipple 4 n a b c
  ⟨⟨o.arithmetic.value.1,o.arithmetic.gates⟩,o.peakBits⟩

def serialWordMask (c : Bool) (n : ℕ) (a : BinaryWord n) : SerialArithmeticWork (BinaryWord n) :=
  let o := serialRipple maskRipple 1 n a (binaryZero n) c
  ⟨⟨o.arithmetic.value.1,o.arithmetic.gates⟩,o.peakBits⟩

private theorem rippleReference_mux (c : Bool) (n : ℕ) (a b : BinaryWord n) :
    rippleReference muxRipple 4 n a b c = ⟨((binaryMux c n a b).value,c),(binaryMux c n a b).gates⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rippleReference,muxRipple,binaryMuxBit,binaryMux,ih,Nat.add_comm]

private theorem rippleReference_mask (c : Bool) (n : ℕ) (a b : BinaryWord n) :
    rippleReference maskRipple 1 n a b c = ⟨((binaryMask c n a).value,c),(binaryMask c n a).gates⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rippleReference,maskRipple,binaryMask,ih,Nat.add_comm]

theorem serialWordMux_spec (c : Bool) (n : ℕ) (a b : BinaryWord n) :
    (serialWordMux c n a b).arithmetic = binaryMux c n a b ∧
      (serialWordMux c n a b).peakBits ≤ serialRipplePeakBits n 4 := by
  obtain ⟨hv,hp⟩ := serialRipple_spec muxRipple 4 n a b c
  change (serialRipple muxRipple 4 n a b c).arithmetic = _ at hv
  refine ⟨?_,hp⟩
  simp only [serialWordMux,hv,rippleReference_mux]

theorem serialWordMask_spec (c : Bool) (n : ℕ) (a : BinaryWord n) :
    (serialWordMask c n a).arithmetic = binaryMask c n a ∧
      (serialWordMask c n a).peakBits ≤ serialRipplePeakBits n 1 := by
  obtain ⟨hv,hp⟩ := serialRipple_spec maskRipple 1 n a (binaryZero n) c
  change (serialRipple maskRipple 1 n a (binaryZero n) c).arithmetic = _ at hv
  refine ⟨?_,hp⟩
  simp only [serialWordMask,hv,rippleReference_mask]

private def serialZeroTape : List Bool → SerialArithmeticWork Bool
  | [] => ⟨⟨true,0⟩,1⟩
  | a::as =>
    let rest := serialZeroTape as
    ⟨⟨!a && rest.arithmetic.value,rest.arithmetic.gates+2⟩,
      max ((a::as).length+3) (1+rest.peakBits)⟩

private theorem serialZeroTape_spec (n : ℕ) (a : BinaryWord n) :
    let out := serialZeroTape (encodeRegisterWord n a)
    out.arithmetic = binaryZeroTest n a ∧ out.peakBits ≤ n+3 := by
  induction n with
  | zero => simp [encodeRegisterWord,serialZeroTape,binaryZeroTest]
  | succ n ih =>
    obtain ⟨hv,hp⟩ := ih a.2
    change (serialZeroTape (encodeRegisterWord n a.2)).arithmetic = _ at hv
    change (serialZeroTape (encodeRegisterWord n a.2)).peakBits ≤ _ at hp
    simp only [encodeRegisterWord,serialZeroTape,binaryZeroTest,hv,List.length_cons,
      encodeRegisterWord_length,max_le_iff]
    exact ⟨trivial,le_rfl,by omega⟩

def serialWordZeroTest (n : ℕ) (a : BinaryWord n) : SerialArithmeticWork Bool :=
  let tape := encodeRegisterWord n a
  let out := serialZeroTape tape
  ⟨out.arithmetic,max (n+tape.length) out.peakBits⟩

theorem serialWordZeroTest_spec (n : ℕ) (a : BinaryWord n) :
    (serialWordZeroTest n a).arithmetic = binaryZeroTest n a ∧
      (serialWordZeroTest n a).peakBits ≤ 2*n+3 := by
  obtain ⟨hv,hp⟩ := serialZeroTape_spec n a
  exact ⟨hv,max_le (by rw [encodeRegisterWord_length]; omega) (hp.trans (by omega))⟩

/-- A schoolbook row is masked and added using the serial word tapes.
The descending multiplier traversal retains a Boolean digit per call. -/
def serialWordMul (n : ℕ) (b : BinaryWord n) :
    (k : ℕ) → BinaryWord k → SerialArithmeticWork (BinaryWord n)
  | 0, _ => ⟨⟨binaryZero n,0⟩,n⟩
  | k+1, a =>
    let p := serialWordMul n b k a.2
    let shifted := (binaryPopHigh n (false,p.arithmetic.value)).1
    let row := serialWordMask a.1 n b
    let sum := serialWordAdd n shifted row.arithmetic.value false
    ⟨⟨sum.arithmetic.value.1,p.arithmetic.gates+row.arithmetic.gates+sum.arithmetic.gates⟩,
      max (1+p.peakBits) ((k+1)+4*n+3+max row.peakBits sum.peakBits)⟩

def serialWordMulPeakBits (n k : ℕ) : ℕ := k+8*n+18

theorem serialWordMul_spec (n : ℕ) (b : BinaryWord n) (k : ℕ) (a : BinaryWord k) :
    (serialWordMul n b k a).arithmetic = binaryMul n b k a ∧
      (serialWordMul n b k a).peakBits ≤ serialWordMulPeakBits n k := by
  induction k with
  | zero => exact ⟨rfl,by unfold serialWordMulPeakBits; change n ≤ _; omega⟩
  | succ k ih =>
    let p := serialWordMul n b k a.2
    let shifted := (binaryPopHigh n (false,p.arithmetic.value)).1
    let row := serialWordMask a.1 n b
    let sum := serialWordAdd n shifted row.arithmetic.value false
    obtain ⟨hp,hpb⟩ := ih a.2
    obtain ⟨hr,hrb⟩ := serialWordMask_spec a.1 n b
    obtain ⟨hs,hsb⟩ := serialWordAdd_spec n shifted row.arithmetic.value false
    change p.arithmetic = _ at hp
    change row.arithmetic = _ at hr
    change sum.arithmetic = _ at hs
    refine ⟨?_,?_⟩
    · change BinaryWork.mk sum.arithmetic.value.1
        (p.arithmetic.gates+row.arithmetic.gates+sum.arithmetic.gates) = _
      rw [hs,hr,hp]
      simp only [shifted,p,hp,binaryMul]
    · change max (1+p.peakBits) (k+1+4*n+3+max row.peakBits sum.peakBits) ≤ serialWordMulPeakBits n (k+1)
      change row.peakBits ≤ _ at hrb
      change sum.peakBits ≤ _ at hsb
      change p.peakBits ≤ _ at hpb
      have hBounds : serialRipplePeakBits n 1 ≤ serialRipplePeakBits n 5 := by
        unfold serialRipplePeakBits
        omega
      have hmax := (max_le_max hrb hsb).trans_eq (max_eq_right hBounds)
      simp only [serialWordMulPeakBits,serialRipplePeakBits] at hpb hmax ⊢
      exact max_le (by omega) (by omega)

def serialWideProduct (n : ℕ) (a b : BinaryWord n) : SerialArithmeticWork (BinaryWord (fractionWidth n)) :=
  let out := serialWordMul (fractionWidth n) (binaryWiden n b (n+1)) n a
  ⟨out.arithmetic,max (3*fractionWidth n+1) out.peakBits⟩

def serialWideProductPeakBits (n : ℕ) : ℕ := n+8*fractionWidth n+18

theorem serialWideProduct_spec (n : ℕ) (a b : BinaryWord n) :
    (serialWideProduct n a b).arithmetic = binaryWideProduct n a b ∧
      (serialWideProduct n a b).peakBits ≤ serialWideProductPeakBits n := by
  obtain ⟨hv,hp⟩ := serialWordMul_spec (fractionWidth n) (binaryWiden n b (n+1)) n a
  exact ⟨hv,max_le (by unfold serialWideProductPeakBits; omega) hp⟩

/-- The wide signed addition from the register kernel, with all its word
operations executed by the serial tapes. The local arena includes the
input, cross products, sums, differences, muxes and the returned word. -/
def serialFractionAdd {n : ℕ} (a b : BinaryFraction n) : SerialArithmeticWork (BinaryFraction (fractionWidth n)) :=
  let w := fractionWidth n
  let x := serialWideProduct n a.numerator b.denominator
  let y := serialWideProduct n b.numerator a.denominator
  let den := serialWideProduct n a.denominator b.denominator
  let sum := serialWordAdd w x.arithmetic.value y.arithmetic.value false
  let xy := serialWordSub w x.arithmetic.value y.arithmetic.value false
  let yx := serialWordSub w y.arithmetic.value x.arithmetic.value false
  let lt := xy.arithmetic.value.2
  let diff := serialWordMux lt w yx.arithmetic.value.1 xy.arithmetic.value.1
  let same := !(Bool.xor a.negative b.negative)
  let mag := serialWordMux same w sum.arithmetic.value.1 diff.arithmetic.value
  let localBits := 4*n+10*w+16
  let productPeak := max x.peakBits (max y.peakBits den.peakBits)
  let sumPeak := max sum.peakBits (max xy.peakBits yx.peakBits)
  let muxPeak := max diff.peakBits mag.peakBits
  ⟨⟨⟨binaryMuxBit lt b.negative a.negative,mag.arithmetic.value,den.arithmetic.value⟩,
      x.arithmetic.gates+y.arithmetic.gates+den.arithmetic.gates+sum.arithmetic.gates+xy.arithmetic.gates+
        yx.arithmetic.gates+diff.arithmetic.gates+mag.arithmetic.gates+6⟩,
    localBits+max productPeak (max sumPeak muxPeak)⟩

def serialFractionAddPeakBits (n : ℕ) : ℕ := 5*n+18*fractionWidth n+34

theorem serialFractionAdd_spec {n : ℕ} (a b : BinaryFraction n) :
    (serialFractionAdd a b).arithmetic = binaryFractionAdd a b ∧
      (serialFractionAdd a b).peakBits ≤ serialFractionAddPeakBits n := by
  have hprod (x y : BinaryWord n) := (serialWideProduct_spec n x y).1
  have hadd (w : ℕ) (x y : BinaryWord w) (c : Bool) := (serialWordAdd_spec w x y c).1
  have hsub (w : ℕ) (x y : BinaryWord w) (c : Bool) := (serialWordSub_spec w x y c).1
  have hmux (c : Bool) (w : ℕ) (x y : BinaryWord w) := (serialWordMux_spec c w x y).1
  constructor
  · simp only [serialFractionAdd,hprod,hadd,hsub,hmux,binaryFractionAdd]
  · let w := fractionWidth n
    let P := serialWideProductPeakBits n
    let x := serialWideProduct n a.numerator b.denominator
    let y := serialWideProduct n b.numerator a.denominator
    let den := serialWideProduct n a.denominator b.denominator
    let sum := serialWordAdd w x.arithmetic.value y.arithmetic.value false
    let xy := serialWordSub w x.arithmetic.value y.arithmetic.value false
    let yx := serialWordSub w y.arithmetic.value x.arithmetic.value false
    let diff := serialWordMux xy.arithmetic.value.2 w yx.arithmetic.value.1 xy.arithmetic.value.1
    let mag := serialWordMux (!(Bool.xor a.negative b.negative)) w sum.arithmetic.value.1 diff.arithmetic.value
    have hx : x.peakBits ≤ P := (serialWideProduct_spec n _ _).2
    have hy : y.peakBits ≤ P := (serialWideProduct_spec n _ _).2
    have hd : den.peakBits ≤ P := (serialWideProduct_spec n _ _).2
    have hs : sum.peakBits ≤ serialRipplePeakBits w 5 := (serialWordAdd_spec w _ _ false).2
    have hxy : xy.peakBits ≤ serialRipplePeakBits w 7 := (serialWordSub_spec w _ _ false).2
    have hyx : yx.peakBits ≤ serialRipplePeakBits w 7 := (serialWordSub_spec w _ _ false).2
    have hob : diff.peakBits ≤ serialRipplePeakBits w 4 := (serialWordMux_spec _ w _ _).2
    have hmg : mag.peakBits ≤ serialRipplePeakBits w 4 := (serialWordMux_spec _ w _ _).2
    have hsmall (g : ℕ) (hg : g ≤ 7) : serialRipplePeakBits w g ≤ P := by
      unfold serialRipplePeakBits P serialWideProductPeakBits
      change 4*w+g+6 ≤ n+8*w+18
      omega
    have hmax := max_le (max_le hx (max_le hy hd))
      (max_le (max_le (hs.trans (hsmall 5 (by decide)))
        (max_le (hxy.trans (hsmall 7 le_rfl)) (hyx.trans (hsmall 7 le_rfl))))
        (max_le (hob.trans (hsmall 4 (by decide))) (hmg.trans (hsmall 4 (by decide)))))
    change 4*n+10*w+16+max (max x.peakBits (max y.peakBits den.peakBits))
      (max (max sum.peakBits (max xy.peakBits yx.peakBits)) (max diff.peakBits mag.peakBits)) ≤ _
    exact (Nat.add_le_add_left hmax _).trans_eq (by unfold P serialWideProductPeakBits serialFractionAddPeakBits w; ring)

def serialFractionComparisonPeakBits (w : ℕ) : ℕ := 7*w+18*fractionWidth w+40

/-- Compare by the same subtraction and zero scan as `binaryFractionLt`,
with the subtraction and scan charged for their live Boolean tapes. -/
def serialFractionLt {n : ℕ} (a b : BinaryFraction n) : SerialArithmeticWork Bool :=
  let w := fractionWidth n
  let dif := serialFractionAdd a b.negate
  let test := serialWordZeroTest w dif.arithmetic.value.numerator
  ⟨⟨dif.arithmetic.value.negative && !test.arithmetic.value,dif.arithmetic.gates+test.arithmetic.gates+3⟩,
    max (2*n+3+dif.peakBits) (4*n+2*w+8+test.peakBits)⟩

theorem serialFractionLt_spec {n : ℕ} (a b : BinaryFraction n) :
    (serialFractionLt a b).arithmetic = binaryFractionLt a b ∧
      (serialFractionLt a b).peakBits ≤ serialFractionComparisonPeakBits n := by
  let w := fractionWidth n
  let dif := serialFractionAdd a b.negate
  let test := serialWordZeroTest w dif.arithmetic.value.numerator
  obtain ⟨hd,hdp⟩ := serialFractionAdd_spec a b.negate
  obtain ⟨ht,htp⟩ := serialWordZeroTest_spec w dif.arithmetic.value.numerator
  change dif.arithmetic = _ at hd
  change test.arithmetic = _ at ht
  refine ⟨?_,?_⟩
  · change BinaryWork.mk (dif.arithmetic.value.negative && !test.arithmetic.value)
      (dif.arithmetic.gates+test.arithmetic.gates+3) = _
    rw [ht,hd,binaryFractionLt]
  · change max (2*n+3+dif.peakBits) (4*n+2*w+8+test.peakBits) ≤ _
    change dif.peakBits ≤ _ at hdp
    change test.peakBits ≤ _ at htp
    unfold serialFractionAddPeakBits at hdp
    unfold serialFractionComparisonPeakBits
    change max (2*n+3+dif.peakBits) (4*n+2*w+8+test.peakBits) ≤ 7*n+18*w+40
    exact max_le (by omega) (by omega)

end LeanPapers.LowRankCuts
