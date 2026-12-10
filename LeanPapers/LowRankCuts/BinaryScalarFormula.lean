import LeanPapers.LowRankCuts.BinaryFractionPower
import LeanPapers.LowRankCuts.BinarySampleTrace

/-! Formulas in scalar schedule parameters compile to padded rational wires. -/

namespace LeanPapers.LowRankCuts

def binaryPadFraction {b w : ℕ} (h : b ≤ w) (a : BinaryFraction b) : BinaryFraction w :=
  cast (congrArg BinaryFraction (Nat.add_sub_of_le h))
    ⟨a.negative,binaryWiden b a.numerator (w-b),binaryWiden b a.denominator (w-b)⟩

private theorem cast_fraction_spec {b w : ℕ} (e : b = w) (a : BinaryFraction b) :
    (cast (congrArg BinaryFraction e) a).interpret = a.interpret ∧
      ((cast (congrArg BinaryFraction e) a).Valid ↔ a.Valid) := by
  subst w
  exact ⟨rfl,Iff.rfl⟩

theorem binaryPadFraction_spec {b w : ℕ} (h : b ≤ w) (a : BinaryFraction b) :
    (binaryPadFraction h a).interpret = a.interpret ∧ ((binaryPadFraction h a).Valid ↔ a.Valid) := by
  unfold binaryPadFraction
  obtain ⟨hv,hd⟩ := cast_fraction_spec (Nat.add_sub_of_le h)
    (⟨a.negative,binaryWiden b a.numerator (w-b),binaryWiden b a.denominator (w-b)⟩ :
      BinaryFraction (b+(w-b)))
  rw [hv,hd]
  simp [BinaryFraction.interpret,BinaryFraction.Valid]

inductive BinaryScalarFormula where
  | wire (width : ℕ) (value : BinaryFraction width)
  | constant (value : ℕ)
  | power (base : BinaryScalarFormula) (exponent : ℕ)
  | apply (op : RationalOp) (lhs rhs : BinaryScalarFormula)

namespace BinaryScalarFormula

def width : BinaryScalarFormula → ℕ
  | .wire n _ => n
  | .constant n => unsignedBits n
  | .power e j => binaryPowerWidth e.width j
  | .apply _ a b => fractionWidth (a.width+b.width)

def rationalValue : BinaryScalarFormula → ℚ
  | .wire _ a => a.interpret
  | .constant n => n
  | .power a j => a.rationalValue^j
  | .apply op a b => op.eval a.rationalValue b.rationalValue

def Valid : BinaryScalarFormula → Prop
  | .wire _ a => a.Valid
  | .constant _ => True
  | .power a _ => a.Valid
  | .apply _ a b => a.Valid ∧ b.Valid

def gateBound : BinaryScalarFormula → ℕ
  | .wire _ _ => 0
  | .constant _ => 0
  | .power a j => a.gateBound+12*binaryPowerWidth a.width j*a.width*j
  | .apply _ a b => a.gateBound+b.gateBound+wideOperationGateBound (a.width+b.width)

def execute (e : BinaryScalarFormula) : BinaryWork (BinaryFraction e.width) :=
  match e with
  | .wire _ a => ⟨a,0⟩
  | .constant n => ⟨binaryNaturalLiteral (unsignedBits n) n,0⟩
  | .power a j =>
    let x := a.execute
    let p := binaryFractionPower x.value j
    ⟨p.value,x.gates+p.gates⟩
  | .apply op a b =>
    let x := a.execute
    let y := b.execute
    let p := op.executeWide (binaryPadFraction (Nat.le_add_right a.width b.width) x.value)
      (binaryPadFraction (Nat.le_add_left b.width a.width) y.value)
    ⟨p.value,x.gates+y.gates+p.gates⟩

attribute [local irreducible] binaryFractionPower RationalOp.executeWide

/-- Every finite formula has its exact rational value and an explicit binary gate bound. -/
theorem execute_spec (e : BinaryScalarFormula) (h : e.Valid) :
    e.execute.value.interpret = e.rationalValue ∧ e.execute.value.Valid ∧
      e.execute.gates ≤ e.gateBound := by
  induction e with
  | wire _ a => exact ⟨rfl,h,le_rfl⟩
  | constant n =>
    obtain ⟨hd,hv⟩ := binaryNaturalLiteral_spec (Nat.succ_pos _) (unsignedBits_spec n)
    exact ⟨hv,hd,le_rfl⟩
  | power a j ih =>
    obtain ⟨ha,had,hag⟩ := ih h
    obtain ⟨hp,hpd,hpg⟩ := binaryFractionPower_spec a.execute.value j had
    exact ⟨hp.trans (congrArg (· ^ j) ha),hpd, Nat.add_le_add hag hpg.le⟩
  | apply op a b iha ihb =>
    obtain ⟨ha,had,hag⟩ := iha h.1
    obtain ⟨hb,hbd,hbg⟩ := ihb h.2
    let x := binaryPadFraction (Nat.le_add_right a.width b.width) a.execute.value
    let y := binaryPadFraction (Nat.le_add_left b.width a.width) b.execute.value
    obtain ⟨hx,hxd⟩ := binaryPadFraction_spec (Nat.le_add_right a.width b.width) a.execute.value
    obtain ⟨hy,hyd⟩ := binaryPadFraction_spec (Nat.le_add_left b.width a.width) b.execute.value
    obtain ⟨hp,hpd,hpg⟩ := op.executeWide_spec x y (hxd.mpr had) (hyd.mpr hbd)
    refine ⟨hp.trans ?_,hpd,Nat.add_le_add (Nat.add_le_add hag hbg) hpg⟩
    exact congrArg₂ op.eval (hx.trans ha) (hy.trans hb)

def naturalWire (b : ℕ) (x : BinaryWord b) : BinaryScalarFormula :=
  .wire (b+1) ⟨false,binaryWiden b x 1,binaryEncode (b+1) 1⟩

private theorem literalDenominator (b : ℕ) : binaryValue (b+1) (binaryEncode (b+1) 1) = 1 :=
  binaryEncode_value _ _ (one_lt_pow₀ (by decide) (Nat.succ_ne_zero b))

@[simp] theorem naturalWire_value (b : ℕ) (x : BinaryWord b) :
    (naturalWire b x).rationalValue = (binaryValue b x : ℚ) := by
  simp [naturalWire,rationalValue,BinaryFraction.interpret,literalDenominator]

@[simp] theorem naturalWire_valid (b : ℕ) (x : BinaryWord b) : (naturalWire b x).Valid := by
  simp [naturalWire,Valid,BinaryFraction.Valid,literalDenominator]

end BinaryScalarFormula

end LeanPapers.LowRankCuts
