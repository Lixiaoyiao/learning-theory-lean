import LeanPapers.LowRankCuts.BinaryRegisterOps

/-! Replay of checked straight-line traces over signed-fraction registers. -/

namespace LeanPapers.LowRankCuts

inductive RationalCell where
  | scalar (x : ℚ)
  | flag (truth : Bool)

inductive BinaryCell (n : ℕ) where
  | scalar (x : BinaryFraction n)
  | flag (truth : Bool)

def BinaryCell.erase {n : ℕ} : BinaryCell n → RationalCell
  | .scalar x => .scalar x.interpret
  | .flag b => .flag b

def BinaryCell.Valid {n : ℕ} : BinaryCell n → Prop
  | .scalar x => x.Valid
  | .flag _ => True

def RationalCell.Fits (n : ℕ) : RationalCell → Prop
  | .scalar x => RationalWordFits n x
  | .flag _ => True

inductive RegisterInstruction (n : ℕ) where
  | load (x : BinaryFraction n)
  | arithmetic (op : RationalOp) (i j : ℕ)
  | less (i j : ℕ)
  | negate (i : ℕ)
  | select (cond i j : ℕ)

def readBinaryScalar {n : ℕ} (regs : List (BinaryCell n)) (i : ℕ) : Option (BinaryFraction n) := do
  match ← regs[i]? with
  | .scalar a => some a
  | .flag _ => none

def readRationalScalar (regs : List RationalCell) (i : ℕ) : Option ℚ := do
  match ← regs[i]? with
  | .scalar a => some a
  | .flag _ => none

def readBinaryFlag {n : ℕ} (regs : List (BinaryCell n)) (i : ℕ) : Option Bool := do
  match ← regs[i]? with
  | .scalar _ => none
  | .flag b => some b

def readRationalFlag (regs : List RationalCell) (i : ℕ) : Option Bool := do
  match ← regs[i]? with
  | .scalar _ => none
  | .flag b => some b

theorem readRationalScalar_erase {n : ℕ} (regs : List (BinaryCell n)) (i : ℕ) :
    readRationalScalar (regs.map BinaryCell.erase) i = (readBinaryScalar regs i).map BinaryFraction.interpret := by
  simp only [readRationalScalar, readBinaryScalar, List.getElem?_map]
  cases h : regs[i]? with
  | none => rfl
  | some b => cases b <;> rfl

theorem readRationalFlag_erase {n : ℕ} (regs : List (BinaryCell n)) (i : ℕ) :
    readRationalFlag (regs.map BinaryCell.erase) i = readBinaryFlag regs i := by
  simp only [readRationalFlag, readBinaryFlag, List.getElem?_map]
  cases h : regs[i]? with
  | none => rfl
  | some b => cases b <;> rfl

theorem readBinaryScalar_valid {n : ℕ} (regs : List (BinaryCell n))
    (hvalid : ∀ a ∈ regs, a.Valid) (i : ℕ) (a : BinaryFraction n) (h : readBinaryScalar regs i = some a) :
    a.Valid := by
  unfold readBinaryScalar at h
  cases he : regs[i]? with
  | none => simp [he] at h
  | some b =>
    cases b with
    | flag c => simp [he] at h
    | scalar q =>
      simp only [he] at h
      have hq : q = a := Option.some.inj h
      subst q
      exact hvalid _ (List.mem_of_getElem? he)

instance {n : ℕ} (x : BinaryFraction n) : Decidable x.Valid :=
  inferInstanceAs (Decidable (0 < binaryValue n x.denominator))

def rationalRegisterStep {n : ℕ} (instr : RegisterInstruction n) (regs : List RationalCell) :
    Option RationalCell :=
  match instr with
  | .load x => if x.Valid then some (.scalar x.interpret) else none
  | .arithmetic op i j => do
    let a ← readRationalScalar regs i
    let b ← readRationalScalar regs j
    pure (.scalar (op.eval a b))
  | .less i j => do
    let a ← readRationalScalar regs i
    let b ← readRationalScalar regs j
    pure (.flag (decide (a < b)))
  | .negate i => (readRationalScalar regs i).map fun a => .scalar (-a)
  | .select cond i j => do
    let b ← readRationalFlag regs cond
    regs[if b then i else j]?

def binaryRegisterStep {n : ℕ} (instr : RegisterInstruction n) (regs : List (BinaryCell n)) :
    BinaryWork (Option (BinaryCell n)) :=
  match instr with
  | .load x =>
    let z := binaryZeroTest n x.denominator
    ⟨if z.value then none else some (.scalar x), z.gates⟩
  | .arithmetic op i j =>
    match readBinaryScalar regs i, readBinaryScalar regs j with
    | some a, some b =>
      let work := op.execute a b
      ⟨work.value.map BinaryCell.scalar, work.gates⟩
    | _, _ => ⟨none, 0⟩
  | .less i j =>
    match readBinaryScalar regs i, readBinaryScalar regs j with
    | some a, some b =>
      let work := binaryFractionLt a b
      ⟨some (.flag work.value), work.gates⟩
    | _, _ => ⟨none, 0⟩
  | .negate i => ⟨(readBinaryScalar regs i).map fun a => .scalar a.negate, 1⟩
  | .select cond i j => ⟨(readBinaryFlag regs cond).bind (fun b => regs[if b then i else j]?), 0⟩

def registerInstructionGateBound (n : ℕ) : ℕ :=
  registerOperationGateBound n + (18 * fractionWidth n * n + 29 * fractionWidth n + 9) + 2 * n + 1

theorem binaryRegisterStep_complete {n : ℕ} (instr : RegisterInstruction n) (regs : List (BinaryCell n))
    (hvalid : ∀ a ∈ regs, a.Valid) (v : RationalCell)
    (h : rationalRegisterStep instr (regs.map BinaryCell.erase) = some v) (hfit : v.Fits n) :
    ∃ next, (binaryRegisterStep instr regs).value = some next ∧ next.Valid ∧ next.erase = v ∧
      (binaryRegisterStep instr regs).gates ≤ registerInstructionGateBound n := by
  cases instr with
  | load x =>
    by_cases hx : x.Valid
    · have hv : RationalCell.scalar x.interpret = v := Option.some.inj (by
        simpa only [rationalRegisterStep, if_pos hx] using h)
      obtain ⟨hz, hg⟩ := binaryZeroTest_spec n x.denominator
      have he : (binaryZeroTest n x.denominator).value = false :=
        Bool.eq_false_of_not_eq_true (fun ht => (Nat.ne_of_gt hx) (hz.mp ht))
      refine ⟨.scalar x, ?_, hx, hv, ?_⟩
      · simp only [binaryRegisterStep, he, Bool.false_eq_true, if_false]
      · change (binaryZeroTest n x.denominator).gates ≤ _
        rw [hg, registerInstructionGateBound]
        omega
    · simp [rationalRegisterStep, hx] at h
  | arithmetic op i j =>
    simp only [rationalRegisterStep, readRationalScalar_erase] at h
    cases ha : readBinaryScalar regs i with
    | none => simp [ha] at h
    | some a =>
      cases hb : readBinaryScalar regs j with
      | none => simp [ha, hb] at h
      | some b =>
        have hv : RationalCell.scalar (op.eval a.interpret b.interpret) = v := Option.some.inj (by
          simpa only [ha, hb, Option.map_some, Option.bind_some, Option.pure_def] using h)
        have hfc : RationalWordFits n (op.eval a.interpret b.interpret) := by
          change (RationalCell.scalar (op.eval a.interpret b.interpret)).Fits n
          rw [hv]
          exact hfit
        obtain ⟨c, hc, hp, hm, hcost⟩ := op.execute_spec a b (readBinaryScalar_valid regs hvalid i a ha)
          (readBinaryScalar_valid regs hvalid j b hb) hfc
        refine ⟨.scalar c, ?_, hp, ?_, ?_⟩
        · simp only [binaryRegisterStep, ha, hb, hc, Option.map_some]
        · exact (congrArg RationalCell.scalar hm).trans hv
        · change (binaryRegisterStep (RegisterInstruction.arithmetic op i j) regs).gates ≤ _
          simp only [binaryRegisterStep, ha, hb]
          exact hcost.trans (by unfold registerInstructionGateBound; omega)
  | less i j =>
    simp only [rationalRegisterStep, readRationalScalar_erase] at h
    cases ha : readBinaryScalar regs i with
    | none => simp [ha] at h
    | some a =>
      cases hb : readBinaryScalar regs j with
      | none => simp [ha, hb] at h
      | some b =>
        have hv : RationalCell.flag (decide (a.interpret < b.interpret)) = v := Option.some.inj (by
          simpa only [ha, hb, Option.map_some, Option.bind_some, Option.pure_def] using h)
        obtain ⟨he, hg⟩ := binaryFractionLt_spec a b (readBinaryScalar_valid regs hvalid i a ha)
          (readBinaryScalar_valid regs hvalid j b hb)
        have he' : (binaryFractionLt a b).value = decide (a.interpret < b.interpret) :=
          Bool.eq_iff_iff.mpr (he.trans decide_eq_true_iff.symm)
        refine ⟨.flag (binaryFractionLt a b).value, ?_, trivial, ?_, ?_⟩
        · simp only [binaryRegisterStep, ha, hb]
        · exact (congrArg RationalCell.flag he').trans hv
        · simp only [binaryRegisterStep, ha, hb, hg, registerInstructionGateBound]
          omega
  | negate i =>
    simp only [rationalRegisterStep, readRationalScalar_erase] at h
    cases ha : readBinaryScalar regs i with
    | none => simp [ha] at h
    | some a =>
      have hv : RationalCell.scalar (-a.interpret) = v := Option.some.inj (by simpa only [ha, Option.map_some] using h)
      refine ⟨.scalar a.negate, ?_, readBinaryScalar_valid regs hvalid i a ha, ?_, ?_⟩
      · simp only [binaryRegisterStep, ha, Option.map_some]
      · exact (congrArg RationalCell.scalar a.negate_value).trans hv
      · change (1 : ℕ) ≤ _
        unfold registerInstructionGateBound
        omega
  | select cond i j =>
    simp only [rationalRegisterStep, readRationalFlag_erase] at h
    cases hc : readBinaryFlag regs cond with
    | none => simp [hc] at h
    | some b =>
      let k := if b then i else j
      have hh : (regs[k]?).map BinaryCell.erase = some v := by
        simpa only [hc, Option.bind_some, List.getElem?_map, k] using h
      cases he : regs[k]? with
      | none => simp [he] at hh
      | some val =>
        have hv : val.erase = v := Option.some.inj (by simpa only [he, Option.map_some] using hh)
        refine ⟨val, ?_, hvalid val (List.mem_of_getElem? he), hv, Nat.zero_le _⟩
        simpa only [binaryRegisterStep, hc, Option.bind_some, k] using he

def rationalReplay {n : ℕ} : List (RegisterInstruction n) → List RationalCell → Option (List RationalCell)
  | [], regs => some regs
  | op :: tail, regs => do
    let v ← rationalRegisterStep op regs
    rationalReplay tail (v :: regs)

def traceFits {n : ℕ} : List (RegisterInstruction n) → List RationalCell → Prop
  | [], _ => True
  | op :: tail, regs =>
    ∃ v, rationalRegisterStep op regs = some v ∧ v.Fits n ∧ traceFits tail (v :: regs)

def binaryReplay {n : ℕ} : List (RegisterInstruction n) → List (BinaryCell n) →
    BinaryWork (Option (List (BinaryCell n)))
  | [], regs => ⟨some regs, 0⟩
  | op :: tail, regs =>
    let step := binaryRegisterStep op regs
    match step.value with
    | none => ⟨none, step.gates⟩
    | some x =>
      let rest := binaryReplay tail (x :: regs)
      ⟨rest.value, step.gates + rest.gates⟩

/-- Every well-typed, width-bounded reference trace has an exact binary replay
with an explicit Boolean-gate bound. Register access and input transport are
the data interface of this gate model. -/
theorem binaryReplay_complete {n : ℕ} (ops : List (RegisterInstruction n)) (regs : List (BinaryCell n))
    (hvalid : ∀ a ∈ regs, a.Valid) (hfits : traceFits ops (regs.map BinaryCell.erase)) :
    ∃ out, (binaryReplay ops regs).value = some out ∧
      rationalReplay ops (regs.map BinaryCell.erase) = some (out.map BinaryCell.erase) ∧
      (∀ a ∈ out, a.Valid) ∧ (binaryReplay ops regs).gates ≤ ops.length * registerInstructionGateBound n := by
  induction ops generalizing regs with
  | nil => exact ⟨regs, rfl, rfl, hvalid, by simp [binaryReplay]⟩
  | cons op tail ih =>
    rcases hfits with ⟨v, he, hf, ht⟩
    obtain ⟨next, hn, hl, hv, hg⟩ := binaryRegisterStep_complete op regs hvalid v he hf
    have hnew : ∀ a ∈ next :: regs, a.Valid := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hm
      · exact hl
      · exact hvalid a hm
    have hrest : traceFits tail ((next :: regs).map BinaryCell.erase) := by simpa only [List.map_cons, hv] using ht
    obtain ⟨out, ha, hb, hc, hd⟩ := ih (next :: regs) hnew hrest
    refine ⟨out, ?_, ?_, hc, ?_⟩
    · simp only [binaryReplay, hn, ha]
    · simpa only [rationalReplay, he, Option.bind_some, List.map_cons, hv] using hb
    · simp only [binaryReplay, hn, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add hg hd).trans_eq (Nat.add_comm _ _)

end LeanPapers.LowRankCuts
