import LeanPapers.LowRankCuts.SerialCheckedScalarScratch
import LeanPapers.LowRankCuts.BinarySampleTrace

/-! Checked scalar scratch in an actual sequential register trace. -/

namespace LeanPapers.LowRankCuts

private def scratchReadScalar (w i : ℕ) (tape : List Bool) : SerialAccess (Option (BinaryFraction w)) :=
  let r := serialReadRegister w i tape
  ⟨r.value.bind (fun c => match c with | .scalar a => some a | .flag _ => none),r.scanned⟩

private theorem scratchReadScalar_spec {w : ℕ} (i : ℕ) (regs : List (BinaryCell w)) :
    let out := scratchReadScalar w i (encodeRegisterStore regs)
    out.value = readBinaryScalar regs i ∧ out.scanned ≤ (encodeRegisterStore regs).length := by
  obtain ⟨hv,hr⟩ := serialReadRegister_spec i regs
  refine ⟨?_,hr⟩
  simp only [scratchReadScalar,readBinaryScalar,hv]
  cases regs[i]? <;> rfl

private structure ScratchRegisterStepWork (w : ℕ) where
  arithmetic : BinaryWork (Option (BinaryCell w))
  readBits : ℕ
  scratchBits : ℕ

def serialRegisterScratchArena (w : ℕ) : ℕ :=
  4*registerCellWidth w+max (serialRegisterInstructionScratchBits w) (serialFractionComparisonPeakBits w)

private def scratchRegisterStep {w : ℕ} (op : RegisterInstruction w) (tape : List Bool) : ScratchRegisterStepWork w :=
  match op with
  | .load x =>
    let z := serialWordZeroTest w x.denominator
    ⟨⟨if z.arithmetic.value then none else some (.scalar x),z.arithmetic.gates⟩,0,
      registerCellWidth w+z.peakBits⟩
  | .arithmetic op i j =>
    let a := scratchReadScalar w i tape
    let b := scratchReadScalar w j tape
    let read := a.scanned+b.scanned
    let held := 4*registerCellWidth w
    match a.value,b.value with
    | some x,some y =>
      let out := serialRationalExecute op x y
      ⟨⟨out.arithmetic.value.map BinaryCell.scalar,out.arithmetic.gates⟩,read,held+out.peakBits⟩
    | _,_ => ⟨⟨none,0⟩,read,held⟩
  | .less i j =>
    let a := scratchReadScalar w i tape
    let b := scratchReadScalar w j tape
    let read := a.scanned+b.scanned
    let held := 4*registerCellWidth w
    match a.value,b.value with
    | some x,some y =>
      let out := serialFractionLt x y
      ⟨⟨some (.flag out.arithmetic.value),out.arithmetic.gates⟩,read,held+out.peakBits⟩
    | _,_ => ⟨⟨none,0⟩,read,held⟩
  | .negate i =>
    let r := serialRegisterStep (.negate i) tape
    ⟨r.arithmetic,r.readBits,4*registerCellWidth w⟩
  | .select c i j =>
    let r := serialRegisterStep (.select c i j) tape
    ⟨r.arithmetic,r.readBits,4*registerCellWidth w⟩

private theorem scratchRegisterStep_spec {w : ℕ} (op : RegisterInstruction w) (regs : List (BinaryCell w)) :
    let out := scratchRegisterStep op (encodeRegisterStore regs)
    out.arithmetic = binaryRegisterStep op regs ∧ out.readBits ≤ 2*(encodeRegisterStore regs).length ∧
      out.scratchBits ≤ serialRegisterScratchArena w := by
  let tape := encodeRegisterStore regs
  have hArena (b : ℕ) (h : b ≤ max (serialRegisterInstructionScratchBits w) (serialFractionComparisonPeakBits w)) :
      4*registerCellWidth w+b ≤ serialRegisterScratchArena w := Nat.add_le_add_left h _
  have hSmall : 4*registerCellWidth w ≤ serialRegisterScratchArena w := Nat.le_add_right _ _
  have hr (i j : ℕ) : (scratchReadScalar w i tape).scanned+(scratchReadScalar w j tape).scanned ≤ 2*tape.length := by
    have hi := (scratchReadScalar_spec i regs).2
    have hj := (scratchReadScalar_spec j regs).2
    change (scratchReadScalar w i tape).scanned ≤ tape.length at hi
    change (scratchReadScalar w j tape).scanned ≤ tape.length at hj
    omega
  cases op with
  | load x =>
    obtain ⟨hz,hzp⟩ := serialWordZeroTest_spec w x.denominator
    simp only [scratchRegisterStep,binaryRegisterStep,hz,true_and,Nat.zero_le]
    exact (Nat.add_le_add_left hzp _).trans ((show registerCellWidth w+(2*w+3) ≤
      4*registerCellWidth w by unfold registerCellWidth; omega).trans hSmall)
  | arithmetic op i j =>
    have hi := (scratchReadScalar_spec i regs).1
    have hj := (scratchReadScalar_spec j regs).1
    simp only [scratchRegisterStep,binaryRegisterStep,hi,hj]
    cases hA : readBinaryScalar regs i <;> cases hB : readBinaryScalar regs j
    · exact ⟨rfl,hr i j,hSmall⟩
    · exact ⟨rfl,hr i j,hSmall⟩
    · exact ⟨rfl,hr i j,hSmall⟩
    · rename_i x y
      obtain ⟨he,hb⟩ := serialRationalExecute_spec op x y
      exact ⟨by simp only [he],hr i j,hArena _ (hb.trans (le_max_left _ _))⟩
  | less i j =>
    have hi := (scratchReadScalar_spec i regs).1
    have hj := (scratchReadScalar_spec j regs).1
    simp only [scratchRegisterStep,binaryRegisterStep,hi,hj]
    cases hA : readBinaryScalar regs i <;> cases hB : readBinaryScalar regs j
    · exact ⟨rfl,hr i j,hSmall⟩
    · exact ⟨rfl,hr i j,hSmall⟩
    · exact ⟨rfl,hr i j,hSmall⟩
    · rename_i x y
      obtain ⟨he,hb⟩ := serialFractionLt_spec x y
      exact ⟨by simp only [he],hr i j,hArena _ (hb.trans (le_max_right _ _))⟩
  | negate i =>
    obtain ⟨hv,hr⟩ := serialRegisterStep_spec (.negate i) regs
    exact ⟨hv,hr,hSmall⟩
  | select c i j =>
    obtain ⟨hv,hr⟩ := serialRegisterStep_spec (.select c i j) regs
    exact ⟨hv,hr,hSmall⟩

/-- Execute the register tape while including one live instruction's
decoded words and Boolean arithmetic arena in the peak. -/
def serialScratchRegisterReplay {w : ℕ} :
    List (RegisterInstruction w) → List Bool → SerialRegisterReplayWork
  | [],tape => ⟨some tape,0,0,0,tape.length⟩
  | op::tail,tape =>
    let step := scratchRegisterStep op tape
    let here := tape.length+step.scratchBits
    match step.arithmetic.value with
    | none => ⟨none,step.arithmetic.gates,step.readBits,0,here⟩
    | some c =>
      let record := encodeRegisterCell c
      let next := serialScratchRegisterReplay tail (record++tape)
      ⟨next.tape,step.arithmetic.gates+next.arithmeticGates,step.readBits+next.readBits,
        record.length+next.writtenBits,max here next.peakRegisterBits⟩

theorem serialScratchRegisterReplay_spec {w : ℕ} (ops : List (RegisterInstruction w))
    (regs : List (BinaryCell w)) :
    let out := serialScratchRegisterReplay ops (encodeRegisterStore regs)
    let cap := (regs.length+ops.length)*registerCellWidth w
    out.tape = (binaryReplay ops regs).value.map encodeRegisterStore ∧
      out.arithmeticGates = (binaryReplay ops regs).gates ∧ out.readBits ≤ (2*ops.length)*cap ∧
      out.writtenBits ≤ ops.length*registerCellWidth w ∧
      out.peakRegisterBits ≤ cap+serialRegisterScratchArena w := by
  induction ops generalizing regs with
  | nil => simp [serialScratchRegisterReplay,binaryReplay]
  | cons op tail ih =>
    let tape := encodeRegisterStore regs
    let cap := (regs.length+(op::tail).length)*registerCellWidth w
    let step := scratchRegisterStep op tape
    have hCap : tape.length ≤ cap := by
      simp only [tape,cap,encodeRegisterStore_length,List.length_cons]
      gcongr
      omega
    have hLen : ((regs.length+1)+tail.length)*registerCellWidth w = cap := by
      simp only [cap,List.length_cons]
      ring
    obtain ⟨hStep,hRead,hScratch⟩ := scratchRegisterStep_spec op regs
    change step.arithmetic = binaryRegisterStep op regs at hStep
    change step.readBits ≤ 2*tape.length at hRead
    change step.scratchBits ≤ serialRegisterScratchArena w at hScratch
    have hRead' := hRead.trans (Nat.mul_le_mul_left 2 hCap)
    have hHere := Nat.add_le_add hCap hScratch
    change (serialScratchRegisterReplay (op::tail) tape).tape =
        (binaryReplay (op::tail) regs).value.map encodeRegisterStore ∧
      (serialScratchRegisterReplay (op::tail) tape).arithmeticGates = (binaryReplay (op::tail) regs).gates ∧
      (serialScratchRegisterReplay (op::tail) tape).readBits ≤ (2*(op::tail).length)*cap ∧
      (serialScratchRegisterReplay (op::tail) tape).writtenBits ≤ (op::tail).length*registerCellWidth w ∧
      (serialScratchRegisterReplay (op::tail) tape).peakRegisterBits ≤ cap+serialRegisterScratchArena w
    cases h : (binaryRegisterStep op regs).value with
    | none =>
      have hc : 2*cap ≤ (2*(op::tail).length)*cap := Nat.mul_le_mul_right _ (by simp)
      simpa only [serialScratchRegisterReplay,show scratchRegisterStep op tape = step from rfl,hStep,h,binaryReplay,
        Option.map_none,true_and,Nat.zero_le] using And.intro (hRead'.trans hc) hHere
    | some c =>
      have hv : encodeRegisterCell c ++ tape = encodeRegisterStore (c::regs) := rfl
      simp only [serialScratchRegisterReplay,show scratchRegisterStep op tape = step from rfl,hStep,h,binaryReplay,hv]
      obtain ⟨ht,hg,hr,hw,hp⟩ := ih (c::regs)
      simp only [List.length_cons,hLen] at hr hp
      refine ⟨ht,congrArg (fun x => (binaryRegisterStep op regs).gates+x) hg,?_,?_,max_le hHere hp⟩
      · exact (Nat.add_le_add hRead' hr).trans_eq (by simp only [List.length_cons]; ring)
      · rw [encodeRegisterCell_length]
        exact (Nat.add_le_add_left hw _).trans_eq (by simp only [List.length_cons]; ring)

/-- In particular, the validation block's mean trace can be executed with
one scratch arena in addition to its known register-cell count. -/
theorem serialScratchSampleMeanTrace_spec {Ω : Type*} (w : ℕ) (f : Ω → BinaryFraction w)
    (m : ℕ) (z : Samples Ω m) :
    let trace := sampleMeanTrace w f m z
    let out := serialScratchRegisterReplay trace []
    out.tape = (binaryReplay trace []).value.map encodeRegisterStore ∧
      out.arithmeticGates = (binaryReplay trace []).gates ∧
      out.peakRegisterBits ≤ (2*m+3)*registerCellWidth w+serialRegisterScratchArena w := by
  obtain ⟨ht,hg,_,_,hp⟩ := serialScratchRegisterReplay_spec (sampleMeanTrace w f m z) []
  exact ⟨ht,hg,by simpa only [List.length_nil,zero_add,sampleMeanTrace_length] using hp⟩

private theorem scratchRegisterStep_matches {w : ℕ} (op : RegisterInstruction w) (tape : List Bool) :
    let out := scratchRegisterStep op tape
    let old := serialRegisterStep op tape
    out.arithmetic = old.arithmetic ∧ out.readBits = old.readBits ∧ out.scratchBits ≤ serialRegisterScratchArena w := by
  have hArena (b : ℕ) (h : b ≤ max (serialRegisterInstructionScratchBits w) (serialFractionComparisonPeakBits w)) :
      4*registerCellWidth w+b ≤ serialRegisterScratchArena w := Nat.add_le_add_left h _
  have hSmall : 4*registerCellWidth w ≤ serialRegisterScratchArena w := Nat.le_add_right _ _
  cases op with
  | load x =>
    obtain ⟨hz,hzp⟩ := serialWordZeroTest_spec w x.denominator
    simp only [scratchRegisterStep,serialRegisterStep,binaryRegisterStep,hz,true_and]
    exact (Nat.add_le_add_left hzp _).trans ((show registerCellWidth w+(2*w+3) ≤
      4*registerCellWidth w by unfold registerCellWidth; omega).trans hSmall)
  | arithmetic op i j =>
    let x := scratchReadScalar w i tape
    let y := scratchReadScalar w j tape
    let n := fun (a b : BinaryFraction w) => serialRationalExecute op a b
    have hNew : scratchRegisterStep (.arithmetic op i j) tape =
      (match x.value,y.value with
      | some a,some b => ⟨⟨(n a b).arithmetic.value.map BinaryCell.scalar,(n a b).arithmetic.gates⟩,
        x.scanned+y.scanned,4*registerCellWidth w+(n a b).peakBits⟩
      | _,_ => ⟨⟨none,0⟩,x.scanned+y.scanned,4*registerCellWidth w⟩) := rfl
    have hOld : serialRegisterStep (.arithmetic op i j) tape =
      ⟨(match x.value,y.value with
        | some a,some b => ⟨(op.execute a b).value.map BinaryCell.scalar,(op.execute a b).gates⟩
        | _,_ => ⟨none,0⟩),x.scanned+y.scanned⟩ := rfl
    simp only [hNew,hOld]
    cases x.value <;> cases y.value
    · exact ⟨rfl,rfl,hSmall⟩
    · exact ⟨rfl,rfl,hSmall⟩
    · exact ⟨rfl,rfl,hSmall⟩
    · rename_i a b
      obtain ⟨he,hb⟩ := serialRationalExecute_spec op a b
      exact ⟨by simp only [n,he],rfl,hArena _ (hb.trans (le_max_left _ _))⟩
  | less i j =>
    let x := scratchReadScalar w i tape
    let y := scratchReadScalar w j tape
    have hNew : scratchRegisterStep (.less i j) tape =
      (match x.value,y.value with
      | some a,some b => ⟨⟨some (.flag (serialFractionLt a b).arithmetic.value),
        (serialFractionLt a b).arithmetic.gates⟩,x.scanned+y.scanned,4*registerCellWidth w+(serialFractionLt a b).peakBits⟩
      | _,_ => ⟨⟨none,0⟩,x.scanned+y.scanned,4*registerCellWidth w⟩) := rfl
    have hOld : serialRegisterStep (.less i j) tape =
      ⟨(match x.value,y.value with
        | some a,some b => ⟨some (.flag (binaryFractionLt a b).value),(binaryFractionLt a b).gates⟩
        | _,_ => ⟨none,0⟩),x.scanned+y.scanned⟩ := rfl
    simp only [hNew,hOld]
    cases x.value <;> cases y.value
    · exact ⟨rfl,rfl,hSmall⟩
    · exact ⟨rfl,rfl,hSmall⟩
    · exact ⟨rfl,rfl,hSmall⟩
    · rename_i a b
      obtain ⟨he,hb⟩ := serialFractionLt_spec a b
      exact ⟨by simp only [he],rfl,hArena _ (hb.trans (le_max_right _ _))⟩
  | negate _ => exact ⟨rfl,rfl,hSmall⟩
  | select _ _ _ => exact ⟨rfl,rfl,hSmall⟩

/-- Scratch replay preserves even the exact register scan and write counts.
Its peak adds at most one reusable arena to the reference register store. -/
theorem serialScratchRegisterReplay_matches {w : ℕ} (ops : List (RegisterInstruction w)) (tape : List Bool) :
    let out := serialScratchRegisterReplay ops tape
    let old := serialRegisterReplay ops tape
    out.tape = old.tape ∧ out.arithmeticGates = old.arithmeticGates ∧ out.readBits = old.readBits ∧
      out.writtenBits = old.writtenBits ∧ out.peakRegisterBits ≤ old.peakRegisterBits+serialRegisterScratchArena w := by
  induction ops generalizing tape with
  | nil => simp [serialScratchRegisterReplay,serialRegisterReplay]
  | cons op tail ih =>
    obtain ⟨hv,hr,hp⟩ := scratchRegisterStep_matches op tape
    change (scratchRegisterStep op tape).arithmetic = _ at hv
    change (scratchRegisterStep op tape).readBits = _ at hr
    change (scratchRegisterStep op tape).scratchBits ≤ _ at hp
    simp only [serialScratchRegisterReplay,serialRegisterReplay,hv,hr]
    cases h : (serialRegisterStep op tape).arithmetic.value with
    | none => exact ⟨rfl,rfl,rfl,rfl,Nat.add_le_add_left hp _⟩
    | some c =>
      obtain ⟨hv',hg',hr',hw',hp'⟩ := ih (encodeRegisterCell c ++ tape)
      simp only [hv',hg',hr',hw',true_and]
      exact max_le ((Nat.add_le_add_left hp _).trans (Nat.add_le_add_right (le_max_left _ _) _))
        (hp'.trans (Nat.add_le_add_right (le_max_right _ _) _))

end LeanPapers.LowRankCuts
