import LeanPapers.LowRankCuts.BinaryMachineTrace

/-! Fixed-width register records read directly from a sequential Boolean store.
The counters concern cells inspected and written, and the payload in the
register tape. The arithmetic kernel retains its separate gate counter. -/

namespace LeanPapers.LowRankCuts

structure SerialAccess (A : Type*) where
  value : A
  scanned : ℕ

/-- Inspect up to count cells, leaving the unconsumed suffix. -/
def serialDropBits : ℕ → List Bool → SerialAccess (List Bool)
  | 0, bits => ⟨bits,0⟩
  | _+1, [] => ⟨[],0⟩
  | k+1, _::bits =>
    let rest := serialDropBits k bits
    ⟨rest.value,rest.scanned+1⟩

theorem serialDropBits_append (pre tail : List Bool) :
    serialDropBits pre.length (pre ++ tail) = ⟨tail,pre.length⟩ := by
  induction pre with
  | nil => rfl
  | cons b bs ih => simp only [List.length_cons,List.cons_append,serialDropBits,ih]

@[simp] theorem serialDropBits_nil (k : ℕ) : serialDropBits k [] = ⟨[],0⟩ := by
  cases k <;> rfl

def encodeRegisterWord : (n : ℕ) → BinaryWord n → List Bool
  | 0, _ => []
  | n+1, w => w.1 :: encodeRegisterWord n w.2

@[simp] theorem encodeRegisterWord_length (n : ℕ) (w : BinaryWord n) :
    (encodeRegisterWord n w).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [encodeRegisterWord,List.length_cons,ih]

def serialReadRegisterWord : (n : ℕ) → List Bool → SerialAccess (Option (BinaryWord n × List Bool))
  | 0, bits => ⟨some ((),bits),0⟩
  | _+1, [] => ⟨none,0⟩
  | n+1, b::bits =>
    let out := serialReadRegisterWord n bits
    ⟨out.value.map (fun p => ((b,p.1),p.2)),out.scanned+1⟩

theorem serialReadRegisterWord_encode (n : ℕ) (w : BinaryWord n) (tail : List Bool) :
    serialReadRegisterWord n (encodeRegisterWord n w ++ tail) = ⟨some (w,tail),n⟩ := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    rcases w with ⟨b,w⟩
    simp only [encodeRegisterWord,List.cons_append,serialReadRegisterWord,ih,Option.map_some]

/-- One tag bit, one sign or flag bit, and two n-bit fields. Flags pad the
two fields with zero bits. -/
def registerCellWidth (n : ℕ) : ℕ := n+n+2

def encodeRegisterCell {n : ℕ} : BinaryCell n → List Bool
  | .scalar x => true :: x.negative :: (encodeRegisterWord n x.numerator ++ encodeRegisterWord n x.denominator)
  | .flag b => false :: b :: List.replicate (n+n) false

@[simp] theorem encodeRegisterCell_length {n : ℕ} (c : BinaryCell n) :
    (encodeRegisterCell c).length = registerCellWidth n := by
  cases c <;> simp [encodeRegisterCell,registerCellWidth, Nat.add_assoc]

def serialReadRegisterHead (n : ℕ) : List Bool → SerialAccess (Option (BinaryCell n × List Bool))
  | [] => ⟨none,0⟩
  | [_] => ⟨none,1⟩
  | tag::b::rest =>
    if tag then
      let num := serialReadRegisterWord n rest
      match num.value with
      | none => ⟨none,num.scanned+2⟩
      | some (p,suffix) =>
        let den := serialReadRegisterWord n suffix
        ⟨den.value.map (fun d => (.scalar ⟨b,p,d.1⟩,d.2)),num.scanned+den.scanned+2⟩
    else
      let out := serialDropBits (n+n) rest
      ⟨if out.scanned = n+n then some (.flag b,out.value) else none,out.scanned+2⟩

theorem serialReadRegisterHead_encode {n : ℕ} (c : BinaryCell n) (tail : List Bool) :
    serialReadRegisterHead n (encodeRegisterCell c ++ tail) =
      ⟨some (c,tail),registerCellWidth n⟩ := by
  cases c with
  | scalar x =>
    cases x
    simp only [encodeRegisterCell,List.cons_append,List.append_assoc,serialReadRegisterHead,
      if_true,serialReadRegisterWord_encode,Option.map_some,registerCellWidth]
  | flag b =>
    have h := serialDropBits_append (List.replicate (n+n) false) tail
    rw [List.length_replicate] at h
    simp only [encodeRegisterCell,List.cons_append,serialReadRegisterHead,Bool.false_eq_true,if_false,
      h,if_true,registerCellWidth]

def encodeRegisterStore {n : ℕ} (regs : List (BinaryCell n)) : List Bool :=
  regs.flatMap encodeRegisterCell

@[simp] theorem encodeRegisterStore_length {n : ℕ} (regs : List (BinaryCell n)) :
    (encodeRegisterStore regs).length = regs.length * registerCellWidth n := by
  induction regs with
  | nil => simp [encodeRegisterStore]
  | cons r rs ih =>
    change (encodeRegisterCell r ++ encodeRegisterStore rs).length = _
    rw [List.length_append,encodeRegisterCell_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- Scan whole records from the start, then decode the addressed cell. A
short prefix or missing record yields none without reading outside the tape. -/
def serialReadRegister (n : ℕ) : ℕ → List Bool → SerialAccess (Option (BinaryCell n))
  | 0, tape =>
    let head := serialReadRegisterHead n tape
    ⟨head.value.map Prod.fst,head.scanned⟩
  | i+1, tape =>
    let skip := serialDropBits (registerCellWidth n) tape
    if skip.scanned = registerCellWidth n then
      let out := serialReadRegister n i skip.value
      ⟨out.value,skip.scanned+out.scanned⟩
    else ⟨none,skip.scanned⟩

theorem serialReadRegister_spec {n : ℕ} (i : ℕ) (regs : List (BinaryCell n)) :
    (serialReadRegister n i (encodeRegisterStore regs)).value = regs[i]? ∧
    (serialReadRegister n i (encodeRegisterStore regs)).scanned ≤ (encodeRegisterStore regs).length := by
  induction i generalizing regs with
  | zero =>
    cases regs with
    | nil => simp [encodeRegisterStore,serialReadRegister,serialReadRegisterHead]
    | cons a rest =>
      rw [show serialReadRegister n 0 (encodeRegisterStore (a::rest)) =
          ⟨some a,registerCellWidth n⟩ from by
        change serialReadRegister n 0 (encodeRegisterCell a ++ encodeRegisterStore rest) = _
        simp only [serialReadRegister,serialReadRegisterHead_encode,Option.map_some]]
      have hpos : registerCellWidth n ≤ (rest.length+1)*registerCellWidth n := by
        rw [Nat.succ_mul]
        omega
      simpa only [List.getElem?_cons_zero,encodeRegisterStore_length,List.length_cons,true_and] using hpos
  | succ i ih =>
    cases regs with
    | nil =>
      have h : registerCellWidth n ≠ 0 := by unfold registerCellWidth; omega
      simp [encodeRegisterStore,serialReadRegister,Ne.symm h]
    | cons a rest =>
      have h := serialDropBits_append (encodeRegisterCell a) (encodeRegisterStore rest)
      rw [encodeRegisterCell_length] at h
      have he : serialReadRegister n (i+1) (encodeRegisterStore (a::rest)) =
          ⟨(serialReadRegister n i (encodeRegisterStore rest)).value,
            registerCellWidth n+(serialReadRegister n i (encodeRegisterStore rest)).scanned⟩ := by
        change serialReadRegister n (i+1) (encodeRegisterCell a ++ encodeRegisterStore rest) = _
        simp only [serialReadRegister,h,if_true]
      obtain ⟨hv,hr⟩ := ih rest
      rw [he,List.getElem?_cons_succ]
      refine ⟨hv,?_⟩
      rw [encodeRegisterStore_length,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add_right (by simpa only [encodeRegisterStore_length] using hr) _
 
private def serialReadScalar (n i : ℕ) (tape : List Bool) : SerialAccess (Option (BinaryFraction n)) :=
  let raw := serialReadRegister n i tape
  ⟨raw.value.bind (fun c => match c with | .scalar v => some v | .flag _ => none),raw.scanned⟩

private def serialReadFlag (n i : ℕ) (tape : List Bool) : SerialAccess (Option Bool) :=
  let raw := serialReadRegister n i tape
  ⟨raw.value.bind (fun c => match c with | .scalar _ => none | .flag v => some v),raw.scanned⟩

structure SerialRegisterStepWork (n : ℕ) where
  arithmetic : BinaryWork (Option (BinaryCell n))
  readBits : ℕ

/-- The same instruction semantics, with each operand fetched from serialized
storage by the checked scanner. The arithmetic kernel is unchanged. -/
def serialRegisterStep {n : ℕ} (instr : RegisterInstruction n) (tape : List Bool) :
    SerialRegisterStepWork n :=
  match instr with
  | .load x => ⟨binaryRegisterStep (.load x) [],0⟩
  | .arithmetic op i j =>
    let a := serialReadScalar n i tape
    let b := serialReadScalar n j tape
    let work := match a.value,b.value with
      | some v,some u =>
        let c := op.execute v u
        ⟨c.value.map BinaryCell.scalar,c.gates⟩
      | _,_ => ⟨none,0⟩
    ⟨work,a.scanned+b.scanned⟩
  | .less i j =>
    let a := serialReadScalar n i tape
    let b := serialReadScalar n j tape
    let work := match a.value,b.value with
      | some v,some u =>
        let c := binaryFractionLt v u
        ⟨some (.flag c.value),c.gates⟩
      | _,_ => ⟨none,0⟩
    ⟨work,a.scanned+b.scanned⟩
  | .negate i =>
    let a := serialReadScalar n i tape
    ⟨⟨a.value.map (fun v => .scalar v.negate),1⟩,a.scanned⟩
  | .select cond i j =>
    let c := serialReadFlag n cond tape
    match c.value with
    | none => ⟨⟨none,0⟩,c.scanned⟩
    | some flag =>
      let a := serialReadRegister n (if flag then i else j) tape
      ⟨⟨a.value,0⟩,c.scanned+a.scanned⟩

theorem serialRegisterStep_spec {n : ℕ} (instr : RegisterInstruction n) (regs : List (BinaryCell n)) :
    let out := serialRegisterStep instr (encodeRegisterStore regs)
    out.arithmetic = binaryRegisterStep instr regs ∧
      out.readBits ≤ 2*(encodeRegisterStore regs).length := by
  let tape := encodeRegisterStore regs
  have hs (i : ℕ) : (serialReadScalar n i tape).value = readBinaryScalar regs i := by
    simp only [serialReadScalar,readBinaryScalar,(serialReadRegister_spec i regs).1,tape]
    rfl
  have hf (i : ℕ) : (serialReadFlag n i tape).value = readBinaryFlag regs i := by
    simp only [serialReadFlag,readBinaryFlag,(serialReadRegister_spec i regs).1,tape]
    rfl
  have hb (i : ℕ) : (serialReadRegister n i tape).scanned ≤ tape.length :=
    (serialReadRegister_spec i regs).2
  cases instr with
  | load x => simp [serialRegisterStep,binaryRegisterStep]
  | arithmetic op i j =>
    change _ ∧ (serialReadRegister n i tape).scanned+(serialReadRegister n j tape).scanned ≤ 2*tape.length
    exact ⟨by
        simp only [serialRegisterStep,hs,binaryRegisterStep,tape]
        cases readBinaryScalar regs i <;> cases readBinaryScalar regs j <;> rfl,
      by have hi := hb i; have hj := hb j; omega⟩
  | less i j =>
    change _ ∧ (serialReadRegister n i tape).scanned+(serialReadRegister n j tape).scanned ≤ 2*tape.length
    exact ⟨by
        simp only [serialRegisterStep,hs,binaryRegisterStep,tape]
        cases readBinaryScalar regs i <;> cases readBinaryScalar regs j <;> rfl,
      by have hi := hb i; have hj := hb j; omega⟩
  | negate i =>
    change _ ∧ (serialReadRegister n i tape).scanned ≤ 2*tape.length
    exact ⟨by simp only [serialRegisterStep,hs,binaryRegisterStep,tape],by have hi := hb i; omega⟩
  | select cond i j =>
    change (serialRegisterStep (.select cond i j) tape).arithmetic =
        binaryRegisterStep (.select cond i j) regs ∧
      (serialRegisterStep (.select cond i j) tape).readBits ≤ 2*tape.length
    cases hc : readBinaryFlag regs cond with
    | none =>
      have h := hb cond
      simp only [serialRegisterStep,hf,hc,binaryRegisterStep,Option.bind_none, true_and]
      change (serialReadRegister n cond tape).scanned ≤ _
      omega
    | some flag =>
      have h := hb cond
      have h' := hb (if flag then i else j)
      have hv : (serialReadRegister n (if flag then i else j) tape).value =
          regs[(if flag then i else j)]? := (serialReadRegister_spec (if flag then i else j) regs).1
      simp only [serialRegisterStep,hf,hc,binaryRegisterStep,Option.bind_some,
        hv,true_and]
      change (serialReadRegister n cond tape).scanned+(serialReadRegister n (if flag then i else j) tape).scanned ≤ _
      omega

structure SerialRegisterReplayWork where
  tape : Option (List Bool)
  arithmeticGates : ℕ
  readBits : ℕ
  writtenBits : ℕ
  peakRegisterBits : ℕ

/-- The register tape is persistent across instructions. The payload records
the maximum occupied cell bits of this register tape over the run. -/
def serialRegisterReplay {n : ℕ} :
    List (RegisterInstruction n) → List Bool → SerialRegisterReplayWork
  | [], tape => ⟨some tape,0,0,0,tape.length⟩
  | op::tail, tape =>
    let step := serialRegisterStep op tape
    match step.arithmetic.value with
    | none => ⟨none,step.arithmetic.gates,step.readBits,0,tape.length⟩
    | some c =>
      let record := encodeRegisterCell c
      let rest := serialRegisterReplay tail (record ++ tape)
      ⟨rest.tape,step.arithmetic.gates+rest.arithmeticGates,step.readBits+rest.readBits,
        record.length+rest.writtenBits,max tape.length rest.peakRegisterBits⟩

/-- Exact gate/semantic preservation, worst-case bit scans and writes, and
peak payload of the concrete register store. Instruction encoding and the
arithmetic kernel's scratch registers have their own storage. -/
theorem serialRegisterReplay_spec {n : ℕ} (ops : List (RegisterInstruction n)) (regs : List (BinaryCell n)) :
    let out := serialRegisterReplay ops (encodeRegisterStore regs)
    let cap := (regs.length+ops.length)*registerCellWidth n
    out.tape = (binaryReplay ops regs).value.map encodeRegisterStore ∧
      out.arithmeticGates = (binaryReplay ops regs).gates ∧
      out.readBits ≤ (2*ops.length)*cap ∧
      out.writtenBits ≤ ops.length*registerCellWidth n ∧
      out.peakRegisterBits ≤ cap := by
  induction ops generalizing regs with
  | nil => simp [serialRegisterReplay,binaryReplay]
  | cons op tail ih =>
    let tape := encodeRegisterStore regs
    let cap := (regs.length+(op::tail).length)*registerCellWidth n
    let step := serialRegisterStep op tape
    have hCap : tape.length ≤ cap := by
      simp only [tape,cap,encodeRegisterStore_length,List.length_cons]
      gcongr
      omega
    have hLen : ((regs.length+1)+tail.length)*registerCellWidth n = cap := by
      simp only [cap,List.length_cons]
      ring
    obtain ⟨hStep,hRead⟩ := serialRegisterStep_spec op regs
    change step.arithmetic = binaryRegisterStep op regs at hStep
    change step.readBits ≤ 2*tape.length at hRead
    have hRead' := hRead.trans (Nat.mul_le_mul_left 2 hCap)
    change (serialRegisterReplay (op::tail) tape).tape =
        (binaryReplay (op::tail) regs).value.map encodeRegisterStore ∧
      (serialRegisterReplay (op::tail) tape).arithmeticGates = (binaryReplay (op::tail) regs).gates ∧
      (serialRegisterReplay (op::tail) tape).readBits ≤ (2*(op::tail).length)*cap ∧
      (serialRegisterReplay (op::tail) tape).writtenBits ≤ (op::tail).length*registerCellWidth n ∧
      (serialRegisterReplay (op::tail) tape).peakRegisterBits ≤ cap
    cases h : (binaryRegisterStep op regs).value with
    | none =>
      have hc : 2*cap ≤ (2*(op::tail).length)*cap := Nat.mul_le_mul_right _ (by simp)
      simpa only [serialRegisterReplay,show serialRegisterStep op tape = step from rfl,hStep,h,binaryReplay,
        Option.map_none,true_and,Nat.zero_le] using And.intro (hRead'.trans hc) hCap
    | some c =>
      have hv : encodeRegisterCell c ++ tape = encodeRegisterStore (c::regs) := rfl
      simp only [serialRegisterReplay,show serialRegisterStep op tape = step from rfl,hStep,h,binaryReplay,hv]
      obtain ⟨ht,hg,hr,hw,hp⟩ := ih (c::regs)
      simp only [List.length_cons,hLen] at hr hp
      refine ⟨ht,congrArg (fun x => (binaryRegisterStep op regs).gates+x) hg,?_,?_,max_le hCap hp⟩
      · exact (Nat.add_le_add hRead' hr).trans_eq (by simp only [List.length_cons]; ring)
      · rw [encodeRegisterCell_length]
        exact (Nat.add_le_add_left hw _).trans_eq (by simp only [List.length_cons]; ring)

theorem serialRegisterReplay_result_within_peak {n : ℕ} (ops : List (RegisterInstruction n))
    (tape final : List Bool) (h : (serialRegisterReplay ops tape).tape = some final) :
    final.length ≤ (serialRegisterReplay ops tape).peakRegisterBits := by
  induction ops generalizing tape with
  | nil =>
    have he : tape = final := Option.some.inj h
    exact Nat.le_of_eq (congrArg List.length he.symm)
  | cons op tail ih =>
    cases hStep : (serialRegisterStep op tape).arithmetic.value with
    | none => simp [serialRegisterReplay,hStep] at h
    | some c =>
      simp only [serialRegisterReplay,hStep] at h ⊢
      exact (ih (encodeRegisterCell c ++ tape) h).trans (le_max_right _ _)

end LeanPapers.LowRankCuts
