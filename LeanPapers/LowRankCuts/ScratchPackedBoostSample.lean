import LeanPapers.LowRankCuts.ScratchPackedTerminal
import LeanPapers.LowRankCuts.PackedBoostTraining

/-! Scratch-aware packed evaluation of one boosting sample. -/

namespace LeanPapers.LowRankCuts

def scratchPackedMoveDirection {n w : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (a : BinaryFraction w) (x : Cube (Fin (n+1))) : PackedBoostMove n w → SerialArithmeticWork (BinaryFraction w)
  | .weak m =>
    let r := scratchPackedTerminalEvaluate m order x
    ⟨⟨r.arithmetic.value,r.arithmetic.gates+r.readBits+r.writtenBits⟩,r.peakRegisterBits⟩
  | .zeroWeak => ⟨⟨binaryFractionZero w,0⟩,registerCellWidth w⟩
  | .correctSign =>
    let r := scratchSigned a
    ⟨⟨r.arithmetic.value.negate,r.arithmetic.gates+1⟩,r.peakBits+registerCellWidth w⟩

def scratchPackedMovePeak (n K w : ℕ) : ℕ :=
  max (packedTerminalPeakBound n K w+scratchPackedTerminalExtraBits w)
    (scratchClipPeak w+registerCellWidth w)

theorem scratchPackedMoveDirection_exact {n w : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (a : BinaryFraction w) (x : Cube (Fin (n+1))) (move : PackedBoostMove n w) :
    (scratchPackedMoveDirection order a x move).arithmetic = (move.toChargedBinary order).direction a x := by
  cases move with
  | weak m =>
    obtain ⟨he,hr,hw,_⟩ := scratchPackedTerminalEvaluate_spec m order x
    simp only [scratchPackedMoveDirection,PackedBoostMove.toChargedBinary,BinaryScoreMove.direction,packedWeakScore,he,hr,hw]
  | zeroWeak => rfl
  | correctSign => simp only [scratchPackedMoveDirection,PackedBoostMove.toChargedBinary,BinaryScoreMove.direction,
      (scratchSigned_spec a).1]

theorem scratchPackedMoveDirection_peak {n w K : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (a : BinaryFraction w) (x : Cube (Fin (n+1))) (move : PackedBoostMove n w) (h : move.Within order K) :
    (scratchPackedMoveDirection order a x move).peakBits ≤ scratchPackedMovePeak n K w := by
  cases move with
  | weak m =>
    have hEval := (h.2 x).2.2
    exact ((scratchPackedTerminalEvaluate_spec m order x).peakBits.trans
      (Nat.add_le_add_right hEval _)).trans (le_max_left _ _)
  | zeroWeak => exact (Nat.le_add_left _ _).trans (le_max_right _ _)
  | correctSign => exact (Nat.add_le_add_right (scratchSigned_spec a).2 _).trans (le_max_right _ _)

def scratchPackedBoostScore {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (η : BinaryFraction w)
    (x : Cube (Fin (n+1))) : List (PackedBoostMove n w) → SerialArithmeticWork (BinaryFraction w)
  | [] => ⟨⟨binaryFractionZero w,0⟩,registerCellWidth w⟩
  | m::tail =>
    let prev := scratchPackedBoostScore order η x tail
    let dir := scratchPackedMoveDirection order prev.arithmetic.value x m
    let next := scratchBoostUpdate η prev.arithmetic.value dir.arithmetic.value
    ⟨⟨next.arithmetic.value,prev.arithmetic.gates+dir.arithmetic.gates+next.arithmetic.gates⟩,
      max prev.peakBits (registerCellWidth w+max dir.peakBits next.peakBits)⟩

def scratchPackedBoostScorePeak (n K w : ℕ) : ℕ :=
  registerCellWidth w+max (scratchPackedMovePeak n K w) (scratchBoostUpdatePeak w)

theorem scratchPackedBoostScore_exact {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (η : BinaryFraction w)
    (x : Cube (Fin (n+1))) (program : List (PackedBoostMove n w)) :
    (scratchPackedBoostScore order η x program).arithmetic =
      binaryEvaluateScore η (program.map (PackedBoostMove.toChargedBinary order)) x := by
  induction program with
  | nil => rfl
  | cons m tail ih =>
    let p := scratchPackedBoostScore order η x tail
    let dir := scratchPackedMoveDirection order p.arithmetic.value x m
    let next := scratchBoostUpdate η p.arithmetic.value dir.arithmetic.value
    have hd := scratchPackedMoveDirection_exact order p.arithmetic.value x m
    have hn := (scratchBoostUpdate_spec η p.arithmetic.value dir.arithmetic.value).1
    change p.arithmetic = _ at ih
    change dir.arithmetic = _ at hd
    change next.arithmetic = _ at hn
    change BinaryWork.mk next.arithmetic.value (p.arithmetic.gates+dir.arithmetic.gates+next.arithmetic.gates) = _
    rw [hn,hd,ih,List.map_cons,binaryEvaluateScore]

theorem scratchPackedBoostScore_peak {n w K : ℕ} (order : Equiv.Perm (Fin (n+1))) (η : BinaryFraction w)
    (x : Cube (Fin (n+1))) (program : List (PackedBoostMove n w))
    (h : ∀ move ∈ program, move.Within order K) :
    (scratchPackedBoostScore order η x program).peakBits ≤ scratchPackedBoostScorePeak n K w := by
  induction program with
  | nil => exact Nat.le_add_right _ _
  | cons m tail ih =>
    let p := scratchPackedBoostScore order η x tail
    let dir := scratchPackedMoveDirection order p.arithmetic.value x m
    have hd := scratchPackedMoveDirection_peak order p.arithmetic.value x m (h m List.mem_cons_self)
    have hn := (scratchBoostUpdate_spec η p.arithmetic.value dir.arithmetic.value).2
    exact max_le (ih (fun m hm => h m (List.mem_cons_of_mem _ hm)))
      (Nat.add_le_add_left (max_le_max hd hn) _)

def scratchPackedBoostResidual {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (η : BinaryFraction w)
    (program : List (PackedBoostMove n w)) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (x : Cube (Fin (n+1))) : SerialArithmeticWork (BinaryFraction w) :=
  let s := scratchPackedBoostScore order η x program
  let g := scratchResidualAt (f x) s.arithmetic.value
  ⟨⟨g.arithmetic.value,s.arithmetic.gates+g.arithmetic.gates⟩,
    max s.peakBits (registerCellWidth w+g.peakBits)⟩

def scratchPackedBoostResidualPeak (n K w : ℕ) : ℕ :=
  max (scratchPackedBoostScorePeak n K w) (registerCellWidth w+scratchResidualAtPeak w)

theorem scratchPackedBoostResidual_exact {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (η : BinaryFraction w)
    (program : List (PackedBoostMove n w)) (f : Cube (Fin (n+1)) → BinaryFraction w) (x : Cube (Fin (n+1))) :
    (scratchPackedBoostResidual order η program f x).arithmetic =
      binaryBoostResidual η (program.map (PackedBoostMove.toChargedBinary order)) f x := by
  let s := scratchPackedBoostScore order η x program
  have hg := (scratchResidualAt_spec (f x) s.arithmetic.value).1
  have hs : s.arithmetic = _ := scratchPackedBoostScore_exact order η x program
  change BinaryWork.mk (scratchResidualAt (f x) s.arithmetic.value).arithmetic.value
      (s.arithmetic.gates+(scratchResidualAt (f x) s.arithmetic.value).arithmetic.gates) = _
  rw [hg,hs,binaryBoostResidual]

theorem scratchPackedBoostResidual_spec {n w K : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (η : BinaryFraction w) (program : List (PackedBoostMove n w))
    (f : Cube (Fin (n+1)) → BinaryFraction w) (x : Cube (Fin (n+1)))
    (h : ∀ move ∈ program, move.Within order K) :
    let out := scratchPackedBoostResidual order η program f x
    out.arithmetic = binaryBoostResidual η (program.map (PackedBoostMove.toChargedBinary order)) f x ∧
      out.peakBits ≤ scratchPackedBoostResidualPeak n K w := by
  refine ⟨scratchPackedBoostResidual_exact order η program f x,?_⟩
  exact max_le_max (scratchPackedBoostScore_peak order η x program h)
    (Nat.add_le_add_left (scratchResidualAt_spec (f x) _).2 _)

def scratchPackedValidationSample {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (η : BinaryFraction w)
    (program : List (PackedBoostMove n w)) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (move : PackedBoostMove n w) (x : Cube (Fin (n+1))) : SerialArithmeticWork (BinaryFraction w) :=
  let s := scratchPackedBoostScore order η x program
  let g := scratchResidualAt (f x) s.arithmetic.value
  let dir := scratchPackedMoveDirection order s.arithmetic.value x move
  let p := scratchProductWork g dir
  ⟨⟨p.arithmetic.value,s.arithmetic.gates+p.arithmetic.gates⟩,
    max s.peakBits (registerCellWidth w+p.peakBits)⟩

def scratchPackedValidationSamplePeak (n K w : ℕ) : ℕ :=
  max (scratchPackedBoostScorePeak n K w)
    (registerCellWidth w+(max (scratchResidualAtPeak w) (scratchPackedMovePeak n K w)+scratchProductArena w))

theorem scratchPackedValidationSample_exact {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (η : BinaryFraction w)
    (program : List (PackedBoostMove n w)) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (move : PackedBoostMove n w) (x : Cube (Fin (n+1))) :
    (scratchPackedValidationSample order η program f move x).arithmetic =
      binaryValidationSample η (program.map (PackedBoostMove.toChargedBinary order)) f
        (move.toChargedBinary order) x := by
  let s := scratchPackedBoostScore order η x program
  let g := scratchResidualAt (f x) s.arithmetic.value
  let dir := scratchPackedMoveDirection order s.arithmetic.value x move
  let p := scratchProductWork g dir
  have hp : p.arithmetic = _ := (scratchProductWork_spec g dir).1
  have hg : g.arithmetic = _ := (scratchResidualAt_spec (f x) s.arithmetic.value).1
  have hd : dir.arithmetic = _ := scratchPackedMoveDirection_exact order s.arithmetic.value x move
  have hs : s.arithmetic = _ := scratchPackedBoostScore_exact order η x program
  change BinaryWork.mk p.arithmetic.value (s.arithmetic.gates+p.arithmetic.gates) = _
  rw [hp,hg,hd,hs,binaryValidationSample]

/-- Compute the actual sampled residual-direction product, accounting for
the packed score evaluator and every checked scalar operation. -/
theorem scratchPackedValidationSample_spec {n w K : ℕ} (order : Equiv.Perm (Fin (n+1))) (η : BinaryFraction w)
    (program : List (PackedBoostMove n w)) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (move : PackedBoostMove n w) (x : Cube (Fin (n+1)))
    (h : ∀ m ∈ program, m.Within order K) (hm : move.Within order K) :
    let out := scratchPackedValidationSample order η program f move x
    out.arithmetic = binaryValidationSample η (program.map (PackedBoostMove.toChargedBinary order)) f
        (move.toChargedBinary order) x ∧ out.peakBits ≤ scratchPackedValidationSamplePeak n K w := by
  let s := scratchPackedBoostScore order η x program
  let g := scratchResidualAt (f x) s.arithmetic.value
  let d := scratchPackedMoveDirection order s.arithmetic.value x move
  have hS := scratchPackedBoostScore_peak order η x program h
  have hg : g.peakBits ≤ scratchResidualAtPeak w := (scratchResidualAt_spec _ _).2
  have hd : d.peakBits ≤ scratchPackedMovePeak n K w := scratchPackedMoveDirection_peak order _ _ _ hm
  have hp := (scratchProductWork_spec g d).2.trans (Nat.add_le_add_right (max_le_max hg hd) _)
  exact ⟨scratchPackedValidationSample_exact order η program f move x,max_le_max hS (Nat.add_le_add_left hp _)⟩

end LeanPapers.LowRankCuts
