import LeanPapers.LowRankCuts.PackedSpectralWeakTraining
import LeanPapers.LowRankCuts.SerialSampleScoreArithmetic
import LeanPapers.LowRankCuts.ScratchPackedTerminal

/-! Run the checked scalar products of the actual covariance and terminal
samples with binary scratch tapes. Input residual work is supplied by the caller. -/

namespace LeanPapers.LowRankCuts

private def serialEstimatorExpression {X : Type*} {w : ℕ} (inputs : X → BinaryFraction w) :
    RationalExpression X → SerialArithmeticWork (Option (BinaryFraction w))
  | .input x => ⟨⟨some (inputs x),0⟩,registerCellWidth w⟩
  | .operation op a b =>
    let left := serialEstimatorExpression inputs a
    let right := serialEstimatorExpression inputs b
    let W := registerCellWidth w
    let staging := max left.peakBits (W+right.peakBits)
    match left.arithmetic.value,right.arithmetic.value with
    | some x,some y =>
      let opRun := serialRationalExecute op x y
      ⟨⟨opRun.arithmetic.value,left.arithmetic.gates+right.arithmetic.gates+opRun.arithmetic.gates⟩,
        max staging (2*W+opRun.peakBits)⟩
    | _,_ => ⟨⟨none,left.arithmetic.gates+right.arithmetic.gates⟩,staging⟩

private theorem serialEstimatorExpression_spec {X : Type*} {w : ℕ} (inputs : X → BinaryFraction w)
    (e : RationalExpression X) :
    (serialEstimatorExpression inputs e).arithmetic = e.run inputs ∧
      (serialEstimatorExpression inputs e).peakBits ≤
        (2*e.steps+1)*registerCellWidth w+serialRegisterInstructionScratchBits w := by
  induction e with
  | input x =>
    exact ⟨rfl,by simp [serialEstimatorExpression,RationalExpression.steps]⟩
  | operation op a b ia ib =>
    let W := registerCellWidth w
    let S := serialRegisterInstructionScratchBits w
    let L := serialEstimatorExpression inputs a
    let R := serialEstimatorExpression inputs b
    let M := (2*(a.steps+b.steps+1)+1)*W+S
    have ha : L.arithmetic = a.run inputs := ia.1
    have hb : R.arithmetic = b.run inputs := ib.1
    have hL : L.peakBits ≤ M := ia.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right W (by omega)) S)
    have hR : W+R.peakBits ≤ M := calc
      _ ≤ W+((2*b.steps+1)*W+S) := Nat.add_le_add_left ib.2 _
      _ = (2*b.steps+2)*W+S := by ring
      _ ≤ M := Nat.add_le_add_right (Nat.mul_le_mul_right W (by omega)) S
    have hOp (x y : BinaryFraction w) : 2*W+(serialRationalExecute op x y).peakBits ≤ M :=
      (Nat.add_le_add_left (serialRationalExecute_spec op x y).2 _).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right W (by omega)) S)
    have hStage : max L.peakBits (W+R.peakBits) ≤ M := max_le hL hR
    have ha0 := congrArg BinaryWork.value ha
    have hb0 := congrArg BinaryWork.value hb
    cases hX : L.arithmetic.value <;> cases hY : R.arithmetic.value
    all_goals
      have hX₀ := ha0.symm.trans hX
      have hY₀ := hb0.symm.trans hY
      change (serialEstimatorExpression inputs a).arithmetic.value = _ at hX
      change (serialEstimatorExpression inputs b).arithmetic.value = _ at hY
      change (serialEstimatorExpression inputs a).arithmetic = _ at ha
      change (serialEstimatorExpression inputs b).arithmetic = _ at hb
      simp only [serialEstimatorExpression,RationalExpression.run,RationalExpression.steps,hX,hY,hX₀,hY₀]
    all_goals
      refine ⟨?_,?_⟩
      · simp only [ha,hb, (serialRationalExecute_spec op _ _).1]
      · first | exact hStage | exact max_le hStage (hOp _ _)

private def serialCovarianceSuffix {w : ℕ} (a b p p' q q' : BinaryFraction w) :
    SerialArithmeticWork (BinaryFraction w) :=
  let gg := scratchCheckedOperation .mul a b
  let out := serialEstimatorExpression (covEnv gg.arithmetic.value p p' q q')
    covarianceExpr
  ⟨⟨out.arithmetic.value.getD (binaryFractionZero w),gg.arithmetic.gates+out.arithmetic.gates⟩,
    7*registerCellWidth w+max gg.peakBits out.peakBits⟩

private theorem serialCovarianceSuffix_spec {w : ℕ} (a b p p' q q' : BinaryFraction w) :
    let out := serialCovarianceSuffix a b p p' q q'
    out.arithmetic = binarySuffixProduct a b p p' q q' ∧
      out.peakBits ≤ 20*registerCellWidth w+serialRegisterInstructionScratchBits w := by
  let gg := scratchCheckedOperation .mul a b
  let env := covEnv gg.arithmetic.value p p' q q'
  have hg := (scratchCheckedOperation_spec .mul a b).1
  obtain ⟨he,hp⟩ := serialEstimatorExpression_spec env covarianceExpr
  have h : covarianceExpr.steps = 6 := rfl
  rw [h] at hp
  refine ⟨?_,?_⟩
  · change BinaryWork.mk ((serialEstimatorExpression env covarianceExpr).arithmetic.value.getD _) _ = _
    rw [he]
    dsimp only [env,gg]
    rw [hg]
    rfl
  · change 7*registerCellWidth w+max gg.peakBits (serialEstimatorExpression env covarianceExpr).peakBits ≤ _
    have hgg : gg.peakBits ≤ (2*6+1)*registerCellWidth w+serialRegisterInstructionScratchBits w := by
      apply (scratchCheckedOperation_spec .mul a b).2.trans
      unfold scratchCheckedOperationPeak
      omega
    exact (Nat.add_le_add_left (max_le hgg hp) _).trans_eq (by ring)

/-- A covariance draw uses the two existing packed feature evaluations and
executes the sample's checked scalar expression with scratch tapes. -/
def packedCovarianceDrawWithScratch {n j d w : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : PackedPrefixArchive w j d)
    (i k : Fin (2*d)) (z : CutSample n (j+1)) : SerialArithmeticWork (BinaryFraction w) :=
  let view := cutView order (j+1) hj
  let x := z.2.1
  let y := z.2.2
  let a := g (view (x,z.1))
  let b := g (view (y,z.1))
  let f := scratchPackedPrefixEvaluate archive (fun l => x l.castSucc)
  let h := scratchPackedPrefixEvaluate archive (fun l => y l.castSucc)
  let x₁ := packedExpansionRead f.arithmetic.value x i
  let y₁ := packedExpansionRead h.arithmetic.value y i
  let x₂ := packedExpansionRead f.arithmetic.value x k
  let y₂ := packedExpansionRead h.arithmetic.value y k
  let out := serialCovarianceSuffix a.value b.value x₁.value y₁.value x₂.value y₂.value
  let scans := f.readBits+h.readBits+x₁.scanned+y₁.scanned+x₂.scanned+y₂.scanned
  ⟨⟨out.arithmetic.value,a.gates+b.gates+f.arithmetic.gates+h.arithmetic.gates+4+out.arithmetic.gates+
    (scans+f.writtenBits+h.writtenBits)⟩,f.peakRegisterBits+h.peakRegisterBits+out.peakBits+6*registerCellWidth w⟩

theorem packedCovarianceDrawWithScratch_eq {n j d w : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : PackedPrefixArchive w j d)
    (i k : Fin (2*d)) (z : CutSample n (j+1)) :
    (packedCovarianceDrawWithScratch order hj g archive i k z).arithmetic =
      packedCovarianceDraw order hj g archive i k z := by
  have hCov (a b p p' q q' : BinaryFraction w) := (serialCovarianceSuffix_spec a b p p' q q').1
  have hf := scratchPackedPrefixEvaluate_spec archive (fun l => (z.2.1) l.castSucc)
  have hh := scratchPackedPrefixEvaluate_spec archive (fun l => (z.2.2) l.castSucc)
  simp only [packedCovarianceDrawWithScratch,packedCovarianceDraw,hCov,hf.arithmetic,hf.readBits,hf.writtenBits,
    hh.arithmetic,hh.readBits,hh.writtenBits]

def packedCovarianceSampleScratchBits (K w : ℕ) : ℕ :=
  2*(matrixTapePayload 1 1 w+packedPrefixLevelPeak K w+serialRegisterScratchArena w)+
    (20*registerCellWidth w+serialRegisterInstructionScratchBits w)+6*registerCellWidth w

theorem packedCovarianceDrawWithScratch_peak {n j d K w : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) {archive : BinaryPrefixArchive w j d}
    (ha : archive.RanksAtMost K) (i k : Fin (2*d)) (z : CutSample n (j+1)) :
    (packedCovarianceDrawWithScratch order hj g (PackedPrefixArchive.pack archive) i k z).peakBits ≤
      packedCovarianceSampleScratchBits K w := by
  have hf := (PackedPrefixArchive.evaluate_spec_of_ranks ha (fun l => (z.2.1) l.castSucc)).2.2.2.2
  have hh := (PackedPrefixArchive.evaluate_spec_of_ranks ha (fun l => (z.2.2) l.castSucc)).2.2.2.2
  have hf' := (scratchPackedPrefixEvaluate_spec (PackedPrefixArchive.pack archive) (fun l => (z.2.1) l.castSucc)).peakBits.trans
    (Nat.add_le_add_right hf _)
  have hh' := (scratchPackedPrefixEvaluate_spec (PackedPrefixArchive.pack archive) (fun l => (z.2.2) l.castSucc)).peakBits.trans
    (Nat.add_le_add_right hh _)
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hf' hh')
    (serialCovarianceSuffix_spec _ _ _ _ _ _).2) _).trans_eq
  unfold packedCovarianceSampleScratchBits
  ring

/-- A terminal sample reads its packed feature and executes its checked
product with serial scalar scratch. -/
def packedTerminalDrawWithScratch {n r w : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w)) (archive : PackedPrefixArchive w n r)
    (i : Fin (2*r)) (x : Cube (Fin (n+1))) : SerialArithmeticWork (BinaryFraction w) :=
  let a := (fullPrefixEquiv order).symm x
  let label := g x
  let prev := scratchPackedPrefixEvaluate archive (fun k => a k.castSucc)
  let candidate := packedExpansionRead prev.arithmetic.value a i
  let product := scratchCheckedOperation .mul label.value candidate.value
  ⟨⟨product.arithmetic.value,
    label.gates+(prev.arithmetic.gates+1+(prev.readBits+prev.writtenBits+candidate.scanned))+product.arithmetic.gates⟩,
    prev.peakRegisterBits+product.peakBits+2*registerCellWidth w⟩

theorem packedTerminalDrawWithScratch_eq {n r w : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w)) (archive : PackedPrefixArchive w n r)
    (i : Fin (2*r)) (x : Cube (Fin (n+1))) :
    (packedTerminalDrawWithScratch order g archive i x).arithmetic =
      binaryProductWork (g x) (packedTerminalFeatureWithAccess order archive i x) := by
  have hm (a b : BinaryFraction w) := (scratchCheckedOperation_spec .mul a b).1
  have hp := scratchPackedPrefixEvaluate_spec archive (fun k => ((fullPrefixEquiv order).symm x) k.castSucc)
  simp only [packedTerminalDrawWithScratch,binaryProductWork,packedTerminalFeatureWithAccess,hm,
    hp.arithmetic,hp.readBits,hp.writtenBits]

def packedTerminalSampleScratchBits (K w : ℕ) : ℕ :=
  matrixTapePayload 1 1 w+packedPrefixLevelPeak K w+serialRegisterScratchArena w+
    serialRegisterInstructionScratchBits w+3*registerCellWidth w

theorem packedTerminalDrawWithScratch_peak {n r K w : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w)) {archive : BinaryPrefixArchive w n r}
    (ha : archive.RanksAtMost K) (i : Fin (2*r)) (x : Cube (Fin (n+1))) :
    (packedTerminalDrawWithScratch order g (PackedPrefixArchive.pack archive) i x).peakBits ≤
      packedTerminalSampleScratchBits K w := by
  have hs := (scratchPackedPrefixEvaluate_spec (PackedPrefixArchive.pack archive)
    (fun k => ((fullPrefixEquiv order).symm x) k.castSucc)).peakBits.trans
      (Nat.add_le_add_right (PackedPrefixArchive.evaluate_spec_of_ranks ha _).2.2.2.2 _)
  apply (Nat.add_le_add_right (Nat.add_le_add hs
    (scratchCheckedOperation_spec .mul _ _).2) _).trans_eq
  unfold packedTerminalSampleScratchBits scratchCheckedOperationPeak
  ring

end LeanPapers.LowRankCuts
