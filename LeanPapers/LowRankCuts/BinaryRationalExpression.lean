import LeanPapers.LowRankCuts.BinaryLearnerOperands

/-! Constant-depth rational expressions over checked fraction registers. -/

namespace LeanPapers.LowRankCuts

theorem BinaryFraction.interpret_wordFits {n : ℕ} (x : BinaryFraction n)
    (hx : x.Valid) : RationalWordFits n x.interpret := by
  obtain ⟨hv, hvalid, hc, _⟩ := binaryFractionReduce_spec x hx
  rw [← hv]
  obtain ⟨hn, hd⟩ := (binaryFractionReduce x).value.reduced_components hvalid hc
  exact ⟨hn.trans_lt (binaryValue_lt _ _), hd.trans_lt (binaryValue_lt _ _)⟩

theorem RationalOp.eval_wordFits {n : ℕ} (op : RationalOp) {x y : ℚ}
    (hx : RationalWordFits n x) (hy : RationalWordFits n y) :
    RationalWordFits (fractionWidth n) (op.eval x y) := by
  let a := BinaryFraction.encodeRat n x
  let b := BinaryFraction.encodeRat n y
  obtain ⟨ha, hav⟩ := BinaryFraction.encodeRat_spec hx
  obtain ⟨hb, hbv⟩ := BinaryFraction.encodeRat_spec hy
  obtain ⟨hv, hpos, _⟩ := op.executeWide_spec a b ha hb
  rw [← hav, ← hbv, ← hv]
  exact (op.executeWide a b).value.interpret_wordFits hpos

inductive RationalExpression (X : Type*) where
  | input (x : X)
  | operation (op : RationalOp) (left right : RationalExpression X)

namespace RationalExpression

def depth {X : Type*} : RationalExpression X → ℕ
  | .input _ => 0
  | .operation _ a b => max a.depth b.depth + 1

def steps {X : Type*} : RationalExpression X → ℕ
  | .input _ => 0
  | .operation _ a b => a.steps + b.steps + 1

def eval {X : Type*} (inputs : X → ℚ) : RationalExpression X → ℚ
  | .input x => inputs x
  | .operation op a b => op.eval (a.eval inputs) (b.eval inputs)

def width (n d : ℕ) : ℕ := (n + 1) * 2 ^ d - 1

theorem width_mono {n d e : ℕ} (h : d ≤ e) : width n d ≤ width n e :=
  Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) _

theorem width_zero (n : ℕ) : width n 0 = n := by simp [width]

theorem width_succ (n d : ℕ) : width n (d + 1) = fractionWidth (width n d) := by
  have hp : 0 < (n + 1) * 2 ^ d := by positivity
  rw [width, width, pow_succ, ← Nat.mul_assoc]
  unfold fractionWidth
  omega

theorem eval_wordFits {X : Type*} (inputs : X → ℚ) (e : RationalExpression X)
    {n : ℕ} (hn : ∀ x, RationalWordFits n (inputs x)) :
    RationalWordFits (width n e.depth) (e.eval inputs) := by
  induction e with
  | input x =>
    simpa only [depth, eval, width_zero] using hn x
  | operation op a b ha hb =>
    simp only [depth, eval, width_succ]
    exact op.eval_wordFits (ha.mono (width_mono (le_max_left _ _)))
      (hb.mono (width_mono (le_max_right _ _)))

def run {X : Type*} {w : ℕ} (inputs : X → BinaryFraction w) :
    RationalExpression X → BinaryWork (Option (BinaryFraction w))
  | .input x => ⟨some (inputs x), 0⟩
  | .operation op a b =>
    let left := a.run inputs
    let right := b.run inputs
    match left.value, right.value with
    | some l, some r =>
      let out := op.execute l r
      ⟨out.value, left.gates + right.gates + out.gates⟩
    | _, _ => ⟨none, left.gates + right.gates⟩

theorem run_spec {X : Type*} {w n : ℕ} (inputs : X → BinaryFraction w) (e : RationalExpression X)
    (hvalid : ∀ x, (inputs x).Valid) (hbits : ∀ x, RationalWordFits n (inputs x).interpret)
    (hwidth : width n e.depth ≤ w) :
    ∃ out, (e.run inputs).value = some out ∧ out.Valid ∧
      out.interpret = e.eval (fun x => (inputs x).interpret) ∧
      (e.run inputs).gates ≤ e.steps * registerOperationGateBound w := by
  induction e with
  | input x => exact ⟨inputs x, rfl, hvalid x, rfl, by simp [run, steps]⟩
  | operation op a b ia ib =>
    have ha : width n a.depth ≤ w :=
      (width_mono ((le_max_left a.depth b.depth).trans (Nat.le_succ _))).trans hwidth
    have hb : width n b.depth ≤ w :=
      (width_mono ((le_max_right a.depth b.depth).trans (Nat.le_succ _))).trans hwidth
    obtain ⟨l, hl, hlv, hle, hlg⟩ := ia ha
    obtain ⟨r, hr, hrv, hre, hrg⟩ := ib hb
    have hf : RationalWordFits w (op.eval l.interpret r.interpret) := by
      rw [hle, hre]
      exact (eval_wordFits _ (operation op a b) hbits).mono hwidth
    obtain ⟨out, hout, hvo, heo, hgo⟩ := op.execute_spec l r hlv hrv hf
    refine ⟨out, ?_, hvo, ?_, ?_⟩
    · simp only [run, hl, hr, hout]
    · simpa only [eval, hle, hre] using heo
    · simp only [run, hl, hr, steps, Nat.add_mul, one_mul]
      omega

end RationalExpression
end LeanPapers.LowRankCuts
