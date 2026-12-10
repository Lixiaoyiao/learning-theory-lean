import LeanPapers.LowRankCuts.BinarySampledWork

/-! Fixed-width replay of the scalar products fed into the sampled estimators. -/

namespace LeanPapers.LowRankCuts

def binaryCheckedOperation {w : ℕ} (op : RationalOp) (a b : BinaryFraction w) :
    BinaryWork (BinaryFraction w) :=
  let out := op.execute a b
  ⟨out.value.getD (binaryFractionZero w), out.gates⟩

theorem binaryCheckedOperation_spec {w : ℕ} (op : RationalOp) (a b : BinaryFraction w)
    (ha : a.Valid) (hb : b.Valid) (hw : RationalWordFits w (op.eval a.interpret b.interpret)) :
    (binaryCheckedOperation op a b).value.Valid ∧
      (binaryCheckedOperation op a b).value.interpret = op.eval a.interpret b.interpret ∧
      (binaryCheckedOperation op a b).gates ≤ registerOperationGateBound w := by
  obtain ⟨r, hr, hvr, he, hg⟩ := op.execute_spec a b ha hb hw
  simpa only [binaryCheckedOperation, hr, Option.getD_some] using And.intro hvr (And.intro he hg)

def binaryProductWork {w : ℕ} (a b : BinaryWork (BinaryFraction w)) : BinaryWork (BinaryFraction w) :=
  let product := binaryCheckedOperation .mul a.value b.value
  ⟨product.value, a.gates + b.gates + product.gates⟩

theorem binaryProductWork_spec {w : ℕ} (a b : BinaryWork (BinaryFraction w))
    (ha : a.value.Valid) (hb : b.value.Valid)
    (hw : RationalWordFits w (a.value.interpret * b.value.interpret)) :
    (binaryProductWork a b).value.Valid ∧
      (binaryProductWork a b).value.interpret = a.value.interpret * b.value.interpret ∧
      (binaryProductWork a b).gates ≤ a.gates + b.gates + registerOperationGateBound w := by
  obtain ⟨hv, he, hg⟩ := binaryCheckedOperation_spec .mul a.value b.value ha hb hw
  exact ⟨hv, he, Nat.add_le_add_left hg _⟩

private inductive CovarianceInput
  | sharedResidual
  | firstAtLeft
  | firstAtRight
  | secondAtLeft
  | secondAtRight
  | two

def covarianceExpr : RationalExpression CovarianceInput :=
  let v := RationalExpression.input (X := CovarianceInput)
  let op := RationalExpression.operation (X := CovarianceInput)
  let a := op .mul (op .mul (v .sharedResidual) (v .firstAtLeft)) (v .secondAtRight)
  let b := op .mul (op .mul (v .sharedResidual) (v .secondAtLeft)) (v .firstAtRight)
  op .div (op .add a b) (v .two)

def covEnv {w : ℕ} (gg p p' q q' : BinaryFraction w) : CovarianceInput → BinaryFraction w
  | .sharedResidual => gg
  | .firstAtLeft => p
  | .firstAtRight => p'
  | .secondAtLeft => q
  | .secondAtRight => q'
  | .two => BinaryFraction.encodeRat w 2

def binarySuffixProduct {w : ℕ} (a b p p' q q' : BinaryFraction w) : BinaryWork (BinaryFraction w) :=
  let gg := binaryCheckedOperation .mul a b
  let out := covarianceExpr.run (covEnv gg.value p p' q q')
  ⟨out.value.getD (binaryFractionZero w), gg.gates + out.gates⟩

theorem binarySuffixProduct_spec {w n : ℕ} (a b p p' q q' : BinaryFraction w)
    (ha : a.Valid) (hb : b.Valid) (hp : p.Valid) (hp' : p'.Valid) (hq : q.Valid) (hq' : q'.Valid)
    (hfa : RationalWordFits n a.interpret) (hfb : RationalWordFits n b.interpret)
    (hfp : RationalWordFits n p.interpret) (hfp' : RationalWordFits n p'.interpret)
    (hfq : RationalWordFits n q.interpret) (hfq' : RationalWordFits n q'.interpret)
    (hn : 2 ≤ n) (hw : RationalExpression.width (fractionWidth n) 4 ≤ w) :
    (binarySuffixProduct a b p p' q q').value.Valid ∧
      (binarySuffixProduct a b p p' q q').value.interpret =
        ((a.interpret * b.interpret * p.interpret * q'.interpret) +
          (a.interpret * b.interpret * q.interpret * p'.interpret)) / 2 ∧
      (binarySuffixProduct a b p p' q q').gates ≤ 7 * registerOperationGateBound w := by
  let N := fractionWidth n
  have hnN : n ≤ N := by unfold N fractionWidth; omega
  have hNw : N ≤ w := by
    have h := (RationalExpression.width_mono (n := N) (show 0 ≤ 4 by decide)).trans hw
    simpa only [RationalExpression.width_zero] using h
  let gg := binaryCheckedOperation .mul a b
  have hfit := RationalOp.mul.eval_wordFits hfa hfb
  obtain ⟨hgg, hgge, hggg⟩ := binaryCheckedOperation_spec .mul a b ha hb (hfit.mono hNw)
  have htwo : RationalWordFits 2 (2 : ℚ) := by unfold RationalWordFits; decide
  obtain ⟨htv, hte⟩ := BinaryFraction.encodeRat_spec (htwo.mono (hn.trans (hnN.trans hNw)))
  have hv (x : CovarianceInput) : (covEnv gg.value p p' q q' x).Valid := by
    cases x
    · exact hgg
    · exact hp
    · exact hp'
    · exact hq
    · exact hq'
    · exact htv
  have hf (x : CovarianceInput) : RationalWordFits N (covEnv gg.value p p' q q' x).interpret := by
    cases x
    · change RationalWordFits N gg.value.interpret
      rw [show gg.value.interpret = _ from hgge]
      exact hfit
    · exact hfp.mono hnN
    · exact hfp'.mono hnN
    · exact hfq.mono hnN
    · exact hfq'.mono hnN
    · simpa only [covEnv, hte] using htwo.mono (hn.trans hnN)
  obtain ⟨out, hout, hvalid, he, hg⟩ := covarianceExpr.run_spec (covEnv gg.value p p' q q') hv hf hw
  have he' : (binarySuffixProduct a b p p' q q').value = out := by
    change ((covarianceExpr.run (covEnv gg.value p p' q q')).value.getD _) = _
    rw [hout, Option.getD_some]
  refine ⟨he' ▸ hvalid, ?_, ?_⟩
  · rw [he', he]
    simp only [covarianceExpr, RationalExpression.eval, RationalOp.eval, covEnv, hte, gg, hgge]
  · change gg.gates + (covarianceExpr.run (covEnv gg.value p p' q q')).gates ≤ _
    have hsteps : covarianceExpr.steps = 6 := rfl
    rw [hsteps] at hg
    exact (Nat.add_le_add hggg hg).trans_eq (by ring)

end LeanPapers.LowRankCuts
