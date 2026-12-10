import LeanPapers.LowRankCuts.BinaryRationalExpression
import LeanPapers.LowRankCuts.BinaryPivotChoice

/-! The actual rational bisection, evaluated by bounded binary operations. -/

namespace LeanPapers.LowRankCuts

inductive JacobiInput
  | first
  | second
  | parameter
  | one
  | two

private abbrev JExpr := RationalExpression JacobiInput
private abbrev entry := RationalExpression.input (X := JacobiInput)
private abbrev op := RationalExpression.operation (X := JacobiInput)

private def jacobiExprEnv {w : ℕ} (a b t : BinaryFraction w) : JacobiInput → BinaryFraction w
  | .first => a
  | .second => b
  | .parameter => t
  | .one => BinaryFraction.encodeRat w 1
  | .two => BinaryFraction.encodeRat w 2

private def midpointExpr : JExpr := op .div (op .add (entry .first) (entry .second)) (entry .two)
private def squareExpr (x : JExpr) := op .mul x x
private def cosineExpr : JExpr :=
  op .div (op .sub (entry .one) (squareExpr (entry .parameter)))
    (op .add (entry .one) (squareExpr (entry .parameter)))
private def sineExpr : JExpr :=
  op .div (op .mul (entry .two) (entry .parameter)) (op .add (entry .one) (squareExpr (entry .parameter)))
private def normalizedExpr : JExpr :=
  op .sub (op .mul (entry .first) (op .sub (squareExpr cosineExpr) (squareExpr sineExpr)))
    (op .mul (op .mul (entry .second) cosineExpr) sineExpr)

theorem RationalExpression.width_input_mono {m n d : ℕ} (h : m ≤ n) :
    RationalExpression.width m d ≤ RationalExpression.width n d :=
  Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)) _

private theorem eval_jacobiExpr_spec {w n : ℕ} {a b t : BinaryFraction w}
    (ha : a.Valid) (hb : b.Valid) (ht : t.Valid)
    (hba : RationalWordFits n a.interpret) (hbb : RationalWordFits n b.interpret)
    (hbt : RationalWordFits n t.interpret) (hn : 2 ≤ n)
    (e : JExpr) (hwidth : RationalExpression.width n e.depth ≤ w) :
    ∃ out, (e.run (jacobiExprEnv a b t)).value = some out ∧ out.Valid ∧
      out.interpret = e.eval (fun
        | .first => a.interpret | .second => b.interpret | .parameter => t.interpret
        | .one => 1 | .two => 2) ∧ (e.run (jacobiExprEnv a b t)).gates ≤ e.steps * registerOperationGateBound w := by
  have hw : n ≤ w := by
    have h := (RationalExpression.width_mono (n := n) (Nat.zero_le e.depth)).trans hwidth
    simpa only [RationalExpression.width_zero] using h
  have h₁ : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
  have h₂ : RationalWordFits 2 (2 : ℚ) := by unfold RationalWordFits; decide
  obtain ⟨h1v, h1e⟩ := BinaryFraction.encodeRat_spec (h₁.mono (hn.trans hw))
  obtain ⟨h2v, h2e⟩ := BinaryFraction.encodeRat_spec (h₂.mono (hn.trans hw))
  have valid (x : JacobiInput) : (jacobiExprEnv a b t x).Valid := by
    cases x
    · exact ha
    · exact hb
    · exact ht
    · exact h1v
    · exact h2v
  have bits (x : JacobiInput) : RationalWordFits n (jacobiExprEnv a b t x).interpret := by
    cases x
    · exact hba
    · exact hbb
    · exact hbt
    · simpa only [jacobiExprEnv, h1e] using h₁.mono hn
    · simpa only [jacobiExprEnv, h2e] using h₂.mono hn
  obtain ⟨out, hv, ho, he, hg⟩ := e.run_spec (jacobiExprEnv a b t) valid bits hwidth
  refine ⟨out, hv, ho, he.trans ?_, hg⟩
  congr 1
  funext x
  cases x <;> simp only [jacobiExprEnv, h1e, h2e]

private theorem dyadic_wordFits {a : ℤ} {n : ℕ} (ha : 0 ≤ a) (hb : a ≤ 2 ^ n) :
    RationalWordFits (n + 1) ((a : ℚ) / (2 : ℚ) ^ n) := by
  let D := (2 : ℤ) ^ n
  have hD : 0 < D := by positivity
  have hDc : (D : ℚ) = 2 ^ n := by simp [D]
  have hd : ClearsDenominator D ((a : ℚ) / (2 : ℚ) ^ n) := by
    refine ⟨a, ?_⟩
    rw [hDc, div_mul_cancel₀ _ (by positivity)]
  have hmag : |(a : ℚ) / (2 : ℚ) ^ n| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hb
  have h := rationalEncodingBound_of_common_den hD (show D ≤ (2 : ℤ) ^ n from le_rfl) hd (b := 0)
    (by simpa only [pow_zero] using hmag)
  exact (show RationalEncodingBound n n _ by simpa only [Nat.add_zero] using h).wordFits

theorem dyadicBracket_wordFits (f : ℚ → ℚ) (k : ℕ) :
    RationalWordFits (k + 2) (dyadicBracket f k).1 ∧
    RationalWordFits (k + 2) (dyadicBracket f k).2 ∧
    RationalWordFits (k + 3) (((dyadicBracket f k).1 + (dyadicBracket f k).2) / 2) := by
  obtain ⟨a, b, he, ha, hab, hb⟩ := dyadicBracket_denominator f k
  rw [he]
  refine ⟨dyadic_wordFits ha (hab.trans hb), dyadic_wordFits (ha.trans hab) hb, ?_⟩
  have hmid : ((a : ℚ) / 2 ^ (k + 1) + (b : ℚ) / 2 ^ (k + 1)) / 2 =
        ((a + b : ℤ) : ℚ) / 2 ^ (k + 2) := by
    push_cast
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ]
    ring
  change RationalWordFits (k + 3) (((a : ℚ) / 2 ^ (k + 1) + (b : ℚ) / 2 ^ (k + 1)) / 2)
  rw [hmid]
  apply dyadic_wordFits (add_nonneg ha (ha.trans hab))
  rw [show k + 2 = k + 1 + 1 by omega, pow_succ]
  linarith

def binaryDyadicBracket {w : ℕ} (b δ : BinaryFraction w) :
    ℕ → BinaryWork (Option (BinaryFraction w × BinaryFraction w))
  | 0 => ⟨some (binaryFractionZero w, BinaryFraction.encodeRat w (1 / 2)), 0⟩
  | k + 1 =>
    let bracket := binaryDyadicBracket b δ k
    match bracket.value with
    | none => ⟨none, bracket.gates⟩
    | some (lo, hi) =>
      let midpoint := midpointExpr.run (jacobiExprEnv lo hi lo)
      match midpoint.value with
      | none => ⟨none, bracket.gates + midpoint.gates⟩
      | some t =>
        let residual := normalizedExpr.run (jacobiExprEnv b δ t)
        match residual.value with
        | none => ⟨none, bracket.gates + midpoint.gates + residual.gates⟩
        | some r =>
          let test := binaryFractionLt (binaryFractionZero w) r
          ⟨some (if test.value then (t, hi) else (lo, t)),
            bracket.gates + midpoint.gates + residual.gates + test.gates⟩

def binaryBisectionGateBound (w : ℕ) : ℕ :=
  (midpointExpr.steps + normalizedExpr.steps) * registerOperationGateBound w + binaryComparisonGateBound w

theorem binaryDyadicBracket_spec {w n : ℕ} (b δ : BinaryFraction w)
    (hb : b.Valid) (hd : δ.Valid) (hnb : RationalWordFits n b.interpret)
    (hnd : RationalWordFits n δ.interpret) (k : ℕ)
    (hw : RationalExpression.width (n + k + 3) 7 ≤ w) :
    let f := normalizedPivot b.interpret δ.interpret
    ∃ lo hi, (binaryDyadicBracket b δ k).value = some (lo, hi) ∧ lo.Valid ∧ hi.Valid ∧
      lo.interpret = (dyadicBracket f k).1 ∧ hi.interpret = (dyadicBracket f k).2 ∧
      (binaryDyadicBracket b δ k).gates ≤ k * binaryBisectionGateBound w := by
  have hsmall : n + k + 3 ≤ w := by
    have h := (RationalExpression.width_mono (n := n + k + 3) (show 0 ≤ 7 by decide)).trans hw
    simpa only [RationalExpression.width_zero] using h
  obtain ⟨hzero, hzv⟩ := binaryFractionZero_spec (n := w) (by omega)
  induction k with
  | zero =>
    have hh : RationalWordFits 2 (1 / 2 : ℚ) := by
      let q : ℚ := ⟨1, 2, by decide, by decide⟩
      have hq : q = 1 / 2 := (Rat.num_div_den q).symm
      rw [← hq]
      change (1 : ℕ) < 2 ^ 2 ∧ (2 : ℕ) < 2 ^ 2
      decide
    obtain ⟨hv, he⟩ := BinaryFraction.encodeRat_spec (hh.mono (by omega : 2 ≤ w))
    exact ⟨_, _, rfl, hzv, hv, hzero, he, by simp [binaryDyadicBracket]⟩
  | succ k ih =>
    let f := normalizedPivot b.interpret δ.interpret
    have hw' : RationalExpression.width (n + k + 3) 7 ≤ w :=
      (RationalExpression.width_input_mono (by omega)).trans hw
    obtain ⟨lo, hi, hv, hlo, hhi, helo, hehi, hg⟩ := ih hw' (by omega)
    obtain ⟨hbl, hbh, hbm⟩ := dyadicBracket_wordFits f k
    rw [← helo] at hbl
    rw [← hehi] at hbh
    let u := n + (k + 1) + 3
    have heM : RationalExpression.width u midpointExpr.depth ≤ w :=
      (RationalExpression.width_mono (by decide : midpointExpr.depth ≤ 7)).trans hw
    obtain ⟨t, htv, ht, hte, htg⟩ := eval_jacobiExpr_spec hlo hhi hlo
      (hbl.mono (by unfold u; omega)) (hbh.mono (by unfold u; omega)) (hbl.mono (by unfold u; omega))
      (by unfold u; omega) midpointExpr heM
    change t.interpret = (lo.interpret + hi.interpret) / 2 at hte
    rw [helo, hehi] at hte
    have htt : RationalWordFits u t.interpret := hte.symm ▸ hbm.mono (by unfold u; omega)
    have heN : RationalExpression.width u normalizedExpr.depth ≤ w :=
      (RationalExpression.width_mono (by decide : normalizedExpr.depth ≤ 7)).trans hw
    obtain ⟨r, hrv, hr, hre, hrg⟩ := eval_jacobiExpr_spec hb hd ht
      (hnb.mono (by unfold u; omega)) (hnd.mono (by unfold u; omega)) htt
      (by unfold u; omega) normalizedExpr heN
    have hre' : r.interpret = f t.interpret := by
      simpa only [RationalExpression.eval, normalizedExpr, cosineExpr, sineExpr, squareExpr, RationalOp.eval,
        normalizedPivot, rationalCos, rationalSin, pow_two, f] using hre
    obtain ⟨hcmp, hcg⟩ := binaryFractionLt_spec (binaryFractionZero w) r hzv hr
    rw [hzero, hre'] at hcmp
    have hcost : (binaryDyadicBracket b δ (k + 1)).gates ≤ (k + 1) * binaryBisectionGateBound w := by
      have hd : (midpointExpr.run (jacobiExprEnv lo hi lo)).gates +
          (normalizedExpr.run (jacobiExprEnv b δ t)).gates +
          (binaryFractionLt (binaryFractionZero w) r).gates ≤ binaryBisectionGateBound w := by
        have hcg' : (binaryFractionLt (binaryFractionZero w) r).gates = binaryComparisonGateBound w := hcg
        rw [hcg', binaryBisectionGateBound, Nat.add_mul]
        omega
      rw [Nat.succ_mul]
      simp only [binaryDyadicBracket, hv, htv, hrv]
      omega
    by_cases h : 0 < f t.interpret
    · have hc := hcmp.mpr h
      refine ⟨t, hi, ?_, ht, hhi, ?_, ?_, hcost⟩
      · simp only [binaryDyadicBracket, hv, htv, hrv, hc, if_true]
      · rw [hte] at h
        change t.interpret = (dyadicBracket f (k + 1)).1
        rwa [dyadicBracket, if_pos h]
      · rw [hte] at h
        change hi.interpret = (dyadicBracket f (k + 1)).2
        rwa [dyadicBracket, if_pos h]
    · have hc := Bool.eq_false_of_not_eq_true (fun he => h (hcmp.mp he))
      refine ⟨lo, t, ?_, hlo, ht, ?_, ?_, hcost⟩
      · simp only [binaryDyadicBracket, hv, htv, hrv, hc, Bool.false_eq_true, if_false]
      · rw [hte] at h
        change lo.interpret = (dyadicBracket f (k + 1)).1
        rwa [dyadicBracket, if_neg h]
      · rw [hte] at h
        change t.interpret = (dyadicBracket f (k + 1)).2
        rwa [dyadicBracket, if_neg h]

theorem RationalWordFits.negate_value {n : ℕ} {x : ℚ} (h : RationalWordFits n x) :
    RationalWordFits n (-x) := by
  simpa only [RationalWordFits, Rat.num_neg_eq_neg_num, Int.natAbs_neg, Rat.den_neg_eq_den] using h

theorem RationalWordFits.absolute {n : ℕ} {x : ℚ} (h : RationalWordFits n x) :
    RationalWordFits n |x| := by
  by_cases hx : 0 ≤ x
  · simpa only [abs_of_nonneg hx] using h
  · simpa only [abs_of_neg (lt_of_not_ge hx)] using h.negate_value

theorem jacobiParameter_wordFits (b δ : ℚ) (k : ℕ) :
    RationalWordFits (k + 2) (jacobiParameter b δ k) := by
  have h := (dyadicBracket_wordFits (normalizedPivot |b| |δ|) k).1
  unfold jacobiParameter
  split
  · exact h
  · exact h.negate_value

def binaryJacobiParameter {w : ℕ} (b a c : BinaryFraction w) (depth : ℕ) :
    BinaryWork (Option (BinaryFraction w)) :=
  let δ := RationalOp.sub.execute a c
  match δ.value with
  | none => ⟨none, δ.gates⟩
  | some d =>
    let bracket := binaryDyadicBracket b.absolute d.absolute depth
    match bracket.value with
    | none => ⟨none, δ.gates + bracket.gates⟩
    | some (lo, _) =>
      let sb := binaryFractionLt b (binaryFractionZero w)
      let sd := binaryFractionLt d (binaryFractionZero w)
      ⟨some (if sb.value == sd.value then lo else lo.negate),
        δ.gates + bracket.gates + sb.gates + sd.gates + 2⟩

def binaryJacobiParameterGateBound (w depth : ℕ) : ℕ :=
  registerOperationGateBound w + depth * binaryBisectionGateBound w + 2 * binaryComparisonGateBound w + 2

theorem binaryJacobiParameter_spec {w n : ℕ} (b a c : BinaryFraction w) (depth : ℕ)
    (hb : b.Valid) (ha : a.Valid) (hc : c.Valid)
    (hb' : RationalWordFits n b.interpret) (ha' : RationalWordFits n a.interpret)
    (hc' : RationalWordFits n c.interpret)
    (hw : RationalExpression.width (fractionWidth n + depth + 3) 7 ≤ w) :
    ∃ out, (binaryJacobiParameter b a c depth).value = some out ∧ out.Valid ∧
      out.interpret = jacobiParameter b.interpret (a.interpret - c.interpret) depth ∧
      (binaryJacobiParameter b a c depth).gates ≤ binaryJacobiParameterGateBound w depth := by
  have hw' : fractionWidth n + depth + 3 ≤ w := by
    have h := (RationalExpression.width_mono (n := fractionWidth n + depth + 3)
      (show 0 ≤ 7 by decide)).trans hw
    simpa only [RationalExpression.width_zero] using h
  obtain ⟨hz, hzv⟩ := binaryFractionZero_spec (n := w) (by omega)
  have hd := RationalOp.sub.eval_wordFits ha' hc'
  obtain ⟨d, hdv, hdpos, hde, hdg⟩ := RationalOp.sub.execute_spec a c ha hc (hd.mono (by omega))
  change d.interpret = a.interpret - c.interpret at hde
  have hbb : RationalWordFits (fractionWidth n) b.absolute.interpret := by
    rw [BinaryFraction.absolute_value]
    exact hb'.absolute.mono (by unfold fractionWidth; omega)
  have hdd : RationalWordFits (fractionWidth n) d.absolute.interpret := by
    rw [BinaryFraction.absolute_value, hde]
    exact hd.absolute
  obtain ⟨lo, hi, hbr, hl, _, hle, _, hbg⟩ := binaryDyadicBracket_spec b.absolute d.absolute
    (b.absolute_valid hb) (d.absolute_valid hdpos) hbb hdd depth hw
  rw [BinaryFraction.absolute_value, BinaryFraction.absolute_value] at hle
  obtain ⟨hsb, hgb⟩ := binaryFractionLt_spec b (binaryFractionZero w) hb hzv
  obtain ⟨hsd, hgd⟩ := binaryFractionLt_spec d (binaryFractionZero w) hdpos hzv
  rw [hz] at hsb hsd
  let same := (binaryFractionLt b (binaryFractionZero w)).value ==
    (binaryFractionLt d (binaryFractionZero w)).value
  have hsame : same = decide (0 ≤ b.interpret ↔ 0 ≤ d.interpret) := by
    have eb : (binaryFractionLt b (binaryFractionZero w)).value = decide (b.interpret < 0) :=
      Bool.eq_iff_iff.mpr (hsb.trans decide_eq_true_iff.symm)
    have ed : (binaryFractionLt d (binaryFractionZero w)).value = decide (d.interpret < 0) :=
      Bool.eq_iff_iff.mpr (hsd.trans decide_eq_true_iff.symm)
    unfold same
    rw [eb, ed]
    by_cases hb : b.interpret < 0 <;> by_cases hd : d.interpret < 0
    · simp [hb, hd, not_le.mpr hb, not_le.mpr hd]
    · simp [hb, hd, not_le.mpr hb, le_of_not_gt hd]
    · simp [hb, hd, le_of_not_gt hb, not_le.mpr hd]
    · simp [hb, hd, le_of_not_gt hb, le_of_not_gt hd]
  let out := if same then lo else lo.negate
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · simp only [binaryJacobiParameter, hdv, hbr, out, same]
  · unfold out
    split
    · exact hl
    · exact hl
  · unfold out jacobiParameter
    rw [hsame, ← hde]
    by_cases h : (0 ≤ b.interpret ↔ 0 ≤ d.interpret)
    · simp only [h, decide_true, if_true, hle]
    · simp only [h, decide_false, Bool.false_eq_true, if_false, BinaryFraction.negate_value, hle]
  · simp only [binaryJacobiParameter, hdv, hbr, hgb, hgd, binaryJacobiParameterGateBound,
      binaryComparisonGateBound]
    omega

def binaryJacobiCoefficients {w : ℕ} (b a c : BinaryFraction w) (depth : ℕ) :
    BinaryWork (Option (BinaryFraction w × BinaryFraction w)) :=
  let parameter := binaryJacobiParameter b a c depth
  match parameter.value with
  | none => ⟨none, parameter.gates⟩
  | some t =>
    let co := cosineExpr.run (jacobiExprEnv t t t)
    let si := sineExpr.run (jacobiExprEnv t t t)
    ⟨(·, ·) <$> co.value <*> si.value, parameter.gates + co.gates + si.gates⟩

def binaryJacobiCoefficientsGateBound (w depth : ℕ) : ℕ :=
  binaryJacobiParameterGateBound w depth + (cosineExpr.steps + sineExpr.steps) * registerOperationGateBound w

theorem binaryJacobiCoefficients_spec {w n : ℕ} (b a c : BinaryFraction w) (depth : ℕ)
    (hb : b.Valid) (ha : a.Valid) (hc : c.Valid)
    (hb' : RationalWordFits n b.interpret) (ha' : RationalWordFits n a.interpret)
    (hc' : RationalWordFits n c.interpret)
    (hw : RationalExpression.width (fractionWidth n + depth + 3) 7 ≤ w) :
    let t := jacobiParameter b.interpret (a.interpret - c.interpret) depth
    ∃ co si, (binaryJacobiCoefficients b a c depth).value = some (co, si) ∧ co.Valid ∧ si.Valid ∧
      co.interpret = rationalCos t ∧ si.interpret = rationalSin t ∧
      (binaryJacobiCoefficients b a c depth).gates ≤ binaryJacobiCoefficientsGateBound w depth := by
  obtain ⟨t, htv, ht, hte, htg⟩ := binaryJacobiParameter_spec b a c depth hb ha hc hb' ha' hc' hw
  have hft : RationalWordFits (depth + 2) t.interpret := hte.symm ▸ jacobiParameter_wordFits _ _ _
  let u := fractionWidth n + depth + 3
  have hfit : RationalWordFits u t.interpret := hft.mono (by unfold u; omega)
  have hc' : RationalExpression.width u cosineExpr.depth ≤ w :=
    (RationalExpression.width_mono (by decide : cosineExpr.depth ≤ 7)).trans hw
  have hs' : RationalExpression.width u sineExpr.depth ≤ w :=
    (RationalExpression.width_mono (by decide : sineExpr.depth ≤ 7)).trans hw
  obtain ⟨co, hcv, hco, hce, hcg⟩ := eval_jacobiExpr_spec ht ht ht hfit hfit hfit
    (by unfold u; omega) cosineExpr hc'
  obtain ⟨si, hsv, hsi, hse, hsg⟩ := eval_jacobiExpr_spec ht ht ht hfit hfit hfit
    (by unfold u; omega) sineExpr hs'
  refine ⟨co, si, ?_, hco, hsi, ?_, ?_, ?_⟩
  · simp only [binaryJacobiCoefficients, htv, hcv, hsv]
    rfl
  · simpa only [RationalExpression.eval, cosineExpr, squareExpr, RationalOp.eval, rationalCos, pow_two, hte] using hce
  · simpa only [RationalExpression.eval, sineExpr, squareExpr, RationalOp.eval, rationalSin, pow_two, hte] using hse
  · simp only [binaryJacobiCoefficients, htv, binaryJacobiCoefficientsGateBound, Nat.add_mul]
    omega

end LeanPapers.LowRankCuts
