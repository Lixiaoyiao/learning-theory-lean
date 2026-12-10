import LeanPapers.LowRankCuts.TribesInterleavingLayout

/-! Explicit inverse-factorial precision threshold for Appendix F.1. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix Classical
noncomputable section

/-- At least half the native blocks split and the cut rank is at most half
the indicated binomial layer size. The actual cut then has the stated
inverse-factorial uniform squared-loss lower bound. -/
theorem tribesUnsignedComplement_layout_half_layer_lower
    {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {m w : ℕ} (layout : L ⊕ R ≃ Fin m × Fin w) (j : ℕ) (hw : 2 ≤ w) {c C : ℝ}
    (hc₀ : 0 ≤ c) (hc : c ≤ (m:ℝ)*tribesBlockProbability w)
    (hC : (m:ℝ)*tribesBlockProbability w ≤ C)
    (hs : m ≤ 2*(tribesLayoutSplit layout).card) (hj : 2*j ≤ (tribesLayoutSplit layout).card)
    (A : Matrix (Cube L) (Cube R) ℝ)
    (hr : 2*cutRank A ≤ (tribesLayoutSplit layout).card.choose j) :
    Real.exp (-11*C)*(c/16)^j/(2*(j.factorial:ℝ)) ≤
      l2Sq (fun z : Cube L × Cube R => tribesUnsignedComplement (joinCube layout z.1 z.2)-A z.1 z.2) := by
  let p := tribesBlockProbability w
  let s := (tribesLayoutSplit layout).card
  let b := ((s+1-j:ℕ):ℝ)
  let N := (s.choose j:ℝ)
  have hp : 0 < p := tribesBlockProbability_pos _
  have hlow : c/16 ≤ b*(p/4) := by
    have hb : (s:ℝ) ≤ 2*b := by
      unfold b
      exact_mod_cast (show s ≤ 2*(s+1-j) by omega)
    have hm : (m:ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast hs
    have h := mul_le_mul_of_nonneg_right (hm.trans (show (2:ℝ)*(s:ℝ) ≤ 4*b by linarith only [hb])) hp.le
    linarith only [h,hc]
  have hchoose : b^j ≤ N*(j.factorial:ℝ) := by
    unfold b N
    rw [mul_comm]
    exact_mod_cast ((Nat.pow_sub_le_descFactorial s j).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose s j))
  have hpow : (c/16)^j ≤ N*(j.factorial:ℝ)*(p/4)^j := by
    calc
      _ ≤ (b*(p/4))^j := pow_le_pow_left₀ (by positivity) hlow j
      _ = b^j*(p/4)^j := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hchoose (by positivity)
  have hfac : 0 < (j.factorial:ℝ) := by positivity
  have hrR : (2:ℝ)*(cutRank A:ℝ) ≤ N := by
    unfold N s
    exact_mod_cast hr
  calc
    _ ≤ Real.exp (-11*C)*(p/4)^j*(N/2) := by
      apply (div_le_iff₀ (mul_pos (by norm_num : 0 < (2:ℝ)) hfac)).mpr
      calc
        _ ≤ Real.exp (-11*C)*(N*(j.factorial:ℝ)*(p/4)^j) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        _ = _ := by ring
    _ ≤ Real.exp (-11*C)*(p/4)^j*(N-(cutRank A:ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hrR]) (by positivity)
    _ ≤ _ := tribesUnsignedComplement_layout_rank_tail layout j hw hC A

end
end LeanPapers.LowRankCuts
