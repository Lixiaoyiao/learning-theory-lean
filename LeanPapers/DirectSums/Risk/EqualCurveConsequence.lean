import LeanPapers.DirectSums.Risk.AnchoredEqualCurve

/-! The equal marginal curves give product risk ratios exceeding every fixed constant. -/

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- The two product risks cannot be comparable by any universal multiplicative factor. -/
theorem measuredAgnosticRisk_equalCurve_unboundedProductRatio (a : ℝ) (ha : 0 ≤ a) :
    ∃ n : ℕ, 0 < n ∧
      a * measuredAgnosticRisk (constantConcepts (Fin n → Bool) (Fin n → ℕ)) n <
        measuredAgnosticRisk (anchoredNatProduct n) n := by
  let K := 128*a*finiteAgnosticUpperConstant
  obtain ⟨m,hm⟩ := exists_nat_gt (K^2)
  let n := m+1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hK : 0 ≤ K := by unfold K finiteAgnosticUpperConstant; positivity
  have hs : K < Real.sqrt (n : ℝ) := by
    calc
      _ = Real.sqrt (K^2) := (Real.sqrt_sq hK).symm
      _ < _ := Real.sqrt_lt_sqrt (sq_nonneg _) (by unfold n; push_cast; linarith)
  have hA := (measuredAgnosticRisk_constantNat_rate n hn).2
  rw [Real.sqrt_div (by norm_num),Real.sqrt_one] at hA
  have hAprod := measuredAgnosticRisk_natConstants_product_eq n m hn
  have hB := (measuredAgnosticRisk_anchoredNatProduct n n hn hn).1
  rw [div_self hn'.ne',Real.sqrt_one,min_self,mul_one] at hB
  refine ⟨n,hn,?_⟩
  rw [hAprod]
  apply (mul_le_mul_of_nonneg_left hA ha).trans_lt
  apply lt_of_lt_of_le _ hB
  calc
    _ = (2*a*finiteAgnosticUpperConstant)/Real.sqrt (n : ℝ) := by ring
    _ < 1/64 := (div_lt_iff₀ (Real.sqrt_pos.mpr hn')).mpr (by unfold K at hs; linarith)

end LeanPapers.DirectSums.Risk
