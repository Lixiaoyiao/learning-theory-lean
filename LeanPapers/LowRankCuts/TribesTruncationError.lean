import LeanPapers.LowRankCuts.TribesSpectrum
import LeanPapers.LowRankCuts.DNFFactorBudget

/-! A uniform-in-size squared-loss approximation by truncating occurrence
inclusion–exclusion for disjoint Tribes. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
noncomputable section

def tribesActiveBlocks {m w : ℕ} (x : Cube (Fin m × Fin w)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => tribesRow x i = fun _ => true)

def tribesOccurrenceTruncation {m w : ℕ} (t : ℕ) (x : Cube (Fin m × Fin w)) : ℝ :=
  1 - 2 * degreeTruncatedProduct (fun i => -tribesBlockIndicator (tribesRow x i)) t

private theorem tribes_block_value {m w : ℕ} (x : Cube (Fin m × Fin w)) (i : Fin m) :
    tribesBlockIndicator (tribesRow x i) = if i ∈ tribesActiveBlocks x then 1 else 0 := by
  simp only [tribesBlockIndicator, tribesActiveBlocks, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem tribes_fullProduct {m w : ℕ} (x : Cube (Fin m × Fin w)) :
    tribesSigned x = 1 - 2 * ∏ i, (1 - tribesBlockIndicator (tribesRow x i)) := by
  classical
  unfold tribesSigned
  by_cases ha : ∃ i : Fin m, tribesRow x i = fun _ => true
  · rw [if_pos ha]
    obtain ⟨i,hi⟩ := ha
    have h : 1 - tribesBlockIndicator (tribesRow x i) = 0 := by simp [tribesBlockIndicator, hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h]
    ring
  · push Not at ha
    rw [if_neg (fun ⟨i,hi⟩ => ha i hi)]
    norm_num [tribesBlockIndicator, ha]

private theorem tribes_term_abs {m w : ℕ} (x : Cube (Fin m × Fin w)) (S : Finset (Fin m)) :
    |∏ i ∈ S, -tribesBlockIndicator (tribesRow x i)| = if S ⊆ tribesActiveBlocks x then 1 else 0 := by
  classical
  by_cases hs : S ⊆ tribesActiveBlocks x
  · rw [if_pos hs, Finset.abs_prod]
    exact Finset.prod_eq_one (fun i hi => by simp [tribes_block_value, hs hi])
  · rw [if_neg hs]
    obtain ⟨i, hi, hnot⟩ := Finset.not_subset.mp hs
    have hz : -tribesBlockIndicator (tribesRow x i) = 0 := by simp [tribes_block_value, hnot]
    rw [Finset.prod_eq_zero hi hz, abs_zero]

private theorem tribes_tail {m w : ℕ} (k : ℕ) (x : Cube (Fin m × Fin w)) :
    tribesSigned x - tribesOccurrenceTruncation k x =
      -2 * ∑ U ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun U => ¬ U.card ≤ k),
        ∏ i ∈ U, -tribesBlockIndicator (tribesRow x i) := by
  let f (i : Fin m) := -tribesBlockIndicator (tribesRow x i)
  let P := (Finset.univ : Finset (Fin m)).powerset
  have he : (∏ i, (1 - tribesBlockIndicator (tribesRow x i))) = ∑ U ∈ P, ∏ i ∈ U, f i := by
    simpa only [P, f, sub_eq_add_neg] using Finset.prod_one_add (f := f) (Finset.univ : Finset (Fin m))
  rw [tribes_fullProduct, he]
  have hs := Finset.sum_filter_add_sum_filter_not (s := P)
    (fun U : Finset (Fin m) => U.card ≤ k) (fun U => ∏ i ∈ U, f i)
  change (1 - 2 * ∑ U ∈ P, ∏ i ∈ U, f i) -
      (1 - 2 * ∑ U ∈ P.filter (fun U => U.card ≤ k), ∏ i ∈ U, f i) =
    -2 * ∑ U ∈ P.filter (fun U => ¬ U.card ≤ k), ∏ i ∈ U, f i
  rw [← hs]
  ring

private theorem tribes_term_abs_sum {m w : ℕ} (x : Cube (Fin m × Fin w)) :
    (∑ U ∈ (Finset.univ : Finset (Fin m)).powerset, |∏ i ∈ U, -tribesBlockIndicator (tribesRow x i)|) =
      (2:ℝ)^(tribesActiveBlocks x).card := by
  classical
  simp_rw [tribes_term_abs]
  rw [← Finset.sum_filter]
  have he : ((Finset.univ : Finset (Fin m)).powerset.filter (fun U => U ⊆ tribesActiveBlocks x)) =
      (tribesActiveBlocks x).powerset := by
    ext S
    simp
  rw [he]
  simp [Finset.card_powerset, Nat.cast_pow]

private theorem tribes_truncation_pointwise {m w : ℕ} (k : ℕ) (x : Cube (Fin m × Fin w)) :
    (tribesSigned x - tribesOccurrenceTruncation k x)^2 ≤
      (4:ℝ)*(8:ℝ)^(tribesActiveBlocks x).card / 2^(k+1) := by
  classical
  let P := (Finset.univ : Finset (Fin m)).powerset
  let omitted := P.filter (fun U => ¬ U.card ≤ k)
  let K := (tribesActiveBlocks x).card
  let f (U : Finset (Fin m)) := ∏ i ∈ U, -tribesBlockIndicator (tribesRow x i)
  rw [tribes_tail]
  change (-2 * ∑ U ∈ omitted, f U)^2 ≤ 4*8^K / 2^(k+1)
  by_cases hk : K ≤ k
  · have hz : (∑ U ∈ omitted, f U) = 0 := by
      apply Finset.sum_eq_zero
      intro U hU
      have ht : ¬ U.card ≤ k := (Finset.mem_filter.mp hU).2
      have hsub : ¬ U ⊆ tribesActiveBlocks x := fun h => ht ((Finset.card_le_card h).trans hk)
      have h := tribes_term_abs x U
      rw [if_neg hsub] at h
      exact abs_eq_zero.mp h
    rw [hz, mul_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · have hu : |∑ U ∈ omitted, f U| ≤ (2:ℝ)^K := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => abs_nonneg _)).trans_eq (tribes_term_abs_sum x)
    have hf : |(-2:ℝ) * ∑ U ∈ omitted, f U| ≤ 2*(2:ℝ)^K := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hu (by norm_num)
    calc
      _ ≤ (2*(2:ℝ)^K)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hf 2
      _ = 4*(4:ℝ)^K := by rw [mul_pow, ← pow_mul, Nat.mul_comm K 2, pow_mul]; norm_num
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity)]
        have hp : (2:ℝ)^(k+1) ≤ (2:ℝ)^K :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc
          _ ≤ 4*(4:ℝ)^K*(2:ℝ)^K := mul_le_mul_of_nonneg_left hp (by positivity)
          _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

set_option maxHeartbeats 500000 in
private theorem tribes_avg8 {m w : ℕ} :
    average (fun x : Cube (Fin m × Fin w) => (8:ℝ)^(tribesActiveBlocks x).card) =
      (1+7*tribesBlockProbability w)^m := by
  classical
  have he (x : Cube (Fin m × Fin w)) :
      (8:ℝ)^(tribesActiveBlocks x).card = ∏ i, (1+7*tribesBlockIndicator (tribesRow x i)) := by
    have hF (i : Fin m) : 1+7*tribesBlockIndicator (tribesRow x i) =
        if i ∈ tribesActiveBlocks x then (8:ℝ) else 1 := by
      rw [tribes_block_value]
      split <;> norm_num
    simp_rw [hF]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp
  simp_rw [he]
  calc
    _ = average (fun x : Fin m → Cube (Fin w) => ∏ i, (1+7*tribesBlockIndicator (x i))) :=
      average_equiv (Equiv.curry (Fin m) (Fin w) Bool) (fun x => ∏ i, (1+7*tribesBlockIndicator (x i)))
    _ = ∏ _i : Fin m, average (fun x : Cube (Fin w) => 1+7*tribesBlockIndicator x) := by
      simp only [average, Fintype.card_fun, Nat.cast_pow, ← inv_pow, Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (_ : Fin m) (x : Cube (Fin w)) =>
        1+7*tribesBlockIndicator x)]
      simp only [Finset.prod_const, Finset.card_univ]
    _ = _ := by
      have ha : average (tribesBlockIndicator (w := w)) = tribesBlockProbability w := by
        simp [average, tribesBlockIndicator, tribesBlockProbability, Fintype.card_bool]
      rw [average_add, average_const, average_const_mul, ha]
      simp

/-- An explicit approximation independent of the cut or variable order.
Only the upper balance bound `m * 2^(-w) ≤ C` is needed. -/
theorem tribesOccurrenceTruncation_squared_loss (m w k : ℕ) {C : ℝ}
    (hC : (m:ℝ)*tribesBlockProbability w ≤ C) :
    l2Sq (fun x : Cube (Fin m × Fin w) => tribesSigned x - tribesOccurrenceTruncation k x) ≤
      4*Real.exp (7*C) / 2^(k+1) := by
  have hp : 0 ≤ tribesBlockProbability w := by unfold tribesBlockProbability; positivity
  unfold l2Sq
  calc
    _ ≤ average (fun x : Cube (Fin m × Fin w) => (4:ℝ)*8^(tribesActiveBlocks x).card / 2^(k+1)) :=
      average_mono (tribes_truncation_pointwise k)
    _ = 4*(1+7*tribesBlockProbability w)^m / 2^(k+1) := by
      simp only [div_eq_mul_inv, average_mul_const, average_const_mul, tribes_avg8]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have h1 : 1+7*tribesBlockProbability w ≤ Real.exp (7*tribesBlockProbability w) := by
        linarith [Real.add_one_le_exp (7*tribesBlockProbability w)]
      exact (pow_le_pow_left₀ (by positivity) h1 _).trans (by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith))

end
end LeanPapers.LowRankCuts

