import LeanPapers.DirectSums.Risk.Insertion

/-! Finite iid counting bound for harvesting examples in a comparator residual. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {A : Type*} [Fintype A]

/-- Count observations in the given event. -/
def iidEventCount {n : ℕ} (R : A → Prop) (s : Fin n → A) : ℝ := ∑ i, if R (s i) then 1 else 0

private theorem iid_centered_sum_square (p : Law A) (f : A → ℝ) (hf : p.expect f = 0) (n : ℕ) :
    (Law.pi (fun _ : Fin n => p)).expect (fun s => (∑ i, f (s i)) ^ 2) = (n : ℝ) * p.expect (fun a => f a ^ 2) := by
  have hsingle (v : ℝ) : p.expect (fun a => (f a + v) ^ 2) = p.expect (fun a => f a ^ 2) + v ^ 2 := by
    have hsq : (fun a => (f a + v) ^ 2) = (fun a => f a ^ 2 + (2 * v) * f a + v ^ 2) := by
      funext a
      ring
    rw [hsq, Law.expect_add, Law.expect_add, Law.expect_mul_left, hf, mul_zero, add_zero, Law.expect_const]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Law.expect_iid_insert p 0]
    simp_rw [Fin.sum_univ_succ, Fin.insertNth_apply_same,
      ← Fin.succAbove_zero, Fin.insertNth_apply_succAbove, hsingle, Law.expect_add, Law.expect_const, ih]
    push_cast
    ring

theorem iidEventCount_variance (p : Law A) (R : A → Prop) (n : ℕ) :
    (Law.pi (fun _ : Fin n => p)).expect (fun s =>
      (iidEventCount R s - (n : ℝ) * p.expect (fun a => if R a then 1 else 0)) ^ 2) =
      (n : ℝ) * p.expect (fun a => if R a then 1 else 0) * (1 - p.expect (fun a => if R a then 1 else 0)) := by
  let I : A → ℝ := fun a => if R a then 1 else 0
  let u := p.expect I
  let f (a : A) : ℝ := I a - u
  have hmean : p.expect f = 0 := by
    change p.expect (fun a => I a - u) = 0
    rw [Law.expect_sub, Law.expect_const, sub_self]
  have hsum (s : Fin n → A) : (∑ i, f (s i)) = iidEventCount R s - (n : ℝ) * u := by
    simp [f, I, iidEventCount, Finset.sum_sub_distrib, nsmul_eq_mul]
  have hsq : p.expect (fun a => f a ^ 2) = u * (1 - u) := by
    have hpoint : (fun a => f a ^ 2) = (fun a => I a - (2 * u) * I a + u ^ 2) := by
      funext a
      by_cases h : R a
      · simp [f, I, h]
        ring
      · simp [f, I, h]
    rw [hpoint, Law.expect_add, Law.expect_sub, Law.expect_mul_left, Law.expect_const]
    change u - 2 * u * u + u ^ 2 = _
    ring
  simpa only [hsum, hsq, mul_assoc] using iid_centered_sum_square p f hmean n

/-- A lower-tail bound for the event count, valid whenever the target is below its mean. -/
theorem iidEventCount_lower_tail_le (p : Law A) (R : A → Prop) (n : ℕ) {threshold : ℝ}
    (hgap : threshold < (n : ℝ) * p.expect (fun a => if R a then 1 else 0)) :
    (Law.pi (fun _ : Fin n => p)).expect (fun s => if iidEventCount R s < threshold then 1 else 0) ≤
      ((n : ℝ) * p.expect (fun a => if R a then 1 else 0)) /
        (((n : ℝ) * p.expect (fun a => if R a then 1 else 0)) - threshold) ^ 2 := by
  let I : A → ℝ := fun a => if R a then 1 else 0
  let u := p.expect I
  let μ := (n : ℝ) * u
  let Q := Law.pi (fun _ : Fin n => p)
  let gap := μ - threshold
  have hpos : 0 < gap := sub_pos.mpr hgap
  have hsq : 0 < gap ^ 2 := by positivity
  have hpoint (s : Fin n → A) : (gap ^ 2) * (if iidEventCount R s < threshold then (1 : ℝ) else 0) ≤
      (iidEventCount R s - μ) ^ 2 := by
    by_cases hs : iidEventCount R s < threshold
    · simp only [if_pos hs, mul_one]
      have hdiff : gap ≤ μ - iidEventCount R s := sub_le_sub_left hs.le _
      nlinarith [sq_nonneg (μ - iidEventCount R s - gap), mul_nonneg hpos.le (sub_nonneg.mpr hdiff)]
    · simp only [if_neg hs, mul_zero, sq_nonneg]
  have he := Q.expect_mono hpoint
  rw [Law.expect_mul_left, iidEventCount_variance] at he
  have hu : 0 ≤ u := p.expect_nonneg _ (fun a => by unfold I; split <;> norm_num)
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  apply (le_div_iff₀ hsq).mpr
  rw [mul_comm]
  exact he.trans (by change μ * (1 - u) ≤ μ; nlinarith)

/-- The residual-candidate block misses the required count with probability at most `1/16`
when its expected count is at least 64 and at least twice the desired count. -/
theorem iidEventCount_lower_tail_le_one_sixteenth (p : Law A) (R : A → Prop) (n : ℕ) (s : ℝ)
    (hmean : 64 ≤ (n : ℝ) * p.expect (fun a => if R a then 1 else 0))
    (hblock : 2 * s ≤ (n : ℝ) * p.expect (fun a => if R a then 1 else 0)) :
    (Law.pi (fun _ : Fin n => p)).expect (fun z => if iidEventCount R z < s then 1 else 0) ≤ (1 / 16 : ℝ) := by
  let μ := (n : ℝ) * p.expect (fun a => if R a then 1 else 0)
  have hgap : s < μ := by change 64 ≤ μ at hmean; change 2 * s ≤ μ at hblock; linarith
  apply (iidEventCount_lower_tail_le p R n hgap).trans
  change μ / (μ - s) ^ 2 ≤ (1 / 16 : ℝ)
  apply (div_le_iff₀ (pow_pos (sub_pos.mpr hgap) _)).mpr
  have hg : μ / 2 ≤ μ - s := by change 2 * s ≤ μ at hblock; linarith
  have hμ : 0 ≤ μ := by change 64 ≤ μ at hmean; linarith
  have hsq : (μ / 2) ^ 2 ≤ (μ - s) ^ 2 := pow_le_pow_left₀ (by positivity) hg _
  have hmain : 64 * μ ≤ μ ^ 2 := by change 64 ≤ μ at hmean; nlinarith [mul_nonneg (sub_nonneg.mpr hmean) hμ]
  nlinarith

end LeanPapers.DirectSums.Risk
