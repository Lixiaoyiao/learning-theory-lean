import LeanPapers.LowRankCuts.RationalIntermediateBounds

/-! Canonical operand lengths inside sampled sums and finite contractions. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

def unsignedBits (n : ℕ) : ℕ := Nat.log 2 n + 1

theorem unsignedBits_spec (n : ℕ) : n < 2 ^ unsignedBits n :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem rationalSampleSum_cleared {Ω : Type*} (f : Ω → ℚ) (m : ℕ) (z : Samples Ω m)
    {D : ℤ} (hD : ∀ x, ClearsDenominator D (f x)) :
    ClearsDenominator D (rationalSampleSum f m z) := by
  induction m with
  | zero => exact ClearsDenominator.zero D
  | succ m ih => exact (hD z.1).add (ih z.2)

/-- Covers every intermediate suffix sum in the implementation, by applying
the theorem to the corresponding shorter sample tape. -/
theorem rationalSampleSum_encoding {Ω : Type*} (f : Ω → ℚ) (m : ℕ) (z : Samples Ω m)
    {D : ℤ} (hD : 0 < D) {p b : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f x)) (hmag : ∀ x, |f x| ≤ (2 : ℚ) ^ b) :
    RationalEncodingBound p (p + (unsignedBits m + b)) (rationalSampleSum f m z) := by
  have hm : (m : ℚ) ≤ (2 : ℚ) ^ unsignedBits m := by exact_mod_cast (unsignedBits_spec m).le
  apply rationalEncodingBound_of_common_den hD hcap (rationalSampleSum_cleared f m z hclear)
  rw [pow_add]
  exact (rationalSampleSum_magnitude f m z hmag).trans (mul_le_mul_of_nonneg_right hm (by positivity))

theorem rationalSampleMean_encoding {Ω : Type*} (f : Ω → ℚ) {m : ℕ} (hm : 0 < m) (z : Samples Ω m)
    {D : ℤ} (hD : 0 < D) {p b : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f x)) (hmag : ∀ x, |f x| ≤ (2 : ℚ) ^ b) :
    RationalEncodingBound (p + unsignedBits m) (p + unsignedBits m + b) (rationalSampleMean f m z) := by
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  have hM : (m : ℤ) ≤ (2 : ℤ) ^ unsignedBits m := by exact_mod_cast (unsignedBits_spec m).le
  have hc : D * m ≤ (2 : ℤ) ^ (p + unsignedBits m) := by
    rw [pow_add]
    exact mul_le_mul hcap hM hm'.le (by positivity)
  refine rationalEncodingBound_of_common_den (mul_pos hD hm') hc ?_ ?_
  · simpa only [rationalSampleMean, Int.cast_natCast] using
      (rationalSampleSum_cleared f m z hclear).div_int (m : ℤ)
  · exact rationalSampleMean_magnitude f m z (by positivity) hmag

theorem rationalMedian_operands_encoding {Ω : Type*} (f : Ω → ℚ) {m : ℕ} (hm : 0 < m)
    (b : ℕ) (z : Samples (Samples Ω m) b) {D : ℤ} (hD : 0 < D) {p q : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f x)) (hmag : ∀ x, |f x| ≤ (2 : ℚ) ^ q) :
    ∀ x ∈ (sampleValues (rationalSampleMean f m) b z).mergeSort (fun a b => decide (a ≤ b)),
      RationalEncodingBound (p + unsignedBits m) (p + unsignedBits m + q) x := by
  intro x hx
  have hx' := List.mem_mergeSort.mp hx
  have hmap := sampleValues_map id (rationalSampleMean f m) b z
  rw [Function.comp_id] at hmap
  rw [← hmap] at hx'
  obtain ⟨data, _, rfl⟩ := List.mem_map.mp hx'
  exact rationalSampleMean_encoding f hm data hD hcap hclear hmag

/-- A single comparison of fractions with bounded numerators and denominators
needs only the two cross products, each with the stated magnitude bound. -/
theorem rationalCrossProducts_encoding {a b : ℚ} {p q r s : ℕ}
    (ha : RationalEncodingBound p q a) (hb : RationalEncodingBound r s b) :
    (a.num * (b.den : ℤ)).natAbs ≤ 2 ^ (q + r) ∧
      (b.num * (a.den : ℤ)).natAbs ≤ 2 ^ (s + p) := by
  obtain ⟨had, han⟩ := ha
  obtain ⟨hbd, hbn⟩ := hb
  simp only [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
  exact ⟨Nat.mul_le_mul han hbd, Nat.mul_le_mul hbn had⟩

/-- All raw numerator and denominator values formed by a signed addition or
subtraction before reduction fit in a single extra bit past the cross products. -/
theorem rationalAddRaw_encoding {a b : ℚ} {p : ℕ}
    (ha : RationalEncodingBound p p a) (hb : RationalEncodingBound p p b) :
    let cross₁ := a.num * (b.den : ℤ)
    let cross₂ := b.num * (a.den : ℤ)
    (a.den * b.den ≤ 2 ^ (p + p)) ∧
      cross₁.natAbs ≤ 2 ^ (p + p) ∧ cross₂.natAbs ≤ 2 ^ (p + p) ∧
      (cross₁ + cross₂).natAbs ≤ 2 ^ (p + p + 1) ∧
      (cross₁ - cross₂).natAbs ≤ 2 ^ (p + p + 1) := by
  let x := a.num * (b.den : ℤ)
  let y := b.num * (a.den : ℤ)
  obtain ⟨hx, hy⟩ := rationalCrossProducts_encoding ha hb
  have hd : a.den * b.den ≤ 2 ^ (p + p) := by rw [pow_add]; exact Nat.mul_le_mul ha.1 hb.1
  refine ⟨hd, hx, hy, ?_, ?_⟩
  · exact (Int.natAbs_add_le x y).trans ((Nat.add_le_add hx hy).trans_eq (by rw [pow_succ]; omega))
  · change (x - y).natAbs ≤ _
    rw [sub_eq_add_neg]
    have h := Int.natAbs_add_le x (-y)
    rw [Int.natAbs_neg] at h
    exact h.trans ((Nat.add_le_add hx hy).trans_eq (by rw [pow_succ]; omega))

/-- All partial sums of the products in a matrix row/column contraction have
a common denominator, and their bit cap grows with the number of terms. -/
theorem rationalPartialDot_encoding {I : Type*} (S : Finset I) (f g : I → ℚ)
    {D E : ℤ} (hD : 0 < D) (hE : 0 < E) {p q u v : ℕ}
    (hDc : D ≤ (2 : ℤ) ^ p) (hEc : E ≤ (2 : ℤ) ^ q)
    (hf : ∀ i, ClearsDenominator D (f i)) (hg : ∀ i, ClearsDenominator E (g i))
    (hfmag : ∀ i ∈ S, |f i| ≤ (2 : ℚ) ^ u) (hgmag : ∀ i ∈ S, |g i| ≤ (2 : ℚ) ^ v) :
    RationalEncodingBound (p + q) (p + q + (unsignedBits S.card + (u + v))) (∑ i ∈ S, f i * g i) := by
  have hC : D * E ≤ (2 : ℤ) ^ (p + q) := by
    rw [pow_add]
    exact mul_le_mul hDc hEc hE.le (by positivity)
  refine rationalEncodingBound_of_common_den (mul_pos hD hE) hC
    (ClearsDenominator.sum S _ (fun i => (hf i).mul (hg i))) ?_
  have hcap : (S.card : ℚ) ≤ (2 : ℚ) ^ unsignedBits S.card := by
    exact_mod_cast (unsignedBits_spec S.card).le
  calc
    _ ≤ ∑ i ∈ S, |f i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, (2 : ℚ) ^ (u + v) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, pow_add]
      exact mul_le_mul (hfmag i hi) (hgmag i hi) (abs_nonneg _) (by positivity)
    _ = (S.card : ℚ) * (2 : ℚ) ^ (u + v) := by simp
    _ ≤ _ := by
      rw [pow_add (2 : ℚ) (unsignedBits S.card) (u + v)]
      exact mul_le_mul_of_nonneg_right hcap (by positivity)

end LeanPapers.LowRankCuts
