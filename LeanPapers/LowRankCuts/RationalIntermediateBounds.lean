import LeanPapers.LowRankCuts.RationalBitBounds

/-! Canonical rational encodings at intermediate prefix and covariance states. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

theorem rationalUniformON_entry_bound {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (φ : I → Cube (Fin n) → ℚ) (hφ : UniformON (fun i => realCast (φ i)))
    (i : I) (x : Cube (Fin n)) : |φ i x| ≤ (2 : ℚ) ^ n := by
  let F := realCast (φ i)
  have ht : (Fintype.card (Cube (Fin n)) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  have h : correlation F F = 1 := by simpa using hφ i i
  unfold correlation average at h
  rw [ht, inv_mul_eq_iff_eq_mul₀ (by positivity), mul_one] at h
  have hx : F x * F x ≤ ∑ z, F z * F z :=
    Finset.single_le_sum (fun z _ => mul_self_nonneg (F z)) (Finset.mem_univ x)
  rw [h, ← pow_two] at hx
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hab : |F x| ≤ (2 : ℝ) ^ n := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [sq_abs]
    exact hx.trans (by nlinarith)
  change |(φ i x : ℝ)| ≤ (2 : ℝ) ^ n at hab
  exact_mod_cast hab

theorem sampleRationalPrefix_encoding {n K m b : ℕ} (hK : 0 < K) (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → ℚ) (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) :
    let P := j * jacobiDenominatorBits (2 * K) K
    ∀ i x, RationalEncodingBound P (P + j) ((sampleRationalPrefix n K m b order g j hj z).basis i x) := by
  dsimp only
  intro i x
  obtain ⟨D, hD, hcap, hclear⟩ := sampleRationalPrefix_common_den n K m b order g j hj z
  exact rationalEncodingBound_of_common_den hD (hcap.trans (rationalPrefixDenBound_polynomial hK j))
    (hclear i x) (rationalUniformON_entry_bound _
      (sampleRationalPrefix_ON n K m b order g j hj z) i x)

theorem rationalSampleSum_magnitude {Ω : Type*} (f : Ω → ℚ) (m : ℕ) (z : Samples Ω m)
    {A : ℚ} (hA : ∀ x, |f x| ≤ A) :
    |rationalSampleSum f m z| ≤ (m : ℚ) * A := by
  induction m with
  | zero => simp [rationalSampleSum]
  | succ m ih =>
    exact (abs_add_le _ _).trans ((add_le_add (hA z.1) (ih z.2)).trans_eq (by push_cast; ring))

theorem rationalSampleMean_magnitude {Ω : Type*} (f : Ω → ℚ) (m : ℕ) (z : Samples Ω m)
    {A : ℚ} (hA₀ : 0 ≤ A) (hA : ∀ x, |f x| ≤ A) :
    |rationalSampleMean f m z| ≤ A := by
  by_cases hm : m = 0
  · subst m
    simpa [rationalSampleMean, rationalSampleSum] using hA₀
  · have hq : 0 < (m : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [rationalSampleMean, abs_div, abs_of_pos hq, div_le_iff₀ hq, mul_comm]
    exact rationalSampleSum_magnitude _ _ _ hA

theorem rationalMedianOfMeans_magnitude {Ω : Type*} (f : Ω → ℚ) (m b : ℕ)
    (z : Samples (Samples Ω m) b) {A : ℚ} (hA₀ : 0 ≤ A) (hA : ∀ x, |f x| ≤ A) :
    |rationalMedianOfMeans f m b z| ≤ A := by
  let xs := sampleValues (rationalSampleMean f m) b z
  have hxs : ∀ v ∈ xs, |v| ≤ A := by
    induction b with
    | zero => simp [xs, sampleValues]
    | succ n ih =>
      change ∀ v ∈ rationalSampleMean f m z.1 :: sampleValues (rationalSampleMean f m) n z.2, _
      intro v hv
      rcases List.mem_cons.mp hv with he | ht
      · rw [he]
        exact rationalSampleMean_magnitude _ _ _ hA₀ hA
      · exact ih z.2 v ht
  let ys := xs.mergeSort (fun a b => decide (a ≤ b))
  change |ys.getD (xs.length / 2) 0| ≤ A
  unfold List.getD
  cases he : ys[xs.length / 2]? with
  | none => simpa using hA₀
  | some v => exact hxs v (List.mem_mergeSort.mp (List.mem_of_getElem? he))

private theorem powProductCap {a b : ℤ} {u v : ℕ} (hb : 0 ≤ b)
    (ha : a ≤ (2 : ℤ) ^ u) (h : b ≤ (2 : ℤ) ^ v) : a * b ≤ (2 : ℤ) ^ (u + v) := by
  rw [pow_add]
  exact mul_le_mul ha h hb (by positivity)

private theorem squaredPowCap {a : ℤ} {u : ℕ} (ha₀ : 0 ≤ a) (ha : a ≤ (2 : ℤ) ^ u) :
    a ^ 2 ≤ (2 : ℤ) ^ (2 * u) := by
  rw [Nat.mul_comm 2 u, pow_mul]
  exact pow_le_pow_left₀ ha₀ ha 2

/-- Entry size of the actual covariance estimate given a bounded residual and
the shared denominator from the preceding prefix. -/
theorem rationalStageCovariance_encoding {n K j m b : ℕ} (hK : 0 < K) (hm : 0 < m)
    (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℚ) (hg : IsBounded (realCast g))
    {E : ℤ} (hE : 0 < E) {u : ℕ} (hEcap : E ≤ (2 : ℤ) ^ u)
    (hEclear : ∀ x, ClearsDenominator E (g x)) (z : PrefixTape n m b j)
    (pool : CutPool n (j + 1) m b) :
    let P := 2 * u + 2 * j * jacobiDenominatorBits (2 * K) K + 1 + m
    ∀ i k, RationalEncodingBound P (P + 2 * (j + 1))
      (rationalStageCovariance order hj g (sampleRationalPrefix n K m b order g j (by omega) z) pool i k) := by
  dsimp only
  intro i k
  let p := sampleRationalPrefix n K m b order g j (by omega) z
  let Q := j * jacobiDenominatorBits (2 * K) K
  obtain ⟨D, hD, hDcap, hDclear⟩ := sampleRationalPrefix_common_den n K m b order g j (by omega) z
  have hD' : D ≤ (2 : ℤ) ^ Q := hDcap.trans (rationalPrefixDenBound_polynomial hK j)
  have hcan := rationalCandidate_ON p (sampleRationalPrefix_ON n K m b order g j (by omega) z)
  let e := cutView order (j + 1) hj
  let f := rationalSymmetricSuffix (g ∘ e) (rationalCandidate p i) (rationalCandidate p k)
  have hDφ (s : Fin (2 * retainedDimension K j)) (x : Cube (Fin (j + 1))) :
      ClearsDenominator D (rationalCandidate p s x) := by
    let q := rationalExtensionIndex _ s
    have hs : ClearsDenominator 1 (if q.2 then rationalBit (x (Fin.last j)) else 1) := by
      split
      · cases hx : x (Fin.last j)
        · simpa [rationalBit, hx] using (ClearsDenominator.one 1).neg
        · simpa [rationalBit, hx] using ClearsDenominator.one 1
      · exact ClearsDenominator.one 1
    simpa only [rationalCandidate, mul_one, q] using
      (hDclear q.1 (fun a => x a.castSucc)).mul hs
  let D' := (E * E * D * D) * 2
  have hf (t : CutSample n (j + 1)) : ClearsDenominator D' (f t) := by
    have hgg := (hEclear (e (t.2.1, t.1))).mul (hEclear (e (t.2.2, t.1)))
    have hfirst := (hgg.mul (hDφ i t.2.1)).mul (hDφ k t.2.2)
    have hsecond := (hgg.mul (hDφ k t.2.1)).mul (hDφ i t.2.2)
    exact (hfirst.add hsecond).div_int 2
  have hB (s : Fin (2 * retainedDimension K j)) (x : Cube (Fin (j + 1))) :
      |rationalCandidate p s x| ≤ (2 : ℚ) ^ (j + 1) :=
    rationalUniformON_entry_bound _ hcan s x
  have hG (x) : |g x| ≤ (1 : ℚ) := by
    have hh := hg x
    rw [realCast_apply] at hh
    exact_mod_cast hh
  let N := (2 : ℚ) ^ (j + 1)
  have hsample (t : CutSample n (j + 1)) :
      |f t| ≤ (2 : ℚ) ^ (2 * (j + 1)) := by
    have hterm (s r : Fin (2 * retainedDimension K j)) :
        |g (e (t.2.1, t.1)) * g (e (t.2.2, t.1)) * rationalCandidate p s t.2.1 *
          rationalCandidate p r t.2.2| ≤ N ^ 2 := by
      simp only [abs_mul]
      have hl := mul_le_mul (hG (e (t.2.1, t.1))) (hG (e (t.2.2, t.1))) (abs_nonneg _) (by decide)
      have hp₁ := mul_le_mul hl (hB s t.2.1) (abs_nonneg _) (by positivity)
      have hp₂ := mul_le_mul hp₁ (hB r t.2.2) (abs_nonneg _) (by positivity)
      simpa only [one_mul, pow_two, N] using hp₂
    change |(_ + _) / 2| ≤ _
    rw [abs_div, abs_of_nonneg (by decide : (0 : ℚ) ≤ 2), div_le_iff₀ (by decide : (0 : ℚ) < 2),
      Nat.mul_comm 2 (j + 1), pow_mul]
    have hs := (abs_add_le _ _).trans (add_le_add (hterm i k) (hterm k i))
    change _ ≤ N ^ 2 * 2
    exact hs.trans_eq (by ring)
  have hD'cap : D' ≤ (2 : ℤ) ^ (2 * u + 2 * Q + 1) := by
    have h2 : (2 : ℤ) ≤ 2 ^ 1 := by decide
    have ht := powProductCap (sq_nonneg D) (squaredPowCap hE.le hEcap) (squaredPowCap hD.le hD')
    have hs := powProductCap (by decide : (0 : ℤ) ≤ 2) ht h2
    convert hs using 1
    dsimp [D']
    ring
  have hmcap : (m : ℤ) ≤ (2 : ℤ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hcap : D' * m ≤ (2 : ℤ) ^ (2 * u + 2 * Q + 1 + m) :=
    powProductCap (Int.natCast_nonneg _) hD'cap hmcap
  have hD'pos : 0 < D' * m := by
    have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
    unfold D'
    positivity
  have hmedian := rationalMedianOfMeans_common_den f m b pool D' hf
  have hmag := rationalMedianOfMeans_magnitude f m b pool (by positivity) hsample
  have hc := rationalEncodingBound_of_common_den hD'pos hcap hmedian hmag
  have heq : 2 * u + 2 * Q + 1 + m =
      2 * u + 2 * j * jacobiDenominatorBits (2 * K) K + 1 + m := by dsimp [Q]; ring
  rw [heq] at hc
  exact hc

end LeanPapers.LowRankCuts
