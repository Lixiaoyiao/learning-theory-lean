import LeanPapers.LowRankCuts.BinaryPrefixFeatures
import LeanPapers.LowRankCuts.BinarySampleProducts

/-! Exact shared-suffix covariance estimation on the learner's sample tape. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

theorem rationalCandidate_clears {j d : ℕ} (p : PrefixChain j d) {D : ℤ}
    (hc : ∀ i x, ClearsDenominator D (p.basis i x)) (i : Fin (2 * d)) (x : Cube (Fin (j + 1))) :
    ClearsDenominator D (rationalCandidate p i x) := by
  let q := rationalExtensionIndex d i
  have he := hc q.1 (fun k => x k.castSucc)
  have hn := he.neg
  change ClearsDenominator D (p.basis q.1 _ * (if q.2 then rationalBit (x (Fin.last j)) else 1))
  cases hq : q.2 <;> cases hx : x (Fin.last j) <;> simp_all [rationalBit]

theorem rationalCandidate_abs_eq {j d : ℕ} (p : PrefixChain j d) (i : Fin (2 * d))
    (x : Cube (Fin (j + 1))) :
    |rationalCandidate p i x| = |p.basis (rationalExtensionIndex d i).1 (fun k => x k.castSucc)| := by
  let q := rationalExtensionIndex d i
  change |p.basis q.1 _ * (if q.2 then rationalBit (x (Fin.last j)) else 1)| =
    |p.basis q.1 (fun k => x k.castSucc)|
  cases hq : q.2 <;> cases hx : x (Fin.last j) <;> simp_all [rationalBit]

def binaryCovarianceDrawOn {n j d w : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w j d)
    (i k : Fin (2 * d)) (z : CutSample n (j + 1)) : BinaryWork (BinaryFraction w) :=
  let view := cutView order (j + 1) hj
  let x := z.2.1
  let y := z.2.2
  let a := g (view (x, z.1))
  let b := g (view (y, z.1))
  let f := archive.evaluate (fun l => x l.castSucc)
  let h := archive.evaluate (fun l => y l.castSucc)
  let out := binarySuffixProduct a.value b.value (binaryCandidateFrom f.value x i)
    (binaryCandidateFrom h.value y i) (binaryCandidateFrom f.value x k) (binaryCandidateFrom h.value y k)
  ⟨out.value, a.gates + b.gates + f.gates + h.gates + 4 + out.gates⟩

def binaryCovarianceDrawGateBound (j K w G : ℕ) : ℕ :=
  2 * G + 2 * (j * prefixFeatureLevelGateBound K w) + 4 + 7 * registerOperationGateBound w

theorem binaryCovarianceDrawOn_spec {n j d w K P u U : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (g₀ : Cube (Fin n) → ℚ)
    (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (p : PrefixChain j d) (archive : BinaryPrefixArchive w j d) (ha : archive.Encodes p)
    (hp : PrefixMapBounds K P p) (hK : 0 < K)
    (z : CutSample n (j + 1))
    (hfG : ∀ x, RationalWordFits u (g₀ x)) (hfP : ∀ i x, RationalWordFits u (rationalCandidate p i x))
    (hu : 2 ≤ u) (hw : prefixFeatureRegisterWidth j K P ≤ w)
    (hw' : RationalExpression.width (fractionWidth u) 4 ≤ w)
    (hwork : ∀ x, (g x).gates ≤ U) :
    let out := binaryCovarianceDrawOn order hj g archive
    ∀ i k,
    (out i k z).value.Valid ∧
      (out i k z).value.interpret =
        rationalSymmetricSuffix (g₀ ∘ cutView order (j + 1) hj)
          (rationalCandidate p i) (rationalCandidate p k) z ∧
      (out i k z).gates ≤ binaryCovarianceDrawGateBound j K w U := by
  dsimp only
  intro i k
  let view := cutView order (j + 1) hj
  let x := z.2.1
  let y := z.2.2
  let a := g (view (x, z.1))
  let b := g (view (y, z.1))
  let f := archive.evaluate (fun l => x l.castSucc)
  let h := archive.evaluate (fun l => y l.castSucc)
  have hf := BinaryPrefixArchive.evaluate_spec ha hp hK (fun l => x l.castSucc) hw
  have hh := BinaryPrefixArchive.evaluate_spec ha hp hK (fun l => y l.castSucc) hw
  have hx (i : Fin (2 * d)) := binaryCandidateFrom_spec p f.value x (fun i => (hf.1 i).1) (fun i => (hf.1 i).2) i
  have hy (i : Fin (2 * d)) := binaryCandidateFrom_spec p h.value y (fun i => (hh.1 i).1) (fun i => (hh.1 i).2) i
  have ha := hG (view (x, z.1))
  have hb := hG (view (y, z.1))
  let out := binarySuffixProduct a.value b.value (binaryCandidateFrom f.value x i)
    (binaryCandidateFrom h.value y i) (binaryCandidateFrom f.value x k) (binaryCandidateFrom h.value y k)
  obtain ⟨hov, hoe, hog⟩ := binarySuffixProduct_spec a.value b.value
    (binaryCandidateFrom f.value x i) (binaryCandidateFrom h.value y i)
    (binaryCandidateFrom f.value x k) (binaryCandidateFrom h.value y k)
    ha.1 hb.1 (hx i).1 (hy i).1 (hx k).1 (hy k).1
    (ha.2.symm ▸ hfG _) (hb.2.symm ▸ hfG _) ((hx i).2.symm ▸ hfP i x) ((hy i).2.symm ▸ hfP i y)
    ((hx k).2.symm ▸ hfP k x) ((hy k).2.symm ▸ hfP k y) hu hw'
  refine ⟨hov, ?_, ?_⟩
  · rw [ha.2, hb.2, (hx i).2, (hy i).2, (hx k).2, (hy k).2] at hoe
    exact hoe
  · change a.gates + b.gates + f.gates + h.gates + 4 + out.gates ≤ _
    have ha' : a.gates ≤ U := hwork _
    have hb' : b.gates ≤ U := hwork _
    have hf' : f.gates ≤ j * prefixFeatureLevelGateBound K w := hf.2.1
    have hh' : h.gates ≤ j * prefixFeatureLevelGateBound K w := hh.2.1
    exact (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha' hb')
      hf') hh') 4) hog).trans_eq (by unfold binaryCovarianceDrawGateBound; ring)

def binaryStageCovarianceOn {n j d w m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w j d)
    (pool : CutPool n (j + 1) m b) :
    BinaryWork (BinaryMatrix (2 * d) (2 * d) w) :=
  let table := Vector.ofFn fun i => Vector.ofFn fun k =>
    binaryMedianOfSampledWork w (binaryCovarianceDrawOn order hj g archive i k) m b pool
  let entries (i k : Fin (2 * d)) := (table.get i).get k
  ⟨fun i k => (entries i k).value, ∑ i, ∑ k, (entries i k).gates⟩

theorem binaryStageCovarianceOn_spec {n j d w m b K P u U : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (g₀ : Cube (Fin n) → ℚ)
    (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (p : PrefixChain j d) (archive : BinaryPrefixArchive w j d) (ha : archive.Encodes p)
    (hp : PrefixMapBounds K P p) (hK : 0 < K)
    (pool : CutPool n (j + 1) m b) (hm : 0 < m)
    (hfG : ∀ x, RationalWordFits u (g₀ x)) (hfP : ∀ i x, RationalWordFits u (rationalCandidate p i x))
    (hu : 2 ≤ u) (hw : prefixFeatureRegisterWidth j K P ≤ w)
    (hw' : RationalExpression.width (fractionWidth u) 4 ≤ w)
    (hwork : ∀ x, (g x).gates ≤ U)
    {D : ℤ} (hD : 0 < D) {e v : ℕ} (hcap : D ≤ (2 : ℤ) ^ e)
    (hclear : ∀ i k z, ClearsDenominator D (rationalSymmetricSuffix (g₀ ∘ cutView order (j + 1) hj)
      (rationalCandidate p i) (rationalCandidate p k) z))
    (hmag : ∀ i k z, |rationalSymmetricSuffix (g₀ ∘ cutView order (j + 1) hj)
      (rationalCandidate p i) (rationalCandidate p k) z| ≤ (2 : ℚ) ^ v)
    (hmean : e + (unsignedBits m + v) + 1 ≤ w) :
    (binaryStageCovarianceOn order hj g archive pool).value.Represents (rationalStageCovariance order hj g₀ p pool) ∧
      (binaryStageCovarianceOn order hj g archive pool).gates ≤
        (2 * d) ^ 2 * binaryMedianSampledWorkGateBound w m b (binaryCovarianceDrawGateBound j K w U) := by
  let G := binaryCovarianceDrawGateBound j K w U
  let view := cutView order (j + 1) hj
  let f (i k : Fin (2 * d)) := rationalSymmetricSuffix (g₀ ∘ view) (rationalCandidate p i) (rationalCandidate p k)
  have hh (i k : Fin (2 * d)) :=
    binaryMedianOfSampledWork_spec w (binaryCovarianceDrawOn order hj g archive i k) (f i k)
      (fun z => (binaryCovarianceDrawOn_spec order hj g g₀ hG p archive ha hp hK z hfG hfP hu hw hw' hwork i k).1)
      (fun z => (binaryCovarianceDrawOn_spec order hj g g₀ hG p archive ha hp hK z hfG hfP hu hw hw' hwork i k).2.1)
      hm b pool hD hcap (hclear i k) (hmag i k) hmean G
      (fun z => (binaryCovarianceDrawOn_spec order hj g g₀ hG p archive ha hp hK z hfG hfP hu hw hw' hwork i k).2.2)
  have hget {l : ℕ} {T : Type} (f : Fin l → T) (i : Fin l) : (Vector.ofFn f).get i = f i :=
    Vector.getElem_ofFn i.isLt
  constructor
  · constructor
    · intro i k
      simpa only [binaryStageCovarianceOn, hget] using (hh i k).1
    · intro i k
      simpa only [binaryStageCovarianceOn, hget, rationalStageCovariance, f, view] using (hh i k).2.1
  · simp only [binaryStageCovarianceOn, hget]
    calc
      _ ≤ ∑ _i : Fin (2 * d), ∑ _k : Fin (2 * d), binaryMedianSampledWorkGateBound w m b G := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro k _
        exact (hh i k).2.2
      _ = _ := by simp [G]; ring

def covarianceDenExponent (K j u : ℕ) : ℕ :=
  2 * u + 2 * (j * jacobiDenominatorBits (2 * K) K) + 1

def binaryCovarianceRegisterWidth (j K u m : ℕ) : ℕ :=
  let P := jacobiDenominatorBits (2 * K) K
  let W := 2 + u + j * P + (j + 1)
  prefixFeatureRegisterWidth j K P +
    RationalExpression.width (fractionWidth W) 4 +
    (covarianceDenExponent K j u + (unsignedBits m + 2 * (j + 1)) + 1)

theorem binarySampledCovarianceOn_polynomial {n j K w m b U : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (g₀ : Cube (Fin n) → ℚ)
    (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hm : 0 < m)
    (z : PrefixTape n m b j) (pool : CutPool n (j + 1) m b) (hgates : ∀ x, (g x).gates ≤ U)
    {E : ℤ} (hE : 0 < E) {u : ℕ} (hcap : E ≤ (2 : ℤ) ^ u)
    (hclear : ∀ x, ClearsDenominator E (g₀ x)) (hw : binaryCovarianceRegisterWidth j K u m ≤ w)
    (archive : BinaryPrefixArchive w j (retainedDimension K j))
    (ha : archive.Encodes (sampleRationalPrefix n K m b order g₀ j hj.le z)) :
    let p := sampleRationalPrefix n K m b order g₀ j hj.le z
    let cov := rationalStageCovariance order hj g₀ p pool
    let out := binaryStageCovarianceOn order hj g archive pool
    out.value.Represents cov ∧
      out.gates ≤ (2 * K) ^ 2 * binaryMedianSampledWorkGateBound w m b (binaryCovarianceDrawGateBound j K w U) ∧
      ∃ F : ℤ, 0 < F ∧ F ≤ (2 : ℤ) ^ (covarianceDenExponent K j u + unsignedBits m) ∧
        (∀ i k, ClearsDenominator F (cov i k)) ∧
        (∀ i k, |cov i k| ≤ (2 : ℚ) ^ (2 * (j + 1))) := by
  let p := sampleRationalPrefix n K m b order g₀ j hj.le z
  let P := jacobiDenominatorBits (2 * K) K
  let W := 2 + u + j * P + (j + 1)
  let view := cutView order (j + 1) hj
  let f (i k : Fin (2 * retainedDimension K j)) :=
    rationalSymmetricSuffix (g₀ ∘ view) (rationalCandidate p i) (rationalCandidate p k)
  obtain ⟨D, hD, hDc, hφc⟩ := sampleRationalPrefix_common_den n K m b order g₀ j hj.le z
  have hD' : D ≤ (2 : ℤ) ^ (j * P) := hDc.trans (rationalPrefixDenBound_polynomial hK j)
  have hcan := rationalCandidate_ON p (sampleRationalPrefix_ON n K m b order g₀ j hj.le z)
  have hmφ (i : Fin (2 * retainedDimension K j)) (x : Cube (Fin (j + 1))) :
      |rationalCandidate p i x| ≤ (2 : ℚ) ^ (j + 1) := rationalUniformON_entry_bound _ hcan i x
  have hcg (x : Cube (Fin n)) : RationalWordFits W (g₀ x) := by
    have h := rationalEncodingBound_of_common_den hE hcap (hclear x) (b := 0)
      (by simpa only [pow_zero] using hg x)
    exact h.wordFits_of_le (by unfold W; omega) (by unfold W; omega)
  have hcφ (i : Fin (2 * retainedDimension K j)) (x : Cube (Fin (j + 1))) :
      RationalWordFits W (rationalCandidate p i x) := by
    have h := rationalEncodingBound_of_common_den hD hD' (rationalCandidate_clears p hφc i x) (hmφ i x)
    exact h.wordFits_of_le (by unfold W; omega) (by unfold W; omega)
  let F := (E * E * D * D) * 2
  have hF : 0 < F := by unfold F; positivity
  have hFc : F ≤ (2 : ℤ) ^ covarianceDenExponent K j u := by
    have h2 : (2 : ℤ) ≤ 2 ^ 1 := by decide
    have hc₁ := mul_le_mul hcap hcap hE.le (by positivity : 0 ≤ (2 : ℤ) ^ u)
    have hc₂ := mul_le_mul hc₁ hD' hD.le (by positivity)
    have hc₃ := mul_le_mul hc₂ hD' hD.le (by positivity)
    have h := mul_le_mul hc₃ h2 (by decide : (0 : ℤ) ≤ 2) (by positivity)
    unfold covarianceDenExponent
    change F ≤ (2 : ℤ) ^ (2 * u + 2 * (j * P) + 1)
    rw [show 2 * u + 2 * (j * P) + 1 = u + u + j * P + j * P + 1 by omega]
    simpa only [pow_add] using h
  have hfc (i k : Fin (2 * retainedDimension K j)) (s : CutSample n (j + 1)) :
      ClearsDenominator F (f i k s) := by
    have hgg := (hclear (view (s.2.1, s.1))).mul (hclear (view (s.2.2, s.1)))
    have hfirst := (hgg.mul (rationalCandidate_clears p hφc i s.2.1)).mul (rationalCandidate_clears p hφc k s.2.2)
    have hsecond := (hgg.mul (rationalCandidate_clears p hφc k s.2.1)).mul (rationalCandidate_clears p hφc i s.2.2)
    exact (hfirst.add hsecond).div_int 2
  have hfm (i k : Fin (2 * retainedDimension K j)) (s : CutSample n (j + 1)) :
      |f i k s| ≤ (2 : ℚ) ^ (2 * (j + 1)) := by
    let B := (2 : ℚ) ^ (j + 1)
    have hterm (i k : Fin (2 * retainedDimension K j)) :
        |g₀ (view (s.2.1, s.1)) * g₀ (view (s.2.2, s.1)) * rationalCandidate p i s.2.1 *
          rationalCandidate p k s.2.2| ≤ B ^ 2 := by
      simp only [abs_mul]
      have h := mul_le_mul (hg (view (s.2.1, s.1))) (hg (view (s.2.2, s.1))) (abs_nonneg _) (by decide)
      have h' := mul_le_mul h (hmφ i s.2.1) (abs_nonneg _) (by positivity)
      have h'' := mul_le_mul h' (hmφ k s.2.2) (abs_nonneg _) (by positivity)
      simpa only [one_mul, pow_two, B] using h''
    change |(_ + _) / 2| ≤ _
    rw [abs_div, abs_of_nonneg (by decide : (0 : ℚ) ≤ 2), div_le_iff₀ (by decide : (0 : ℚ) < 2),
      Nat.mul_comm 2 (j + 1), pow_mul]
    change _ ≤ B ^ 2 * 2
    exact ((abs_add_le _ _).trans (add_le_add (hterm i k) (hterm k i))).trans_eq (by ring)
  have hw₁ : prefixFeatureRegisterWidth j K P ≤ w := by
    dsimp only [binaryCovarianceRegisterWidth, P] at hw ⊢
    omega
  have hw₂ : RationalExpression.width (fractionWidth W) 4 ≤ w := by
    dsimp only [binaryCovarianceRegisterWidth, W, P] at hw ⊢
    omega
  have hw₃ : covarianceDenExponent K j u + (unsignedBits m + 2 * (j + 1)) + 1 ≤ w := by
    dsimp only [binaryCovarianceRegisterWidth] at hw
    omega
  obtain ⟨hval, hcost⟩ := binaryStageCovarianceOn_spec order hj g g₀ hG p archive ha
    (sampleRationalPrefix_mapBounds hK order g₀ j hj.le z) hK pool hm hcg hcφ
    (by unfold W; omega) hw₁ hw₂ hgates hF hFc hfc hfm hw₃
  have hdim := retainedDimension_bound hK j
  refine ⟨hval, hcost.trans ?_, F * m, ?_, ?_, ?_, ?_⟩
  · gcongr
  · positivity
  · rw [pow_add]
    have hmc : (m : ℤ) ≤ 2 ^ unsignedBits m := by exact_mod_cast (unsignedBits_spec m).le
    exact mul_le_mul hFc hmc (by positivity) (by positivity)
  · intro i k
    exact rationalMedianOfMeans_common_den (f i k) m b pool F (hfc i k)
  · intro i k
    exact rationalMedianOfMeans_magnitude (f i k) m b pool (by positivity) (hfm i k)

def binaryStageCovariance {n j d w m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (p : PrefixChain j d) (pool : CutPool n (j + 1) m b) :
    BinaryWork (BinaryMatrix (2 * d) (2 * d) w) :=
  binaryStageCovarianceOn order hj g (BinaryPrefixArchive.encode w p) pool

theorem binarySampledCovariance_polynomial {n j K w m b U : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (g₀ : Cube (Fin n) → ℚ)
    (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hm : 0 < m)
    (z : PrefixTape n m b j) (pool : CutPool n (j + 1) m b) (hgates : ∀ x, (g x).gates ≤ U)
    {E : ℤ} (hE : 0 < E) {u : ℕ} (hcap : E ≤ (2 : ℤ) ^ u)
    (hclear : ∀ x, ClearsDenominator E (g₀ x)) (hw : binaryCovarianceRegisterWidth j K u m ≤ w) :
    let p := sampleRationalPrefix n K m b order g₀ j hj.le z
    let cov := rationalStageCovariance order hj g₀ p pool
    let out := binaryStageCovariance order hj g p pool
    out.value.Represents cov ∧
      out.gates ≤ (2 * K) ^ 2 * binaryMedianSampledWorkGateBound w m b (binaryCovarianceDrawGateBound j K w U) ∧
      ∃ F : ℤ, 0 < F ∧ F ≤ (2 : ℤ) ^ (covarianceDenExponent K j u + unsignedBits m) ∧
        (∀ i k, ClearsDenominator F (cov i k)) ∧
        (∀ i k, |cov i k| ≤ (2 : ℚ) ^ (2 * (j + 1))) := by
  have hw' : prefixFeatureRegisterWidth j K (jacobiDenominatorBits (2 * K) K) ≤ w := by
    dsimp only [binaryCovarianceRegisterWidth] at hw
    omega
  exact binarySampledCovarianceOn_polynomial order hj g g₀ hG hg hK hm z pool hgates hE hcap hclear hw _
    (BinaryPrefixArchive.encode_spec (sampleRationalPrefix_mapBounds hK order g₀ j hj.le z) hw')

end LeanPapers.LowRankCuts
