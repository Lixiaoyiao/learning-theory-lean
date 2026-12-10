import LeanPapers.LowRankCuts.BinaryCovariance

/-! Binary replay of the sampled terminal coefficients. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

def binaryTerminalFeatureOn {n r w : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (archive : BinaryPrefixArchive w n r) (i : Fin (2 * r))
    (x : Cube (Fin (n + 1))) : BinaryWork (BinaryFraction w) :=
  let a := (fullPrefixEquiv order).symm x
  let prev := archive.evaluate (fun k => a k.castSucc)
  ⟨binaryCandidateFrom prev.value a i, prev.gates + 1⟩

theorem binaryTerminalFeatureOn_spec {n r w K P : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (p : PrefixChain n r) (archive : BinaryPrefixArchive w n r) (ha : archive.Encodes p)
    (hp : PrefixMapBounds K P p) (hK : 0 < K) (i : Fin (2 * r))
    (x : Cube (Fin (n + 1))) (hw : prefixFeatureRegisterWidth n K P ≤ w) :
    (binaryTerminalFeatureOn order archive i x).value.Valid ∧
      (binaryTerminalFeatureOn order archive i x).value.interpret = rationalTerminalBasis order p i x ∧
      (binaryTerminalFeatureOn order archive i x).gates ≤ n * prefixFeatureLevelGateBound K w + 1 := by
  let a := (fullPrefixEquiv order).symm x
  let prev := archive.evaluate (fun k => a k.castSucc)
  have hs := BinaryPrefixArchive.evaluate_spec ha hp hK (fun k => a k.castSucc) hw
  obtain ⟨hv, he⟩ := binaryCandidateFrom_spec p prev.value a (fun k => (hs.1 k).1) (fun k => (hs.1 k).2) i
  exact ⟨hv, he, Nat.add_le_add_right hs.2.1 _⟩

def binaryTerminalCoefficientsOn {n r w : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w n r)
    (m b : ℕ) (tape : Samples (Samples (Cube (Fin (n + 1))) m) b) :
    BinaryWork (Vector (BinaryFraction w) (2 * r)) :=
  let results := Vector.ofFn fun i => binaryMedianOfSampledWork w
    (fun x => binaryProductWork (g x) (binaryTerminalFeatureOn order archive i x)) m b tape
  ⟨Vector.ofFn (fun i => (results.get i).value), ∑ i, (results.get i).gates⟩

def binaryTerminalCoefficientWidth (n K u m : ℕ) : ℕ :=
  let P := jacobiDenominatorBits (2 * K) K
  prefixFeatureRegisterWidth n K P + (u + n * P + (unsignedBits m + (n + 1)) + 1)

def binaryTerminalDrawGateBound (n K w G : ℕ) : ℕ :=
  G + (n * prefixFeatureLevelGateBound K w + 1) + registerOperationGateBound w

theorem binaryTerminalCoefficientsOn_polynomial {n K c d m b w G : ℕ}
    (order : Equiv.Perm (Fin (n + 1))) (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w))
    (g₀ : Cube (Fin (n + 1)) → ℚ) (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hm : 0 < m)
    (hgate : ∀ x, (g x).gates ≤ G)
    (z : PrefixTape (n + 1) c d n) (tape : Samples (Samples (Cube (Fin (n + 1))) m) b)
    {D : ℤ} (hD : 0 < D) {u : ℕ} (hcap : D ≤ (2 : ℤ) ^ u) (hclear : ∀ x, ClearsDenominator D (g₀ x))
    (hw : binaryTerminalCoefficientWidth n K u m ≤ w)
    (archive : BinaryPrefixArchive w n (retainedDimension K n))
    (ha : archive.Encodes (sampleRationalPrefix (n + 1) K c d order g₀ n (Nat.le_succ n) z)) :
    let p := sampleRationalPrefix (n + 1) K c d order g₀ n (Nat.le_succ n) z
    let φ := rationalTerminalBasis order p
    let work := binaryTerminalCoefficientsOn order g archive m b tape
    let co (i : Fin (2 * retainedDimension K n)) := rationalMedianOfMeans (fun x => g₀ x * φ i x) m b tape
    (∀ i, (work.value.get i).Valid ∧ (work.value.get i).interpret = co i) ∧
      work.gates ≤ (2 * K) * binaryMedianSampledWorkGateBound w m b (binaryTerminalDrawGateBound n K w G) ∧
      ∃ E : ℤ, 0 < E ∧ E ≤ (2 : ℤ) ^ (u + n * jacobiDenominatorBits (2 * K) K + unsignedBits m) ∧
        ∀ i, ClearsDenominator E (co i) ∧ |co i| ≤ (2 : ℚ) ^ (n + 1) := by
  let p := sampleRationalPrefix (n + 1) K c d order g₀ n (Nat.le_succ n) z
  let φ := rationalTerminalBasis order p
  let P := jacobiDenominatorBits (2 * K) K
  let q := u + n * P
  let v := n + 1
  let m0 := 2 * retainedDimension K n
  let f (i : Fin m0) := fun x => g₀ x * φ i x
  obtain ⟨E, hE, hEc, hec⟩ := sampleRationalPrefix_common_den (n + 1) K c d order g₀ n (Nat.le_succ n) z
  have hE' : E ≤ (2 : ℤ) ^ (n * P) := hEc.trans (rationalPrefixDenBound_polynomial hK n)
  have hDE : D * E ≤ (2 : ℤ) ^ q := by
    unfold q
    rw [pow_add]
    exact mul_le_mul hcap hE' hE.le (by positivity)
  have hDpos := mul_pos hD hE
  have hcan := rationalCandidate_ON p (sampleRationalPrefix_ON (n + 1) K c d order g₀ n (Nat.le_succ n) z)
  have hcm (i : Fin m0) (x : Cube (Fin (n + 1))) : |f i x| ≤ (2 : ℚ) ^ v := by
    have hc := rationalUniformON_entry_bound _ hcan i ((fullPrefixEquiv order).symm x)
    change |g₀ x * rationalCandidate p i ((fullPrefixEquiv order).symm x)| ≤ _
    rw [abs_mul, ← one_mul ((2 : ℚ) ^ v)]
    exact mul_le_mul (hg x) hc (abs_nonneg _) (by decide)
  have hcc (i : Fin m0) (x : Cube (Fin (n + 1))) : ClearsDenominator (D * E) (f i x) :=
    (hclear x).mul (rationalCandidate_clears p hec _ _)
  have hwp : prefixFeatureRegisterWidth n K P ≤ w := by
    dsimp only [binaryTerminalCoefficientWidth, P] at hw ⊢
    omega
  have hws : q + (unsignedBits m + v) + 1 ≤ w := by
    dsimp only [binaryTerminalCoefficientWidth, q, P, v] at hw ⊢
    omega
  have hp := sampleRationalPrefix_mapBounds hK order g₀ n (Nat.le_succ n) z
  let fbin (i : Fin m0) (x : Cube (Fin (n + 1))) :=
    binaryProductWork (g x) (binaryTerminalFeatureOn order archive i x)
  have hdraw (i : Fin m0) (x : Cube (Fin (n + 1))) :
      (fbin i x).value.Valid ∧ (fbin i x).value.interpret = f i x ∧
        (fbin i x).gates ≤ binaryTerminalDrawGateBound n K w G := by
    let feature := binaryTerminalFeatureOn order archive i x
    obtain ⟨hφv, hφe, hφg⟩ := binaryTerminalFeatureOn_spec order p archive ha hp hK i x hwp
    have heq : (g x).value.interpret * feature.value.interpret = f i x := by
      rw [(hG x).2, show feature.value.interpret = _ from hφe]
    have hfit : RationalWordFits w ((g x).value.interpret * feature.value.interpret) := by
      rw [heq]
      exact (rationalEncodingBound_of_common_den hDpos hDE (hcc i x) (hcm i x)).wordFits_of_le
        (by omega) (by omega)
    obtain ⟨hv, he, hg⟩ := binaryProductWork_spec (g x) feature (hG x).1 hφv hfit
    exact ⟨hv, he.trans heq, hg.trans (Nat.add_le_add_right (Nat.add_le_add (hgate x) hφg) _)⟩
  let T := binaryTerminalDrawGateBound n K w G
  have hs (i : Fin m0) := binaryMedianOfSampledWork_spec w (fbin i) (f i)
    (fun x => (hdraw i x).1) (fun x => (hdraw i x).2.1) hm b tape hDpos hDE (hcc i) (hcm i) hws
    T (fun x => (hdraw i x).2.2)
  have hget {l : ℕ} {T : Type} (f : Fin l → T) (i : Fin l) : (Vector.ofFn f).get i = f i :=
    Vector.getElem_ofFn i.isLt
  refine ⟨?_, ?_, D * E * m, ?_, ?_, ?_⟩
  · intro i
    simpa only [binaryTerminalCoefficientsOn, hget, fbin] using And.intro (hs i).1 (hs i).2.1
  · simp only [binaryTerminalCoefficientsOn, hget]
    change (∑ i : Fin m0, (binaryMedianOfSampledWork w (fbin i) m b tape).gates) ≤ _
    have hdim : m0 ≤ 2 * K := Nat.mul_le_mul_left _ (retainedDimension_bound hK n)
    calc
      _ ≤ ∑ _i : Fin m0, binaryMedianSampledWorkGateBound w m b T := by
        apply Finset.sum_le_sum
        intro i _
        exact (hs i).2.2
      _ ≤ _ := by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
        Nat.mul_le_mul_right (binaryMedianSampledWorkGateBound w m b T) hdim
  · positivity
  · rw [pow_add]
    have hm' : (m : ℤ) ≤ 2 ^ unsignedBits m := by exact_mod_cast (unsignedBits_spec m).le
    exact mul_le_mul hDE hm' (by positivity) (by positivity)
  · intro i
    exact ⟨rationalMedianOfMeans_common_den (f i) m b tape _ (hcc i),
      rationalMedianOfMeans_magnitude (f i) m b tape (by positivity) (hcm i)⟩

def binaryTerminalCoefficients {n r w : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w)) (p : PrefixChain n r)
    (m b : ℕ) (tape : Samples (Samples (Cube (Fin (n + 1))) m) b) :=
  binaryTerminalCoefficientsOn order g (BinaryPrefixArchive.encode w p) m b tape

theorem binaryTerminalCoefficients_polynomial {n K c d m b w G : ℕ}
    (order : Equiv.Perm (Fin (n + 1))) (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w))
    (g₀ : Cube (Fin (n + 1)) → ℚ) (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hm : 0 < m)
    (hgate : ∀ x, (g x).gates ≤ G)
    (z : PrefixTape (n + 1) c d n) (tape : Samples (Samples (Cube (Fin (n + 1))) m) b)
    {D : ℤ} (hD : 0 < D) {u : ℕ} (hcap : D ≤ (2 : ℤ) ^ u) (hclear : ∀ x, ClearsDenominator D (g₀ x))
    (hw : binaryTerminalCoefficientWidth n K u m ≤ w) :
    let p := sampleRationalPrefix (n + 1) K c d order g₀ n (Nat.le_succ n) z
    let φ := rationalTerminalBasis order p
    let work := binaryTerminalCoefficients order g p m b tape
    let co (i : Fin (2 * retainedDimension K n)) := rationalMedianOfMeans (fun x => g₀ x * φ i x) m b tape
    (∀ i, (work.value.get i).Valid ∧ (work.value.get i).interpret = co i) ∧
      work.gates ≤ (2 * K) * binaryMedianSampledWorkGateBound w m b (binaryTerminalDrawGateBound n K w G) ∧
      ∃ E : ℤ, 0 < E ∧ E ≤ (2 : ℤ) ^ (u + n * jacobiDenominatorBits (2 * K) K + unsignedBits m) ∧
        ∀ i, ClearsDenominator E (co i) ∧ |co i| ≤ (2 : ℚ) ^ (n + 1) := by
  have hw' : prefixFeatureRegisterWidth n K (jacobiDenominatorBits (2 * K) K) ≤ w := by
    dsimp only [binaryTerminalCoefficientWidth] at hw
    omega
  have h := BinaryPrefixArchive.encode_spec (sampleRationalPrefix_mapBounds hK order g₀ n (Nat.le_succ n) z) hw'
  exact binaryTerminalCoefficientsOn_polynomial order g g₀ hG hg hK hm hgate z tape hD hcap hclear hw _ h

end LeanPapers.LowRankCuts
