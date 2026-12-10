import LeanPapers.LowRankCuts.BinaryTerminal

/-! The trained weak score evaluated with checked binary contractions and clipping. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

def binaryClip {w : ℕ} (a : BinaryFraction w) : BinaryWork (BinaryFraction w) :=
  let pos := BinaryFraction.encodeRat w 1
  let neg := pos.negate
  let lo := binaryFractionLt a neg
  let hi := binaryFractionLt pos a
  ⟨if lo.value then neg else if hi.value then pos else a, lo.gates + hi.gates + 1⟩

theorem binaryClip_spec {w : ℕ} (a : BinaryFraction w) (ha : a.Valid) (hw : 2 ≤ w) :
    (binaryClip a).value.Valid ∧ (binaryClip a).value.interpret = rationalClip a.interpret ∧
      (binaryClip a).gates ≤ 2 * binaryComparisonGateBound w + 1 := by
  let pos := BinaryFraction.encodeRat w 1
  let neg := pos.negate
  have h₁ : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
  obtain ⟨hp, hpe⟩ := BinaryFraction.encodeRat_spec (h₁.mono hw)
  have hn : neg.Valid := hp
  have hne : neg.interpret = -1 := by unfold neg; rw [BinaryFraction.negate_value]; exact congrArg Neg.neg hpe
  obtain ⟨hlo, hlg⟩ := binaryFractionLt_spec a neg ha hn
  obtain ⟨hhi, hhg⟩ := binaryFractionLt_spec pos a hp ha
  rw [hne] at hlo
  rw [hpe] at hhi
  have hgate : (binaryClip a).gates = 2 * binaryComparisonGateBound w + 1 := by
    change (binaryFractionLt a neg).gates + (binaryFractionLt pos a).gates + 1 = _
    rw [hlg, hhg, binaryComparisonGateBound]
    ring
  refine ⟨?_, ?_, hgate.le⟩
  · change (if (binaryFractionLt a neg).value then neg else if (binaryFractionLt pos a).value then pos else a).Valid
    split
    · exact hn
    · split
      · exact hp
      · exact ha
  · change (if (binaryFractionLt a neg).value then neg else if (binaryFractionLt pos a).value then pos else a).interpret = _
    unfold rationalClip
    by_cases hl : a.interpret < -1
    · simp only [hlo.mpr hl, if_true]
      rw [hne, min_eq_right (by linarith), max_eq_left hl.le]
    · simp only [Bool.eq_false_of_not_eq_true (fun h => hl (hlo.mp h)), Bool.false_eq_true, if_false]
      by_cases hh : 1 < a.interpret
      · simp only [hhi.mpr hh, if_true]
        rw [show pos.interpret = 1 from hpe, min_eq_left hh.le, max_eq_right (by norm_num)]
      · simp only [Bool.eq_false_of_not_eq_true (fun h => hh (hhi.mp h)), Bool.false_eq_true, if_false]
        rw [min_eq_right (le_of_not_gt hh), max_eq_right (le_of_not_gt hl)]

def binaryScoreFromCoefficientsOn {n r w : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (archive : BinaryPrefixArchive w n r) (co : Vector (BinaryFraction w) (2 * r)) (x : Cube (Fin (n + 1))) :
    BinaryWork (BinaryFraction w) :=
  let y := (fullPrefixEquiv order).symm x
  let prev := archive.evaluate (fun l => y l.castSucc)
  let row : BinaryMatrix 1 (2 * r) w := fun _ i => co.get i
  let col : BinaryMatrix (2 * r) 1 w := fun i _ => binaryCandidateFrom prev.value y i
  let dot := binaryMatrixMultiply row col
  let half := binaryCheckedOperation .div (dot.value 0 0) (BinaryFraction.encodeRat w 2)
  let out := binaryClip half.value
  ⟨out.value, prev.gates + 2 * r + dot.gates + half.gates + out.gates⟩

def binaryTerminalScoreWidth (n K P q s : ℕ) : ℕ :=
  prefixFeatureRegisterWidth n K P +
    fractionWidth (matrixEntryRegisterWidth (2 * K) q s (n + 1) (n + 1)) + 2

def binaryTerminalScoreGateBound (n K w : ℕ) : ℕ :=
  n * prefixFeatureLevelGateBound K w + 2 * K + (8 * K + 1) * registerInstructionGateBound w +
    registerOperationGateBound w + (2 * binaryComparisonGateBound w + 1)

theorem binaryScoreFromCoefficientsOn_spec {n r w K P : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (p : PrefixChain n r) (archive : BinaryPrefixArchive w n r) (ha : archive.Encodes p)
    (hp : PrefixMapBounds K P p) (hK : 0 < K)
    (co : Vector (BinaryFraction w) (2 * r)) (co₀ : Fin (2 * r) → ℚ)
    (hco : ∀ i, (co.get i).Valid ∧ (co.get i).interpret = co₀ i)
    {D E : ℤ} (hD : 0 < D) (hE : 0 < E) {q s : ℕ} (hDc : D ≤ (2 : ℤ) ^ q) (hEc : E ≤ (2 : ℤ) ^ s)
    (hc : ∀ i, ClearsDenominator D (co₀ i)) (he : ∀ i x, ClearsDenominator E (rationalTerminalBasis order p i x))
    (hcm : ∀ i, |co₀ i| ≤ (2 : ℚ) ^ (n + 1))
    (hem : ∀ i x, |rationalTerminalBasis order p i x| ≤ (2 : ℚ) ^ (n + 1))
    (x : Cube (Fin (n + 1))) (hw : binaryTerminalScoreWidth n K P q s ≤ w) :
    (binaryScoreFromCoefficientsOn order archive co x).value.Valid ∧
      (binaryScoreFromCoefficientsOn order archive co x).value.interpret =
        rationalClip ((∑ i, co₀ i * rationalTerminalBasis order p i x) / 2) ∧
      (binaryScoreFromCoefficientsOn order archive co x).gates ≤ binaryTerminalScoreGateBound n K w := by
  let S := matrixEntryRegisterWidth (2 * K) q s (n + 1) (n + 1)
  let y := (fullPrefixEquiv order).symm x
  let prev := archive.evaluate (fun l => y l.castSucc)
  have hw₀ : prefixFeatureRegisterWidth n K P ≤ w := by unfold binaryTerminalScoreWidth at hw; omega
  have hS : fractionWidth S ≤ w := by change _ + fractionWidth S + 2 ≤ w at hw; omega
  have hS₂ : 2 ≤ S := by
    unfold S matrixEntryRegisterWidth
    omega
  have hSw : S ≤ w := by unfold fractionWidth at hS; omega
  have hw₂ : 2 ≤ w := hS₂.trans hSw
  have hs := BinaryPrefixArchive.evaluate_spec ha hp hK (fun l => y l.castSucc) hw₀
  let row : BinaryMatrix 1 (2 * r) w := fun _ i => co.get i
  let col : BinaryMatrix (2 * r) 1 w := fun i _ => binaryCandidateFrom prev.value y i
  let A : Matrix (Fin 1) (Fin (2 * r)) ℚ := fun _ i => co₀ i
  let B : Matrix (Fin (2 * r)) (Fin 1) ℚ := fun i _ => rationalTerminalBasis order p i x
  have hrow : row.Represents A := ⟨fun _ i => (hco i).1, fun _ i => (hco i).2⟩
  have hcol : col.Represents B := by
    have h (i : Fin (2 * r)) := binaryCandidateFrom_spec p prev.value y
      (fun l => (hs.1 l).1) (fun l => (hs.1 l).2) i
    exact ⟨fun i _ => (h i).1, fun i _ => (h i).2⟩
  have hr := hp.rank_le hK
  have hdim := unsignedBits_mono (Nat.mul_le_mul_left 2 hr)
  have hdot : matrixEntryRegisterWidth (2 * r) q s (n + 1) (n + 1) ≤ S := by
    unfold S matrixEntryRegisterWidth
    omega
  let dot := binaryMatrixMultiply row col
  obtain ⟨hv, hg⟩ := binaryMatrixMultiply_spec row col A B hrow hcol hD hE hDc hEc
    (fun _ i => hc i) (fun i _ => he i x) (fun _ i => hcm i) (fun i _ => hem i x) (hdot.trans hSw)
  have hdotval : (dot.value 0 0).interpret = ∑ i, co₀ i * rationalTerminalBasis order p i x := by
    simpa only [dot, A, B, Matrix.mul_apply] using hv.2 0 0
  have hdotbits : RationalWordFits S (dot.value 0 0).interpret := by
    rw [hdotval]
    have hreg := rationalPartialDot_encoding (Finset.univ : Finset (Fin (2 * r))) co₀
      (fun i => rationalTerminalBasis order p i x) hD hE hDc hEc hc (fun i => he i x)
      (fun i _ => hcm i) (fun i _ => hem i x)
    rw [Finset.card_univ, Fintype.card_fin] at hreg
    exact hreg.wordFits_of_le (by unfold S matrixEntryRegisterWidth; omega) hdot
  have htwo : RationalWordFits 2 (2 : ℚ) := by unfold RationalWordFits; decide
  obtain ⟨htv, hte⟩ := BinaryFraction.encodeRat_spec (htwo.mono hw₂)
  let half := binaryCheckedOperation .div (dot.value 0 0) (BinaryFraction.encodeRat w 2)
  have hhalf : RationalWordFits w (RationalOp.div.eval (dot.value 0 0).interpret
      (BinaryFraction.encodeRat w 2).interpret) := by
    rw [hte]
    exact (RationalOp.div.eval_wordFits hdotbits (htwo.mono hS₂)).mono hS
  obtain ⟨hhv, hhe, hhg⟩ := binaryCheckedOperation_spec .div (dot.value 0 0) (BinaryFraction.encodeRat w 2)
    (hv.1 0 0) htv hhalf
  obtain ⟨hov, hoe, hog⟩ := binaryClip_spec half.value hhv hw₂
  refine ⟨hov, ?_, ?_⟩
  · change (binaryClip half.value).value.interpret = _
    rw [hoe, show half.value.interpret = _ from hhe, RationalOp.eval, hdotval, hte]
  · change prev.gates + 2 * r + dot.gates + half.gates + (binaryClip half.value).gates ≤ _
    have hpg : prev.gates ≤ n * prefixFeatureLevelGateBound K w := hs.2.1
    have hd : dot.gates ≤ (8 * K + 1) * registerInstructionGateBound w := by
      have he := Nat.mul_le_mul_right (registerInstructionGateBound w) (show 4 * (2 * r) + 1 ≤ 8 * K + 1 by omega)
      exact hg.trans (by simpa only [one_mul] using he)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hpg (Nat.mul_le_mul_left 2 hr)) hd)
      hhg) hog

def binaryTerminalModelOn {n r w m b : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w n r)
    (tape : Samples (Samples (Cube (Fin (n + 1))) m) b) :
    BinaryWork (Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w)) :=
  let co := binaryTerminalCoefficientsOn order g archive m b tape
  ⟨binaryScoreFromCoefficientsOn order archive co.value, co.gates⟩

def binaryTerminalModel {n r w m b : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w)) (p : PrefixChain n r)
    (tape : Samples (Samples (Cube (Fin (n + 1))) m) b) :=
  binaryTerminalModelOn order g (BinaryPrefixArchive.encode w p) tape

def binaryTerminalModelWidth (n K u m : ℕ) : ℕ :=
  let P := jacobiDenominatorBits (2 * K) K
  binaryTerminalCoefficientWidth n K u m +
    binaryTerminalScoreWidth n K P (u + n * P + unsignedBits m) (n * P)

theorem binaryTerminalModelOn_polynomial {n K c d m b w G : ℕ}
    (order : Equiv.Perm (Fin (n + 1))) (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w))
    (g₀ : Cube (Fin (n + 1)) → ℚ) (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hm : 0 < m)
    (hgate : ∀ x, (g x).gates ≤ G)
    (z : PrefixTape (n + 1) c d n) (tape : Samples (Samples (Cube (Fin (n + 1))) m) b)
    {D : ℤ} (hD : 0 < D) {u : ℕ} (hcap : D ≤ (2 : ℤ) ^ u) (hclear : ∀ x, ClearsDenominator D (g₀ x))
    (hw : binaryTerminalModelWidth n K u m ≤ w)
    (archive : BinaryPrefixArchive w n (retainedDimension K n))
    (ha : archive.Encodes (sampleRationalPrefix (n + 1) K c d order g₀ n (Nat.le_succ n) z)) :
    let model := binaryTerminalModelOn order g archive tape
    model.gates ≤ (2 * K) * binaryMedianSampledWorkGateBound w m b (binaryTerminalDrawGateBound n K w G) ∧
      ∀ x, (model.value x).value.Valid ∧ (model.value x).value.interpret =
          rationalTerminalFinalize (K := K) order g₀ (z, tape) x ∧
        (model.value x).gates ≤ binaryTerminalScoreGateBound n K w := by
  let p := sampleRationalPrefix (n + 1) K c d order g₀ n (Nat.le_succ n) z
  let P := jacobiDenominatorBits (2 * K) K
  let φ := rationalTerminalBasis order p
  let co := binaryTerminalCoefficientsOn order g archive m b tape
  let co₀ (i : Fin (2 * retainedDimension K n)) := rationalMedianOfMeans (fun x => g₀ x * φ i x) m b tape
  have hw₁ : binaryTerminalCoefficientWidth n K u m ≤ w := by
    dsimp only [binaryTerminalModelWidth] at hw
    omega
  have hw₂ : binaryTerminalScoreWidth n K P (u + n * P + unsignedBits m) (n * P) ≤ w := by
    dsimp only [binaryTerminalModelWidth, P] at hw ⊢
    omega
  obtain ⟨hco, hcg, F, hF, hFc, hcc⟩ := binaryTerminalCoefficientsOn_polynomial order g g₀ hG hg hK hm
    hgate z tape hD hcap hclear hw₁ archive ha
  obtain ⟨E, hE, hEc, hec⟩ := sampleRationalPrefix_common_den (n + 1) K c d order g₀ n (Nat.le_succ n) z
  have hE' : E ≤ (2 : ℤ) ^ (n * P) := hEc.trans (rationalPrefixDenBound_polynomial hK n)
  have hp := sampleRationalPrefix_mapBounds hK order g₀ n (Nat.le_succ n) z
  have hcan := rationalCandidate_ON p (sampleRationalPrefix_ON (n + 1) K c d order g₀ n (Nat.le_succ n) z)
  have hmag (i : Fin (2 * retainedDimension K n)) (x : Cube (Fin (n + 1))) :
      |rationalTerminalBasis order p i x| ≤ (2 : ℚ) ^ (n + 1) :=
    rationalUniformON_entry_bound _ hcan i ((fullPrefixEquiv order).symm x)
  refine ⟨hcg, ?_⟩
  intro x
  have h := binaryScoreFromCoefficientsOn_spec order p archive ha hp hK co.value co₀ hco hF hE hFc hE'
    (fun i => (hcc i).1) (fun i x => rationalCandidate_clears p hec i ((fullPrefixEquiv order).symm x))
    (fun i => (hcc i).2) hmag x hw₂
  have hv {l : ℕ} {A : Type} (f : Fin l → A) (i : Fin l) : (Vector.ofFn f).get i = f i :=
    Vector.getElem_ofFn i.isLt
  simpa only [binaryTerminalModelOn, rationalTerminalFinalize, p, co₀, φ, co, hv] using h

theorem binaryTerminalModel_polynomial {n K c d m b w G : ℕ}
    (order : Equiv.Perm (Fin (n + 1))) (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w))
    (g₀ : Cube (Fin (n + 1)) → ℚ) (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hm : 0 < m)
    (hgate : ∀ x, (g x).gates ≤ G)
    (z : PrefixTape (n + 1) c d n) (tape : Samples (Samples (Cube (Fin (n + 1))) m) b)
    {D : ℤ} (hD : 0 < D) {u : ℕ} (hcap : D ≤ (2 : ℤ) ^ u) (hclear : ∀ x, ClearsDenominator D (g₀ x))
    (hw : binaryTerminalModelWidth n K u m ≤ w) :
    let p := sampleRationalPrefix (n + 1) K c d order g₀ n (Nat.le_succ n) z
    let model := binaryTerminalModel order g p tape
    model.gates ≤ (2 * K) * binaryMedianSampledWorkGateBound w m b (binaryTerminalDrawGateBound n K w G) ∧
      ∀ x, (model.value x).value.Valid ∧ (model.value x).value.interpret =
          rationalTerminalFinalize (K := K) order g₀ (z, tape) x ∧
        (model.value x).gates ≤ binaryTerminalScoreGateBound n K w := by
  have hw' : prefixFeatureRegisterWidth n K (jacobiDenominatorBits (2 * K) K) ≤ w := by
    dsimp only [binaryTerminalModelWidth, binaryTerminalCoefficientWidth] at hw
    omega
  have h := BinaryPrefixArchive.encode_spec (sampleRationalPrefix_mapBounds hK order g₀ n (Nat.le_succ n) z) hw'
  exact binaryTerminalModelOn_polynomial order g g₀ hG hg hK hm hgate z tape hD hcap hclear hw _ h

end LeanPapers.LowRankCuts
