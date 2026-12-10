import LeanPapers.LowRankCuts.BinaryJacobiRun

/-! A binary replay of the diagonal sort and retained column selection. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

def binaryMergeSort {X : Type*} {w : ℕ} (key : X → BinaryFraction w) (xs : List X) :
    BinaryWork (List X) :=
  let sorted := workMergeSort (fun a b => !(binaryFractionLt (key b) (key a)).value) xs
  ⟨sorted.value, sorted.steps * (binaryComparisonGateBound w + 1)⟩

theorem binaryMergeSort_spec {X : Type*} {w : ℕ} (key : X → BinaryFraction w) (val : X → ℚ)
    (xs : List X) (hv : ∀ x, (key x).Valid) (he : ∀ x, (key x).interpret = val x) :
    (binaryMergeSort key xs).value = xs.mergeSort (fun a b => decide (val a ≤ val b)) ∧
      (binaryMergeSort key xs).gates ≤ xs.length ^ 2 * (binaryComparisonGateBound w + 1) := by
  have hcmp (a b : X) : (!(binaryFractionLt (key b) (key a)).value) = decide (val a ≤ val b) := by
    have h := (binaryFractionLt_spec (key b) (key a) (hv b) (hv a)).1
    rw [he, he] at h
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', ← Bool.not_eq_true, h, not_lt, decide_eq_true_iff]
  obtain ⟨hs, hw⟩ := workMergeSort_spec (fun a b => !(binaryFractionLt (key b) (key a)).value) xs
  exact ⟨hs.trans (congrArg (fun cmp : X → X → Bool => xs.mergeSort cmp) (funext fun a => funext (hcmp a))),
    Nat.mul_le_mul_right _ hw⟩

def binaryColumnOrder {m w : ℕ} (B : BinaryMatrix m m w) : BinaryWork (List (Fin m)) :=
  let sorted := workMergeSort (fun i j : Fin m => !(binaryFractionLt (B i i) (B j j)).value) (List.finRange m)
  ⟨sorted.value, sorted.steps * (binaryComparisonGateBound w + 1)⟩

theorem binaryColumnOrder_spec {m w : ℕ} (B : BinaryMatrix m m w)
    (B₀ : Matrix (Fin m) (Fin m) ℚ) (hB : B.Represents B₀) :
    (binaryColumnOrder B).value = rationalColumnOrder (fun i => B₀ i i) ∧
      (binaryColumnOrder B).gates ≤ m ^ 2 * (binaryComparisonGateBound w + 1) := by
  have hcmp (i j : Fin m) : (!(binaryFractionLt (B i i) (B j j)).value) = decide (B₀ j j ≤ B₀ i i) := by
    have h := (binaryFractionLt_spec (B i i) (B j j) (hB.1 i i) (hB.1 j j)).1
    rw [hB.2, hB.2] at h
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', ← Bool.not_eq_true, h, not_lt, decide_eq_true_iff]
  obtain ⟨hv, hw⟩ := workMergeSort_spec (fun i j : Fin m => !(binaryFractionLt (B i i) (B j j)).value)
    (List.finRange m)
  refine ⟨hv.trans (congrArg (fun cmp : Fin m → Fin m → Bool => (List.finRange m).mergeSort cmp)
      (funext fun i => funext (hcmp i))),
    Nat.mul_le_mul_right _ ?_⟩
  simpa only [List.length_finRange] using hw

def binaryRetainedColumnsOn {m w : ℕ} (A : BinaryMatrix m m w) (K : ℕ) :
    BinaryWork (Option (BinaryMatrix m (min m K) w)) :=
  let τ := jacobiSweepTolerance K
  let depth := dyadicCount (64 * (m : ℚ) / τ)
  let rounds := m ^ 2 * dyadicCount (4 / τ ^ 2)
  if h : m ≤ K then
    ⟨some (fun i j => binaryIdentity m w i (finCongr (min_eq_left h) j)), 0⟩
  else
    let run := binaryJacobiRun A (BinaryFraction.encodeRat w τ) depth rounds
    match run.value with
    | none => ⟨none, run.gates⟩
    | some (B, U) =>
      let sorted := binaryColumnOrder B
      let coeff i (j : Fin (min m K)) :=
        (sorted.value[j.val]?).map (U i) |>.getD (binaryFractionZero w)
      ⟨some coeff, run.gates + sorted.gates⟩

theorem binaryRetainedColumnsOn_spec {m K p b w : ℕ} (hK : 0 < K)
    (A₀ : Matrix (Fin m) (Fin m) ℚ) {E : ℤ} (hE : 0 < E) (hcap : E ≤ (2 : ℤ) ^ p)
    (hclear : ∀ i j, ClearsDenominator E (A₀ i j)) (hmag : ∀ i j, |A₀ i j| ≤ (2 : ℚ) ^ b)
    (hW : let τ := jacobiSweepTolerance K
      binaryJacobiRunWidth m p b (jacobiSweepToleranceBits K)
        (dyadicCount (64 * (m : ℚ) / τ)) (m ^ 2 * dyadicCount (4 / τ ^ 2)) ≤ w)
    (A : BinaryMatrix m m w) (hA : A.Represents A₀) :
    let out := binaryRetainedColumnsOn A K
    ∃ R, out.value = some R ∧ R.Represents (rationalRetainedColumns A₀ K) ∧
      out.gates ≤ jacobiRoundsBound m K * binaryJacobiUpdateGateBound m w (jacobiDepthBound m K) +
        m ^ 2 * (binaryComparisonGateBound w + 1) := by
  let τ := jacobiSweepTolerance K
  let depth := dyadicCount (64 * (m : ℚ) / τ)
  let rounds := m ^ 2 * dyadicCount (4 / τ ^ 2)
  have hw₂ : 2 ≤ w := by dsimp only [binaryJacobiRunWidth] at hW; omega
  by_cases h : m ≤ K
  · let R : BinaryMatrix m (min m K) w := fun i j => binaryIdentity m w i (finCongr (min_eq_left h) j)
    refine ⟨R, ?_, ?_, ?_⟩
    · simp only [binaryRetainedColumnsOn, dif_pos h, R]
    · obtain ⟨hv, he⟩ := binaryIdentity_spec (m := m) hw₂
      refine ⟨fun i j => hv i _, fun i j => ?_⟩
      simpa only [R, rationalRetainedColumns, dif_pos h, Matrix.one_apply] using he i (finCongr (min_eq_left h) j)
    · simp only [binaryRetainedColumnsOn, dif_pos h, Nat.zero_le]
  · let run := binaryJacobiRun A (BinaryFraction.encodeRat w τ) depth rounds
    let ref := rationalDiagonalizeEager A₀ τ
    obtain ⟨B, U, hv, hB, hU, hg⟩ := binaryJacobiRun_onInput_spec A₀ τ depth rounds
      hE hcap hclear hmag (jacobiSweepTolerance_wordFits K hK) hW A hA
    have hv' : run.value = some (B, U) := hv
    let sorted := binaryColumnOrder B
    obtain ⟨hs, hsg⟩ := binaryColumnOrder_spec B ref.1 hB
    have hsel (j : Fin (min m K)) :
        sorted.value[j.val]? = some (rationalTop (fun i => ref.1 i i) (show K ≤ m by omega)
          (finCongr (min_eq_right (show K ≤ m by omega)) j)) := by
      have hj : j.val < (rationalColumnOrder (fun i => ref.1 i i)).length := by
        rw [rationalColumnOrder_length]
        exact j.isLt.trans_le (Nat.min_le_left _ _)
      have hterm := List.getElem?_eq_getElem (l := rationalColumnOrder (fun i => ref.1 i i)) hj
      change sorted.value[j.val]? = _
      rw [show sorted.value = _ from hs]
      exact hterm
    let R : BinaryMatrix m (min m K) w := fun i j =>
      (sorted.value[j.val]?).map (U i) |>.getD (binaryFractionZero w)
    have he (i : Fin m) (j : Fin (min m K)) :
        R i j = U i (rationalTop (fun i => ref.1 i i) (show K ≤ m by omega)
          (finCongr (min_eq_right (show K ≤ m by omega)) j)) := by
      simp only [R, hsel, Option.map_some, Option.getD_some]
    refine ⟨R, ?_, ?_, ?_⟩
    · dsimp only [binaryRetainedColumnsOn]
      rw [dif_neg h, show _ = some (B, U) from hv']
    · constructor
      · intro i j
        rw [he]
        exact hU.1 _ _
      · intro i j
        rw [he, hU.2]
        simp only [rationalRetainedColumns, dif_neg h, ref, τ, jacobiSweepTolerance,
          rationalDiagonalizeEager, depth, rounds]
    · dsimp only [binaryRetainedColumnsOn]
      rw [dif_neg h, show _ = some (B, U) from hv']
      have hr : rounds ≤ jacobiRoundsBound m K := jacobiRounds_polynomial m K
      have hd : depth ≤ jacobiDepthBound m K := jacobiDepth_polynomial m K
      exact Nat.add_le_add (hg.trans (Nat.mul_le_mul hr (binaryJacobiUpdateGateBound_mono le_rfl hd))) hsg

def binaryRetainedColumns {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℚ) (K p b : ℕ) :
    let τ := jacobiSweepTolerance K
    let depth := dyadicCount (64 * (m : ℚ) / τ)
    let rounds := m ^ 2 * dyadicCount (4 / τ ^ 2)
    let w := binaryJacobiRunWidth m p b (jacobiSweepToleranceBits K) depth rounds
    BinaryWork (Option (BinaryMatrix m (min m K) w)) :=
  let τ := jacobiSweepTolerance K
  let depth := dyadicCount (64 * (m : ℚ) / τ)
  let rounds := m ^ 2 * dyadicCount (4 / τ ^ 2)
  let w := binaryJacobiRunWidth m p b (jacobiSweepToleranceBits K) depth rounds
  binaryRetainedColumnsOn (BinaryMatrix.encode w A₀) K

theorem binaryRetainedColumns_polynomial {m K p b : ℕ} (hK : 0 < K)
    (A₀ : Matrix (Fin m) (Fin m) ℚ) {E : ℤ} (hE : 0 < E) (hcap : E ≤ (2 : ℤ) ^ p)
    (hclear : ∀ i j, ClearsDenominator E (A₀ i j)) (hmag : ∀ i j, |A₀ i j| ≤ (2 : ℚ) ^ b) :
    let out := binaryRetainedColumns A₀ K p b
    let W := binaryJacobiSweepWidthPoly m K p b
    ∃ R, out.value = some R ∧ R.Represents (rationalRetainedColumns A₀ K) ∧
      out.gates ≤ jacobiRoundsBound m K * binaryJacobiUpdateGateBound m W (jacobiDepthBound m K) +
        m ^ 2 * (binaryComparisonGateBound W + 1) := by
  let τ := jacobiSweepTolerance K
  let depth := dyadicCount (64 * (m : ℚ) / τ)
  let rounds := m ^ 2 * dyadicCount (4 / τ ^ 2)
  let w := binaryJacobiRunWidth m p b (jacobiSweepToleranceBits K) depth rounds
  let W := binaryJacobiSweepWidthPoly m K p b
  let A := BinaryMatrix.encode w A₀
  have hWall : w ≤ W := binaryJacobiSweepWidth_le m K p b
  have hw : p + b + 1 ≤ w := by dsimp only [w, binaryJacobiRunWidth]; omega
  have hA : A.Represents A₀ := BinaryMatrix.encode_spec A₀ (fun i j =>
    (rationalEncodingBound_of_common_den hE hcap (hclear i j) (hmag i j)).wordFits_of_le (by omega) hw)
  have hcg : binaryComparisonGateBound w ≤ binaryComparisonGateBound W := by
    unfold binaryComparisonGateBound fractionWidth
    gcongr
  obtain ⟨R, hv, he, hg⟩ := binaryRetainedColumnsOn_spec hK A₀ hE hcap hclear hmag le_rfl A hA
  refine ⟨R, hv, he, hg.trans ?_⟩
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (binaryJacobiUpdateGateBound_mono hWall le_rfl))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcg 1))

end LeanPapers.LowRankCuts
