import LeanPapers.LowRankCuts.CovarianceWork
import LeanPapers.LowRankCuts.JacobiRoundWork

/-! Compositional scalar-work bounds for the rational prefix sweep. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

def workRetainedColumns {H : ℕ} (A : Matrix (Fin H) (Fin H) ℚ) (K : ℕ) :
    RationalWork (Matrix (Fin H) (Fin (min H K)) ℚ) :=
  if h : H ≤ K then ⟨fun i j => if i = finCongr (min_eq_left h) j then 1 else 0, 0⟩
  else
    let τ : ℚ := 1 / (100 * (K : ℚ))
    let run := workJacobiRun A τ (dyadicCount (64 * (H : ℚ) / τ)) (H^2 * dyadicCount (4 / τ^2))
    let (B, U) := run.value
    let sorted := workMergeSort (fun i j : Fin H => decide (B j j ≤ B i i)) (List.finRange H)
    have hlen : sorted.value.length = H := by
      rw [(workMergeSort_spec _ _).1, List.length_mergeSort, List.length_finRange]
    ⟨fun i j => U i (sorted.value.get ⟨j.val, by rw [hlen]; exact j.isLt.trans_le (Nat.min_le_left _ _)⟩),
      run.steps + sorted.steps⟩

def retainedWorkPoly (H K : ℕ) : ℕ :=
  jacobiRoundsBound H K * (jacobiRoundWorkBound H (jacobiDepthBound H K) + 6 * H ^ 3) + H ^ 2

private theorem list_get_eq_of_eq {X : Type*} {l l' : List X} (h : l = l')
    {i : Fin l.length} {j : Fin l'.length} (he : i.val = j.val) : l.get i = l'.get j := by
  subst l'
  rw [Fin.ext he]

theorem workRetainedColumns_spec {H : ℕ} (A : Matrix (Fin H) (Fin H) ℚ) (K : ℕ) :
    (workRetainedColumns A K).value = rationalRetainedColumns A K ∧
      (workRetainedColumns A K).steps ≤ retainedWorkPoly H K := by
  by_cases h : H ≤ K
  · simp [workRetainedColumns, rationalRetainedColumns, h]
  · let τ : ℚ := 1 / (100 * (K : ℚ))
    let depth := dyadicCount (64 * (H : ℚ) / τ)
    let count := H^2 * dyadicCount (4 / τ^2)
    let run := workJacobiRun A τ depth count
    let B := run.value.1
    let U := run.value.2
    let sorted := workMergeSort (fun i j : Fin H => decide (B j j ≤ B i i)) (List.finRange H)
    have hs := workMergeSort_spec (fun i j : Fin H => decide (B j j ≤ B i i)) (List.finRange H)
    have hr := workJacobiRun_spec A τ depth count
    have hd : depth ≤ jacobiDepthBound H K := jacobiDepth_polynomial H K
    have ht : count ≤ jacobiRoundsBound H K := jacobiRounds_polynomial H K
    constructor
    · ext i j
      simp only [workRetainedColumns, rationalRetainedColumns, dif_neg h]
      change U i (sorted.value.get _) = _
      have hval : run.value = rationalDiagonalizeEager A τ := hr.1
      have hU : U = (rationalDiagonalizeEager A τ).2 := congrArg Prod.snd hval
      have hB : B = (rationalDiagonalizeEager A τ).1 := congrArg Prod.fst hval
      have hsorted : sorted.value = rationalColumnOrder (fun i => (rationalDiagonalizeEager A τ).1 i i) := by
        calc
          _ = rationalColumnOrder (fun i => B i i) := hs.1
          _ = _ := by rw [hB]
      rw [hU]
      exact congrArg (fun k => (rationalDiagonalizeEager A τ).2 i k) (list_get_eq_of_eq hsorted rfl)
    · simp only [workRetainedColumns, dif_neg h]
      change run.steps + sorted.steps ≤ _
      have hwork : run.steps ≤ count * (jacobiRoundWorkBound H depth + 6 * H ^ 3) := hr.2
      have hsort : sorted.steps ≤ H ^ 2 := by simpa only [List.length_finRange] using hs.2
      unfold retainedWorkPoly
      refine Nat.add_le_add (hwork.trans (Nat.mul_le_mul ht (Nat.add_le_add_right ?_ _))) hsort
      unfold jacobiRoundWorkBound
      gcongr

theorem retainedWorkPoly_mono {H H' K K' : ℕ} (hH : H ≤ H') (hK : K ≤ K') :
    retainedWorkPoly H K ≤ retainedWorkPoly H' K' := by
  unfold retainedWorkPoly jacobiRoundWorkBound jacobiRoundsBound jacobiDepthBound
  gcongr

def workPrefixSweep (n K m b : ℕ) (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → RationalWork ℚ) :
    (j : ℕ) → j ≤ n → PrefixTape n m b j → RationalWork (PrefixChain j (retainedDimension K j))
  | 0, _, _ => ⟨.start, 0⟩
  | j + 1, hj, z =>
    let prev := workPrefixSweep n K m b order g j (by omega) z.1
    let A := workStageCovariance order hj g prev.value z.2
    let keep := workRetainedColumns A.value K
    let W := materializeMatrix keep.value
    ⟨.extend prev.value (fun z i => W ((rationalExtensionIndex _).symm z) i),
      prev.steps + A.steps + keep.steps⟩

def prefixStageWorkPoly (n K m b C : ℕ) : ℕ :=
  (2 * K) ^ 2 * (b * (m * (2 * C + 4 * (4 * n * K ^ 2 + 1) + 8) + 1) + b ^ 2) +
    retainedWorkPoly (2 * K) K

theorem workPrefixSweep_spec (n K m b : ℕ) (hK : 0 < K) (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → RationalWork ℚ) (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j)
    (C : ℕ) (hC : ∀ x, (g x).steps ≤ C) :
    (workPrefixSweep n K m b order g j hj z).value =
      sampleRationalPrefix n K m b order (fun x => (g x).value) j hj z ∧
      (workPrefixSweep n K m b order g j hj z).steps ≤ j * prefixStageWorkPoly n K m b C := by
  induction j with
  | zero => simp [workPrefixSweep, sampleRationalPrefix]
  | succ j ih =>
    let prev := workPrefixSweep n K m b order g j (by omega) z.1
    let φ := prev.value
    let A := workStageCovariance order hj g φ z.2
    let keep := workRetainedColumns A.value K
    obtain ⟨hv, hs⟩ := ih (by omega) z.1
    change prev.value = _ at hv
    change prev.steps ≤ _ at hs
    have hp (x : Cube (Fin j)) : (workPrefixFeatures φ x).steps ≤ 4 * n * K ^ 2 := by
      change (workPrefixFeatures prev.value x).steps ≤ _
      rw [hv]
      refine (workSampleRationalPrefixFeatures_polynomial hK order _ j (by omega) z.1 x).trans ?_
      gcongr
      omega
    have hA := workStageCovariance_spec order hj g φ z.2 C _ hC hp
    have hkeep := workRetainedColumns_spec A.value K
    constructor
    · change φ.extend (fun z i => materializeMatrix keep.value ((rationalExtensionIndex _).symm z) i) = _
      change keep.value = _ ∧ _ at hkeep
      rw [hkeep.1]
      change A.value = _ ∧ _ at hA
      rw [hA.1]
      change φ = _ at hv
      rw [hv]
      rfl
    · change prev.steps + A.steps + keep.steps ≤ _
      have hd : 2 * retainedDimension K j ≤ 2 * K :=
        Nat.mul_le_mul_left 2 (retainedDimension_bound hK j)
      have hmatrix := hA.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 2))
      have hrotation := hkeep.2.trans (retainedWorkPoly_mono hd le_rfl)
      rw [Nat.succ_mul j (prefixStageWorkPoly n K m b C)]
      exact (Nat.add_le_add (Nat.add_le_add hs hmatrix) hrotation).trans_eq (by
        rw [Nat.add_assoc]
        rfl)

end LeanPapers.LowRankCuts
