import LeanPapers.LowRankCuts.BinaryLearnerOperands
import LeanPapers.LowRankCuts.JacobiRoundWork

/-! The actual maximal-magnitude pivot scan, including tie handling. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

def BinaryFraction.absolute {n : ℕ} (x : BinaryFraction n) : BinaryFraction n :=
  ⟨false, x.numerator, x.denominator⟩

theorem BinaryFraction.absolute_valid {n : ℕ} (x : BinaryFraction n)
    (h : x.Valid) : x.absolute.Valid := h

theorem BinaryFraction.absolute_value {n : ℕ} (x : BinaryFraction n) :
    x.absolute.interpret = |x.interpret| := by
  unfold BinaryFraction.absolute BinaryFraction.interpret
  rw [abs_div, abs_mul]
  have hp (y : ℕ) : |(y : ℚ)| = (y : ℚ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [hp, hp]
  cases x.negative <;> norm_num

def binaryComparisonGateBound (w : ℕ) : ℕ := 18 * fractionWidth w * w + 29 * fractionWidth w + 9

def binaryArgmax {X : Type*} {w : ℕ} (score : X → BinaryFraction w) :
    List X → Option X → BinaryWork (Option X)
  | [], best => ⟨best, 0⟩
  | x :: tail, none => binaryArgmax score tail (some x)
  | x :: tail, some y =>
    let choose := binaryFractionLt (score y) (score x)
    let out := binaryArgmax score tail (if choose.value then some x else some y)
    ⟨out.value, choose.gates + out.gates⟩

theorem binaryArgmax_spec {X : Type*} {w : ℕ} (score : X → BinaryFraction w)
    (hv : ∀ x, (score x).Valid) (xs : List X) (best : Option X) :
    (binaryArgmax score xs best).value =
      xs.foldl (List.argAux fun x y => (score y).interpret < (score x).interpret) best ∧
    (binaryArgmax score xs best).gates ≤ xs.length * binaryComparisonGateBound w := by
  induction xs generalizing best with
  | nil => simp [binaryArgmax]
  | cons x xs ih =>
    cases best with
    | none =>
      obtain ⟨he, hg⟩ := ih (some x)
      exact ⟨he, hg.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    | some y =>
      let C := binaryFractionLt (score y) (score x)
      obtain ⟨he, hg⟩ := binaryFractionLt_spec (score y) (score x) (hv y) (hv x)
      have hC : C.value = decide ((score y).interpret < (score x).interpret) :=
        Bool.eq_iff_iff.mpr (he.trans decide_eq_true_iff.symm)
      let best := if (score y).interpret < (score x).interpret then some x else some y
      have hb : (if C.value then some x else some y) = best := by
        rw [hC]
        simp [best]
      obtain ⟨hbe, hbg⟩ := ih best
      constructor
      · change (binaryArgmax score xs (if C.value then some x else some y)).value = _
        rw [hb]
        exact hbe
      · change C.gates + (binaryArgmax score xs (if C.value then some x else some y)).gates ≤ _
        rw [hb, show C.gates = binaryComparisonGateBound w from hg, List.length_cons, Nat.succ_mul]
        omega

def binaryLargestPivot {m w : ℕ} (A : Matrix (Fin m) (Fin m) (BinaryFraction w)) :
    BinaryWork (Option (Fin m × Fin m)) :=
  binaryArgmax (fun p => (A p.1 p.2).absolute) (offDiagonalPairs m) none

theorem binaryLargestPivot_spec {m w : ℕ} (A : Matrix (Fin m) (Fin m) (BinaryFraction w))
    (A₀ : Matrix (Fin m) (Fin m) ℚ)
    (hv : ∀ i j, (A i j).Valid) (he : ∀ i j, (A i j).interpret = A₀ i j) :
    (binaryLargestPivot A).value = largestRationalPivot A₀ ∧
      (binaryLargestPivot A).gates ≤ m ^ 2 * binaryComparisonGateBound w := by
  obtain ⟨hs, hg⟩ := binaryArgmax_spec (fun p : Fin m × Fin m => (A p.1 p.2).absolute)
    (fun x => (A x.1 x.2).absolute_valid (hv _ _)) (offDiagonalPairs m) none
  refine ⟨?_, hg.trans (Nat.mul_le_mul_right _ (offDiagonalPairs_length_le m))⟩
  change (binaryLargestPivot A).value =
    (offDiagonalPairs m).foldl (List.argAux fun x y => (A y.1 y.2).absolute.interpret <
      (A x.1 x.2).absolute.interpret) none at hs
  have hscore : (fun x : Fin m × Fin m => (A x.1 x.2).absolute.interpret) =
      (fun x => |A₀ x.1 x.2|) := by
    funext x
    rw [BinaryFraction.absolute_value, he]
  exact hs.trans (congrArg ((offDiagonalPairs m).argmax ·) hscore)

end LeanPapers.LowRankCuts
