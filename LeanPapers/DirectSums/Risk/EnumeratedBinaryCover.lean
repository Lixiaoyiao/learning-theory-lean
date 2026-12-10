import LeanPapers.DirectSums.Risk.BinaryNullCoverCode
import Mathlib.Analysis.SpecificLimits.Basic

/-! A uniform null-cover code for an enumeration of Cantor-space points. -/

namespace LeanPapers.DirectSums.Risk

open Set MeasureTheory
open scoped BigOperators ENNReal

def enumeratedPrefix (x : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => x i.val)

@[simp] private theorem enumeratedPrefix_length (x : ℕ → Bool) (n : ℕ) :
    (enumeratedPrefix x n).length = n := by simp [enumeratedPrefix]

private theorem enumeratedPrefix_eq_iff (x : ℕ → Bool) (p : List Bool) :
    enumeratedPrefix x p.length = p ↔ x ∈ binaryWordCylinder p := by
  constructor
  · intro h i
    unfold enumeratedPrefix at h
    have hi : i.val < (List.ofFn (fun j : Fin p.length => x j.val)).length := by
      rw [List.length_ofFn]
      exact i.isLt
    have hh := List.getElem_ofFn (f := fun i : Fin p.length => x i.val) (i := i.val) hi
    simpa only [h,List.get_eq_getElem] using hh.symm
  · intro h
    apply List.ext_get (by simp)
    intro i hi hj
    simpa only [enumeratedPrefix,List.get_eq_getElem,List.getElem_ofFn] using h ⟨i,hj⟩

/-- The word's length determines its unique potential source. Consequently
each bit can be computed by decoding its index and reading a finite prefix. -/
def enumeratedBinaryCover (xs : ℕ → ℕ → Bool) (bit : ℕ) : Bool :=
  match Encodable.decode (α := ℕ × List Bool) bit with
  | none => false
  | some (k,p) =>
    if k < p.length then decide (enumeratedPrefix (xs (p.length-(k+1))) p.length = p) else false

theorem enumeratedBinaryCover_active_iff (xs : ℕ → ℕ → Bool) (k : ℕ) (p : List Bool) :
    binaryCoverActive (enumeratedBinaryCover xs) k p ↔
      k < p.length ∧ xs (p.length-(k+1)) ∈ binaryWordCylinder p := by
  simp only [binaryCoverActive,binaryCoverBitIndex,enumeratedBinaryCover,Encodable.encodek]
  by_cases hk : k < p.length <;> simp [hk,enumeratedPrefix_eq_iff]

theorem enumeratedBinaryCover_active_iff_prefix (xs : ℕ → ℕ → Bool) (k : ℕ) (p : List Bool) :
    binaryCoverActive (enumeratedBinaryCover xs) k p ↔
      ∃ i : ℕ, enumeratedPrefix (xs i) (k+i+1) = p := by
  rw [enumeratedBinaryCover_active_iff]
  constructor
  · rintro ⟨hk,hp⟩
    refine ⟨p.length-(k+1),?_⟩
    rw [show k+(p.length-(k+1))+1 = p.length by omega]
    exact (enumeratedPrefix_eq_iff _ _).mpr hp
  · rintro ⟨i,hi⟩
    have hlen : p.length = k+i+1 := by rw [← hi,enumeratedPrefix_length]
    refine ⟨by omega,?_⟩
    rw [show p.length-(k+1) = i by omega,← enumeratedPrefix_eq_iff,hlen]
    exact hi

theorem enumeratedBinaryCover_valid (xs : ℕ → ℕ → Bool) : BinaryCoverValid (enumeratedBinaryCover xs) := by
  intro k F hCost hActive
  let i (p : List Bool) := p.length-(k+1)
  have hLen (p : List Bool) (hp : p ∈ F) : k+i p+1 = p.length := by
    have h := ((enumeratedBinaryCover_active_iff xs k p).mp (hActive p hp)).1
    dsimp [i]
    omega
  have hP (p : List Bool) (hp : p ∈ F) : enumeratedPrefix (xs (i p)) p.length = p :=
    (enumeratedPrefix_eq_iff _ _).mpr ((enumeratedBinaryCover_active_iff xs k p).mp (hActive p hp)).2
  have hInj : Set.InjOn i (↑F : Set (List Bool)) := by
    intro p hp q hq he
    have hEq : p.length = q.length := by rw [← hLen p hp,← hLen q hq,he]
    rw [← hP p hp,← hP q hq,he,hEq]
  have hGeom : (∑' j : ℕ, (1/2:ℝ≥0∞)^j) = 2 := by
    simpa only [one_div] using ENNReal.tsum_geometric_two
  apply hCost.not_ge
  calc
    binaryCoverCost F = ∑ j ∈ F.image i, (1/2:ℝ≥0∞)^(k+j+1) := by
      rw [binaryCoverCost,Finset.sum_image hInj]
      exact Finset.sum_congr rfl (fun p hp => by rw [hLen p hp])
    _ ≤ ∑' j : ℕ, (1/2:ℝ≥0∞)^(k+j+1) := ENNReal.sum_le_tsum _
    _ = (1/2:ℝ≥0∞)^k := by
      have hPow (j : ℕ) : (1/2:ℝ≥0∞)^(k+j+1) = ((1/2:ℝ≥0∞)^k*(1/2))*(1/2)^j := by
        rw [show k+j+1 = (k+1)+j by omega,pow_add,pow_succ]
      simp_rw [hPow]
      rw [ENNReal.tsum_mul_left,hGeom,mul_assoc,one_div,
        ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num),mul_one]

theorem enumeratedBinaryCover_contains (xs : ℕ → ℕ → Bool) :
    Set.range xs ⊆ binaryCoveredSet (enumeratedBinaryCover xs) := by
  rintro _ ⟨i,rfl⟩
  refine Set.mem_iInter.mpr (fun k => ⟨enumeratedPrefix (xs i) (k+i+1),?_,?_⟩)
  · exact (enumeratedBinaryCover_active_iff_prefix _ _ _).mpr ⟨i,rfl⟩
  · rw [← enumeratedPrefix_eq_iff,enumeratedPrefix_length]

theorem enumeratedBinaryCover_relation (xs : ℕ → ℕ → Bool) (i : ℕ) :
    (enumeratedBinaryCover xs,xs i) ∈ binaryNullCoverRelation :=
  ⟨enumeratedBinaryCover_valid xs,enumeratedBinaryCover_contains xs ⟨i,rfl⟩⟩

/-- The decoded bit reads just one input stream up to the requested word length. -/
theorem enumeratedBinaryCover_bit_congr {xs ys : ℕ → ℕ → Bool} {bit : ℕ}
    (h : ∀ (k : ℕ) (p : List Bool), Encodable.decode (α := ℕ × List Bool) bit = some (k,p) →
      k < p.length → ∀ j : Fin p.length, xs (p.length-(k+1)) j.val = ys (p.length-(k+1)) j.val) :
    enumeratedBinaryCover xs bit = enumeratedBinaryCover ys bit := by
  unfold enumeratedBinaryCover
  cases hd : Encodable.decode (α := ℕ × List Bool) bit with
  | none => rfl
  | some z =>
    rcases z with ⟨k,p⟩
    by_cases hk : k < p.length
    · have hp : enumeratedPrefix (xs (p.length-(k+1))) p.length =
          enumeratedPrefix (ys (p.length-(k+1))) p.length :=
        congrArg List.ofFn (funext (h k p hd hk))
      simp [hk,hp]
    · simp [hk]

/-- Uniform measurability in the whole sequence of binary streams. -/
theorem measurable_enumeratedBinaryCover : Measurable enumeratedBinaryCover := by
  apply measurable_pi_iff.mpr
  intro bit
  apply measurable_to_bool
  unfold enumeratedBinaryCover
  cases hd : Encodable.decode (α := ℕ × List Bool) bit with
  | none => simp
  | some z =>
    rcases z with ⟨k,p⟩
    by_cases hk : k < p.length
    · have hEval : Measurable (fun x : ℕ → ℕ → Bool => x (p.length-(k+1))) := measurable_pi_apply _
      convert (measurableSet_binaryWordCylinder p).preimage hEval using 1
      ext x
      simp [hk,enumeratedPrefix_eq_iff]
    · simp [hk]

end LeanPapers.DirectSums.Risk
