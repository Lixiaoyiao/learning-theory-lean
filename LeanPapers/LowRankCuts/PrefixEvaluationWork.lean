import LeanPapers.LowRankCuts.RationalPrimitiveWork
import LeanPapers.LowRankCuts.RationalPrefix

/-! Counted contraction of the actual stored rational prefix chain. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

def workPrefixFeatures : {n d : ℕ} → PrefixChain n d → Cube (Fin n) →
    RationalWork (Vector ℚ d)
  | _, _, .start, _ => ⟨Vector.ofFn (fun _ => 1), 0⟩
  | _, _, .extend earlier keep, x =>
    let prev := workPrefixFeatures earlier (fun i => x i.castSucc)
    let b := rationalBit (x (Fin.last _))
    let coords := Vector.ofFn fun j => workFinSum _ (fun i =>
      ⟨prev.value.get i * (keep (i, false) j + b * keep (i, true) j), 3⟩)
    ⟨Vector.ofFn (fun j => (coords.get j).value), prev.steps + ∑ j, (coords.get j).steps⟩

theorem workPrefixFeatures_value {n d : ℕ} (p : PrefixChain n d) (x : Cube (Fin n)) :
    (workPrefixFeatures p x).value = p.features x := by
  induction p with
  | start => rfl
  | extend earlier keep ih =>
    have hv {m : ℕ} {X : Type} (f : Fin m → X) (i : Fin m) :
        (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
    simp only [workPrefixFeatures, PrefixChain.features, ih, hv, (workFinSum_spec _ _).1]

theorem workPrefixFeatures_extend_steps {n d k : ℕ} (p : PrefixChain n d)
    (keep : Matrix (Fin d × Bool) (Fin k) ℚ) (x : Cube (Fin (n + 1))) :
    (workPrefixFeatures (p.extend keep) x).steps =
      (workPrefixFeatures p (fun i => x i.castSucc)).steps + 4 * d * k := by
  have hv {m : ℕ} {X : Type} (f : Fin m → X) (i : Fin m) :
      (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
  simp only [workPrefixFeatures, hv, (workFinSum_spec _ _).2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  ring

theorem workSampleRationalPrefixFeatures_polynomial {n K m b : ℕ} (hK : 0 < K)
    (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℚ)
    (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) (x : Cube (Fin j)) :
    (workPrefixFeatures (sampleRationalPrefix n K m b order g j hj z) x).steps ≤ 4 * j * K ^ 2 := by
  induction j with
  | zero => simp [sampleRationalPrefix, workPrefixFeatures]
  | succ j ih =>
    let p := sampleRationalPrefix n K m b order g j (by omega) z.1
    let A := rationalStageCovariance order hj g p z.2
    let keep : Matrix (Fin (retainedDimension K j) × Bool)
        (Fin (min (2 * retainedDimension K j) K)) ℚ :=
      fun z i => materializeMatrix (rationalRetainedColumns A K)
        ((rationalExtensionIndex (retainedDimension K j)).symm z) i
    change (workPrefixFeatures (p.extend keep) x).steps ≤ _
    rw [workPrefixFeatures_extend_steps p keep x]
    have hprev := ih (by omega : j ≤ n) z.1 (fun i => x i.castSucc)
    have hd := retainedDimension_bound hK j
    have hk := retainedDimension_bound hK (j + 1)
    change min (2 * retainedDimension K j) K ≤ K at hk
    apply (Nat.add_le_add hprev (show 4 * retainedDimension K j * min (2 * retainedDimension K j) K ≤
      4 * K * K from Nat.mul_le_mul (Nat.mul_le_mul_left 4 hd) hk)).trans_eq
    ring

end LeanPapers.LowRankCuts
