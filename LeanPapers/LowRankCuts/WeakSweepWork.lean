import LeanPapers.LowRankCuts.PrefixSweepWork
import LeanPapers.LowRankCuts.RationalWeak

/-! The executable scalar cost model for the complete rational weak sweep. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

def workProduct {Ω : Type*} (f g : Ω → RationalWork ℚ) (x : Ω) : RationalWork ℚ :=
  let a := f x
  let b := g x
  ⟨a.value * b.value, a.steps + b.steps + 1⟩

def workTerminalFinalize {n K m b t s : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → RationalWork ℚ)
    (seed : PrefixTape (n + 1) m b n × Samples (Samples (Cube (Fin (n + 1))) t) s) :
    RationalWork (Cube (Fin (n + 1)) → RationalWork ℚ) :=
  let trainedPrefix := workPrefixSweep (n + 1) K m b order g n (Nat.le_succ n) seed.1
  let φ := fun i x => workCandidate trainedPrefix.value i ((fullPrefixEquiv order).symm x)
  let co := Vector.ofFn fun i => workMedianOfMeans (workProduct g (φ i)) t s seed.2
  let eval := fun x =>
    let sum := workFinSum (2 * retainedDimension K n) (fun i =>
      let v := φ i x
      ⟨(co.get i).value * v.value, v.steps + 1⟩)
    ⟨rationalClip (sum.value / 2), sum.steps + 3⟩
  ⟨eval, trainedPrefix.steps + ∑ i, (co.get i).steps⟩

def weakTrainWorkPoly (n K m b t s C : ℕ) : ℕ :=
  n * prefixStageWorkPoly (n + 1) K m b C +
    2 * K * (s * (t * (C + (4 * n * K ^ 2 + 1) + 2) + 1) + s ^ 2)

def weakEvalWorkPoly (n K : ℕ) : ℕ :=
  2 * K * (4 * n * K ^ 2 + 3) + 3

theorem workTerminalFinalize_spec {n K m b t s : ℕ} (hK : 0 < K)
    (order : Equiv.Perm (Fin (n + 1))) (g : Cube (Fin (n + 1)) → RationalWork ℚ)
    (seed : PrefixTape (n + 1) m b n × Samples (Samples (Cube (Fin (n + 1))) t) s)
    (C : ℕ) (hC : ∀ x, (g x).steps ≤ C) :
    (fun x => ((workTerminalFinalize (K := K) order g seed).value x).value) =
        rationalTerminalFinalize (K := K) order (fun x => (g x).value) seed ∧
      (workTerminalFinalize (K := K) order g seed).steps ≤ weakTrainWorkPoly n K m b t s C ∧
      (∀ x, ((workTerminalFinalize (K := K) order g seed).value x).steps ≤ weakEvalWorkPoly n K) := by
  let trainedPrefix := workPrefixSweep (n + 1) K m b order g n (Nat.le_succ n) seed.1
  let φ : Fin (2 * retainedDimension K n) → Cube (Fin (n + 1)) → RationalWork ℚ :=
    fun i x => workCandidate trainedPrefix.value i ((fullPrefixEquiv order).symm x)
  let co := Vector.ofFn fun i => workMedianOfMeans (workProduct g (φ i)) t s seed.2
  let d := 2 * retainedDimension K n
  let F := 4 * n * K ^ 2 + 1
  have hd : d ≤ 2 * K := Nat.mul_le_mul_left 2 (retainedDimension_bound hK n)
  obtain ⟨hp, hprefix⟩ := workPrefixSweep_spec (n + 1) K m b hK order g n (Nat.le_succ n) seed.1 C hC
  change trainedPrefix.value = _ at hp
  change trainedPrefix.steps ≤ _ at hprefix
  have hfeat (i : Fin d) (x : Cube (Fin (n + 1))) : (φ i x).steps ≤ F := by
    unfold φ workCandidate
    dsimp only
    rw [hp]
    exact Nat.add_le_add_right (workSampleRationalPrefixFeatures_polynomial hK order _ n
      (Nat.le_succ n) seed.1 _) 1
  have hprod (i : Fin d) (x : Cube (Fin (n + 1))) : (workProduct g (φ i) x).steps ≤ C + F + 1 :=
    Nat.add_le_add_right (Nat.add_le_add (hC x) (hfeat i x)) 1
  have hs (i : Fin d) := workMedianOfMeans_spec (workProduct g (φ i)) t s seed.2 (C + F + 1) (hprod i)
  have hv {k : ℕ} {X : Type} (f : Fin k → X) (i : Fin k) :
      (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
  constructor
  · funext x
    let eval := workFinSum d (fun i => ⟨(co.get i).value * (φ i x).value, (φ i x).steps + 1⟩)
    change rationalClip (eval.value / 2) = _
    unfold eval
    rw [(workFinSum_spec _ _).1]
    dsimp only [rationalTerminalFinalize]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    simp only [co, hv]
    rw [(hs i).1]
    simp only [φ, workProduct, workCandidate_value, hp, rationalTerminalBasis, Function.comp_apply]
  · constructor
    · change trainedPrefix.steps + (∑ i : Fin d, (co.get i).steps) ≤ _
      have hh : (∑ i : Fin d, (co.get i).steps) ≤ d * (s * (t * (C + F + 2) + 1) + s ^ 2) := by
        simp only [co, hv]
        calc
          _ ≤ ∑ _i : Fin d, (s * (t * (C + F + 2) + 1) + s ^ 2) :=
            Finset.sum_le_sum fun i _ => (hs i).2
          _ = _ := by simp
      exact Nat.add_le_add hprefix (hh.trans (Nat.mul_le_mul_right _ hd))
    · intro x
      let eval := workFinSum d (fun i => ⟨(co.get i).value * (φ i x).value, (φ i x).steps + 1⟩)
      change eval.steps + 3 ≤ _
      unfold eval weakEvalWorkPoly
      rw [(workFinSum_spec _ _).2]
      change d + (∑ i : Fin d, ((φ i x).steps + 1)) + 3 ≤ 2 * K * (F + 2) + 3
      have hh : (∑ i : Fin d, ((φ i x).steps + 1)) ≤ d * (F + 1) := by
        calc
          _ ≤ ∑ _i : Fin d, (F + 1) := Finset.sum_le_sum fun i _ => Nat.add_le_add_right (hfeat i x) 1
          _ = _ := by simp
      calc
        _ ≤ d + d * (F + 1) + 3 := Nat.add_le_add_right (Nat.add_le_add_left hh _) _
        _ = d * (F + 2) + 3 := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _

end LeanPapers.LowRankCuts

