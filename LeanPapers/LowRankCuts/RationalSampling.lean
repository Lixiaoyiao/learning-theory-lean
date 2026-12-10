import LeanPapers.LowRankCuts.RealSpectralLearner
import LeanPapers.LowRankCuts.PrefixChain
import Mathlib.Data.Rat.Floor

/-! Casts of the sampled rational computations used by the learner. -/

namespace LeanPapers.LowRankCuts

def realCast {Ω : Type*} (f : Ω → ℚ) : Ω → ℝ := fun x => (f x : ℝ)

@[simp] theorem realCast_apply {Ω : Type*} (f : Ω → ℚ) (x : Ω) :
    realCast f x = (f x : ℝ) := rfl

def rationalSampleSum {Ω : Type*} (f : Ω → ℚ) :
    (m : ℕ) → Samples Ω m → ℚ
  | 0, _ => 0
  | m + 1, z => f z.1 + rationalSampleSum f m z.2

theorem rationalSampleSum_cast {Ω : Type*} (f : Ω → ℚ) (m : ℕ) (z : Samples Ω m) :
    (rationalSampleSum f m z : ℝ) = sampleSum (realCast f) m z := by
  induction m with
  | zero => simp [rationalSampleSum, sampleSum]
  | succ m ih => simp [rationalSampleSum, sampleSum, ih]

def rationalSampleMean {Ω : Type*} (f : Ω → ℚ) (m : ℕ) (z : Samples Ω m) : ℚ :=
  rationalSampleSum f m z / m

theorem rationalSampleMean_cast {Ω : Type*} (f : Ω → ℚ) (m : ℕ) (z : Samples Ω m) :
    (rationalSampleMean f m z : ℝ) = sampleMean (realCast f) m z := by
  simp [rationalSampleMean, sampleMean, rationalSampleSum_cast, div_eq_mul_inv, mul_comm]

theorem median_cast (xs : List ℚ) :
    ((median (0 : ℚ) xs : ℚ) : ℝ) = median 0 (xs.map (Rat.cast : ℚ → ℝ)) := by
  have hsort := List.map_mergeSort (l := xs) (f := (Rat.cast : ℚ → ℝ))
    (r := fun a b => decide (a ≤ b)) (s := fun a b => decide (a ≤ b))
    (fun a _ b _ => by simp only [Rat.cast_le])
  change (((xs.mergeSort fun a b => decide (a ≤ b)).getD (xs.length / 2) (0 : ℚ)) : ℝ) =
    ((xs.map (Rat.cast : ℚ → ℝ)).mergeSort fun a b => decide (a ≤ b)).getD
      ((xs.map (Rat.cast : ℚ → ℝ)).length / 2) 0
  rw [← hsort, List.length_map]
  simpa only [Rat.cast_zero] using
    (List.getD_map (xs.mergeSort fun a b => decide (a ≤ b)) (d := (0 : ℚ))
      (n := xs.length / 2) (Rat.cast : ℚ → ℝ)).symm

theorem sampleValues_map {Ω A B : Type*} (f : Ω → A) (h : A → B)
    (m : ℕ) (z : Samples Ω m) :
    (sampleValues f m z).map h = sampleValues (h ∘ f) m z := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sampleValues, ih]

def rationalMedianOfMeans {Ω : Type*} (f : Ω → ℚ) (m b : ℕ)
    (z : Samples (Samples Ω m) b) : ℚ :=
  median 0 (sampleValues (rationalSampleMean f m) b z)

theorem rationalMedianOfMeans_cast {Ω : Type*} (f : Ω → ℚ) (m b : ℕ)
    (z : Samples (Samples Ω m) b) :
    (rationalMedianOfMeans f m b z : ℝ) = medianOfMeans (realCast f) m b z := by
  calc
    _ = median (0 : ℝ) ((sampleValues (rationalSampleMean f m) b z).map (Rat.cast : ℚ → ℝ)) :=
      median_cast _
    _ = _ := by
      unfold medianOfMeans
      rw [sampleValues_map]
      simp only [Function.comp_def, rationalSampleMean_cast]

theorem rationalClip_cast (x : ℚ) : (rationalClip x : ℝ) = clip x := by
  simp [rationalClip, clip, Monotone.map_max Rat.cast_mono, Monotone.map_min Rat.cast_mono]

@[simp] theorem ratNatCeil_cast (x : ℚ) : ⌈(x : ℝ)⌉₊ = ⌈x⌉₊ := by
  rw [← Int.ceil_toNat, Rat.ceil_cast, Int.ceil_toNat]

end LeanPapers.LowRankCuts
