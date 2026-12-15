import Juntas.Rounding
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Integer linear systems. For a full-column-rank rectangular
system we apply Cramer to the Gram matrix. The same integer
denominator works for all entries of the solution. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Juntas.Mixtures
variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]

def Whole (x : ℝ) := ∃ z : ℤ, x = z

theorem Whole.mul {a b : ℝ} (ha : Whole a) (hb : Whole b) : Whole (a*b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x*y,by simp⟩

omit [DecidableEq I] in
theorem whole_sum {f : I → ℝ} (h : ∀ i, Whole (f i)) : Whole (∑ i, f i) := by
  choose z hz using h
  exact ⟨∑ i, z i,by simp [hz]⟩

theorem whole_det {A : Matrix I I ℝ} (h : ∀ i j, Whole (A i j)) : Whole A.det := by
  choose B hb using h
  let B' := Matrix.of B
  have he : (Int.castRingHom ℝ).mapMatrix B' = A := by
    ext i j
    exact (hb i j).symm
  exact ⟨B'.det,he ▸ ((Int.castRingHom ℝ).map_det B').symm⟩

theorem whole_solve {G : Matrix I I ℝ} (hg : Function.Injective G.mulVec)
    (hi : ∀ i j, Whole (G i j)) {x : I → ℝ} (hx : ∀ i, Whole ((G *ᵥ x) i)) :
    ∀ i, Whole (G.det*x i) := by
  have he : G.det • x = G.cramer (G *ᵥ x) := by
    apply hg
    rw [mulVec_smul,mulVec_cramer]
  intro i
  change Whole ((G.det • x) i)
  rw [he,cramer_apply]
  apply whole_det
  intro a b
  rw [updateCol_apply]
  split
  · exact hx _
  exact hi _ _

omit [DecidableEq I] in
theorem gram_inj (A : Matrix Y I ℝ) (ha : Function.Injective A.mulVec) :
    Function.Injective (Aᵀ*A).mulVec := by
  have he : Function.Injective A.mulVecLin := ha
  have hk := (ker_mulVecLin_transpose_mul_self A).trans (LinearMap.ker_eq_bot.mpr he)
  exact (LinearMap.ker_eq_bot.mp hk : Function.Injective (Aᵀ*A).mulVecLin)

omit [DecidableEq I] [Fintype I] in
theorem gram_whole {A : Matrix Y I ℝ} (hi : ∀ i j, Whole (A i j)) :
    ∀ i j, Whole ((Aᵀ*A) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  exact whole_sum fun y => (hi y i).mul (hi y j)

omit [DecidableEq I] [Fintype I] in
theorem gram_bound {A : Matrix Y I ℝ} {D : ℕ} (ha : ∀ i j, |A i j| ≤ D) (i j : I) :
    |(Aᵀ*A) i j| ≤ Fintype.card Y * (D:ℝ)^2 := by
  rw [Matrix.mul_apply]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (b := ∑ _ : Y, (D:ℝ)^2) (sum_le_sum ?_) (by simp)
  intro y _
  rw [abs_mul,sq]
  exact mul_le_mul (ha y i) (ha y j) (abs_nonneg _) (by positivity)

theorem det_bound {A : Matrix Y I ℝ} {D : ℕ} (ha : ∀ i j, |A i j| ≤ D) :
    |(Aᵀ*A).det| ≤ (Fintype.card I).factorial *
      (Fintype.card Y * (D:ℝ)^2)^Fintype.card I := by
  simpa only [nsmul_eq_mul] using
    (Matrix.det_le (abv := AbsoluteValue.abs) (A := Aᵀ*A) (gram_bound ha))

theorem gram_solution {A : Matrix Y I ℝ} (ha : Function.Injective A.mulVec)
    (hi : ∀ i j, Whole (A i j)) {x : I → ℝ} (hx : ∀ y, Whole ((A *ᵥ x) y)) :
    ∀ i, Whole ((Aᵀ*A).det*x i) := by
  refine whole_solve (gram_inj _ ha) (gram_whole hi) ?_
  intro i
  rw [← mulVec_mulVec]
  exact whole_sum (fun y => (hi y i).mul (hx y))

end Juntas.Mixtures
