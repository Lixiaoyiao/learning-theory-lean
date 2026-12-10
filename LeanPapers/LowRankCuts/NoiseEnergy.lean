import LeanPapers.LowRankCuts.Walsh
import Mathlib.Algebra.Ring.GeomSum

/-! The vertex and pair observables of Lemma B.9, with direct query formulas. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

/-- Flip a prescribed bit. -/
def flipBit {I : Type*} [DecidableEq I] (i : I) (x : Cube I) : Cube I :=
  Function.update x i (!(x i))

@[simp] theorem flipBit_self {I : Type*} [DecidableEq I] (i : I) (x : Cube I) :
    flipBit i x i = !(x i) := by simp [flipBit]

@[simp] theorem flipBit_of_ne {I : Type*} [DecidableEq I] {i j : I}
    (h : j ≠ i) (x : Cube I) : flipBit i x j = x j := by simp [flipBit, h]

@[simp] theorem flipBit_flipBit {I : Type*} [DecidableEq I] (i : I) (x : Cube I) :
    flipBit i (flipBit i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · rw [flipBit_of_ne h, flipBit_of_ne h]

theorem flipBit_comm {I : Type*} [DecidableEq I] (i j : I) (x : Cube I) :
    flipBit i (flipBit j x) = flipBit j (flipBit i x) := by
  by_cases h : i = j
  · subst j
    rfl
  funext k
  by_cases hi : k = i
  · subst k
    simp [h]
  by_cases hj : k = j
  · subst k
    simp [hi]
  simp [hi, hj]

private def flipBitEquiv {I : Type*} [DecidableEq I] (i : I) : Cube I ≃ Cube I :=
  ⟨flipBit i, flipBit i, flipBit_flipBit i, flipBit_flipBit i⟩

/-- Fourier modes pick up a minus sign on a flipped coordinate exactly when
that coordinate is in their support. -/
theorem walsh_flipBit {I : Type*} [Fintype I] [DecidableEq I]
    (s x : Cube I) (i : I) :
    walsh s (flipBit i x) = (if s i = true then -1 else 1) * walsh s x := by
  classical
  unfold walsh
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Fintype.prod_eq_mul_prod_subtype_ne
    (fun j => walshBit (s j) (x j)) i]
  have hprod :
      (∏ j : {j // j ≠ i}, walshBit (s j.val) (flipBit i x j.val)) =
        ∏ j : {j // j ≠ i}, walshBit (s j.val) (x j.val) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [flipBit_of_ne j.property]
  rw [hprod, flipBit_self]
  cases hs : s i <;> cases hx : x i <;>
    norm_num [hs, hx, walshBit, bitValue, mul_assoc]

/-- A two-query signed derivative. On a Fourier mode this retains precisely
the frequencies whose support contains the flipped coordinate. -/
def queryDerivative {I : Type*} [DecidableEq I] (i : I) (f : Cube I → ℝ) (x : Cube I) : ℝ :=
  (f x - f (flipBit i x)) / 2

theorem queryDerivative_bounded {I : Type*} [DecidableEq I]
    (i : I) {f : Cube I → ℝ} (hf : IsBounded f) :
    IsBounded (queryDerivative i f) := by
  intro x
  unfold queryDerivative
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  linarith [abs_sub (f x) (f (flipBit i x)), hf x, hf (flipBit i x)]

/-- A pair derivative is evaluated with the original query and three flips. -/
theorem queryDerivative_pair_formula {I : Type*} [DecidableEq I]
    (i j : I) (f : Cube I → ℝ) (x : Cube I) :
    queryDerivative i (queryDerivative j f) x =
      (f x - f (flipBit j x) - f (flipBit i x) + f (flipBit j (flipBit i x))) / 4 := by
  unfold queryDerivative
  ring

theorem queryDerivative_comm {I : Type*} [DecidableEq I]
    (i j : I) (f : Cube I → ℝ) :
    queryDerivative i (queryDerivative j f) = queryDerivative j (queryDerivative i f) := by
  funext x
  rw [queryDerivative_pair_formula, queryDerivative_pair_formula, flipBit_comm j i]
  ring

theorem walshCoeff_queryDerivative {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (f : Cube I → ℝ) (s : Cube I) :
    walshCoeff (queryDerivative i f) s = if s i = true then walshCoeff f s else 0 := by
  classical
  let w : ℝ := if s i = true then -1 else 1
  have hflip : average (fun x => f (flipBit i x) * walsh s x) =
      w * average (fun x => f x * walsh s x) := by
    have hf := average_equiv (flipBitEquiv i) (fun x => f (flipBit i x) * walsh s x)
    change average (fun x => f (flipBit i (flipBit i x)) * walsh s (flipBit i x)) = _ at hf
    have hs : (fun x => f (flipBit i (flipBit i x)) * walsh s (flipBit i x)) =
        (fun x => w * (f x * walsh s x)) := by
      funext x
      rw [flipBit_flipBit, walsh_flipBit]
      change f x * (w * walsh s x) = _
      ring
    rw [hs, average_const_mul] at hf
    exact hf.symm
  have he : (fun x => queryDerivative i f x * walsh s x) =
      (fun x => (f x * walsh s x - f (flipBit i x) * walsh s x) * (1/2)) := by
    funext x
    unfold queryDerivative
    ring
  rw [walshCoeff, correlation, he, average_mul_const, average_sub, hflip]
  change (walshCoeff f s - w * walshCoeff f s) * (1/2) = _
  cases hs : s i <;> simp [w, hs]
  ring

theorem noiseCorrelation_spectral {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ)
    (f g : Cube I → ℝ) :
    noiseCorrelation α f g = ∑ s, α^walshDegree s * walshCoeff f s * walshCoeff g s := by
  exact (congrArg₂ (noiseCorrelation α) (funext (walsh_inversion f))
    (funext (walsh_inversion g))).trans
      (noiseCorrelation_expansions α (walshCoeff f) (walshCoeff g))

def vertexEnergy {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ) (f : Cube I → ℝ) (i : I) : ℝ :=
  ∑ s : Cube I, if s i = true then α ^ walshDegree s * walshCoeff f s ^ 2 else 0

def pairEnergy {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ) (f : Cube I → ℝ) (i j : I) : ℝ :=
  ∑ s : Cube I, if s i = true ∧ s j = true then α ^ walshDegree s * walshCoeff f s ^ 2 else 0

/-- The expectation of a four-query vertex-energy sample. -/
theorem noiseCorrelation_queryDerivative {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ)
    (f : Cube I → ℝ) (i : I) :
    noiseCorrelation α (queryDerivative i f) (queryDerivative i f) = vertexEnergy α f i := by
  rw [noiseCorrelation_spectral, vertexEnergy]
  apply Finset.sum_congr rfl
  intro s _
  rw [walshCoeff_queryDerivative]
  by_cases hs : s i = true <;> simp [hs, pow_two, mul_assoc]

/-- The expectation of an eight-query pair-energy sample. -/
theorem noiseCorrelation_queryDerivative_pair {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ)
    (f : Cube I → ℝ) (i j : I) :
    noiseCorrelation α (queryDerivative i (queryDerivative j f))
      (queryDerivative i (queryDerivative j f)) = pairEnergy α f i j := by
  rw [noiseCorrelation_spectral, pairEnergy]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [walshCoeff_queryDerivative]
  by_cases hi : s i = true <;> by_cases hj : s j = true <;> simp [hi, hj, pow_two, mul_assoc]

private theorem degree_geometric_bound {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α < 1) (n : ℕ) :
    (n : ℝ) * α^n ≤ (1-α)⁻¹ := by
  have h₀₁ := h₁.le
  have hsum : (n : ℝ) * α ^ n ≤ ∑ k ∈ Finset.range n, α ^ k := by
    calc
      _ = ∑ _k ∈ Finset.range n, α ^ n := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun k hk =>
        pow_le_pow_of_le_one h₀ h₀₁ (Finset.mem_range.mp hk).le)
  rw [← one_div, le_div_iff₀ (sub_pos.mpr h₁)]
  exact (mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr h₀₁)).trans
    (by rw [geom_sum_mul_neg]; simp only [sub_le_self_iff]; positivity)

theorem vertexEnergy_sum_le {I : Type*} [Fintype I] [DecidableEq I]
    {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α < 1) {f : Cube I → ℝ} (hf : IsBounded f) :
    (∑ i, vertexEnergy α f i) ≤ (1-α)⁻¹ := by
  classical
  unfold vertexEnergy
  rw [Finset.sum_comm]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (∑ s : Cube I, (walshDegree s : ℝ) * (α ^ walshDegree s * walshCoeff f s ^ 2))
    ≤ (1-α)⁻¹
  calc
    _ ≤ ∑ s : Cube I, (1-α)⁻¹ * walshCoeff f s ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (degree_geometric_bound h₀ h₁ _) (sq_nonneg _)
    _ = (1-α)⁻¹ * l2Sq f := by rw [← Finset.mul_sum, walsh_parseval]
    _ ≤ _ := by
      have hf' : l2Sq f ≤ 1 := by
        rw [← average_const (Ω := Cube I) 1]
        apply average_mono
        intro x
        rw [← sq_abs]
        simpa only [one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hf x)
      simpa using mul_le_mul_of_nonneg_left hf' (inv_nonneg.mpr (sub_nonneg.mpr h₁.le))

theorem pairEnergy_sum_le {I : Type*} [Fintype I] [DecidableEq I]
    {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α < 1) (f : Cube I → ℝ) (v : I) :
    (∑ u ∈ Finset.univ.erase v, pairEnergy (α^2) f u v) ≤ (1-α)⁻¹ * vertexEnergy α f v := by
  classical
  unfold pairEnergy vertexEnergy
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases hv : s v = true
  · simp only [hv, and_true, if_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase v).filter (fun i => s i = true)).card ≤ walshDegree s :=
      Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    calc
      _ ≤ (walshDegree s : ℝ) * ((α ^ 2) ^ walshDegree s * walshCoeff f s ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = ((walshDegree s : ℝ) * α^walshDegree s) *
          (α^walshDegree s * walshCoeff f s ^ 2) := by rw [pow_right_comm α 2, pow_two]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (degree_geometric_bound h₀ h₁ _)
        (mul_nonneg (pow_nonneg h₀ _) (sq_nonneg _))
  · simp [hv]

end
end LeanPapers.LowRankCuts


