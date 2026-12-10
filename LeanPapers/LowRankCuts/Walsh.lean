import LeanPapers.LowRankCuts.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Walsh expansion and the finite noise law on the Boolean cube. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

private theorem average_pi_product {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [Nonempty Z]
    (f : I → Z → ℝ) :
    average (fun x : I → Z => ∏ i, f i (x i)) = ∏ i, average (f i) := by
  classical
  simp only [average, Fintype.card_fun, Nat.cast_pow, ← inv_pow, ← Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- The one-coordinate character of a subset marker. -/
def walshBit (included x : Bool) : ℝ := if included then bitValue x else 1

/-- Walsh character on the cube, indexed by the Boolean mask of its support. -/
def walsh {I : Type*} [Fintype I] [DecidableEq I] (s x : Cube I) : ℝ :=
  ∏ i, walshBit (s i) (x i)

/-- Number of coordinates in the Fourier mode. -/
def walshDegree {I : Type*} [Fintype I] [DecidableEq I] (s : Cube I) : ℕ :=
  (Finset.univ.filter (fun i => s i = true)).card

/-- Fourier coefficient with uniform normalization. -/
def walshCoeff {I : Type*} [Fintype I] [DecidableEq I] (f : Cube I → ℝ) (s : Cube I) : ℝ :=
  correlation f (walsh s)

private theorem average_walshBit_mul (a b : Bool) :
    average (fun x => walshBit a x * walshBit b x) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [average, walshBit, bitValue, Fintype.card_bool, Fintype.sum_bool]

private theorem sum_walshBit_mul (x y : Bool) :
    (∑ s : Bool, walshBit s x * walshBit s y) = if x = y then 2 else 0 := by
  cases x <;> cases y <;> norm_num [walshBit, bitValue, Fintype.sum_bool]

/-- Orthogonality and unit length of the characters. -/
theorem walsh_orthonormal {I : Type*} [Fintype I] [DecidableEq I] (s t : Cube I) :
    correlation (walsh s) (walsh t) = if s = t then 1 else 0 := by
  classical
  unfold correlation walsh
  simp_rw [← Finset.prod_mul_distrib]
  rw [average_pi_product (fun i b => walshBit (s i) b * walshBit (t i) b)]
  simp_rw [average_walshBit_mul]
  by_cases h : s = t
  · subst t
    simp
  · rw [if_neg h]
    have hExists : ∃ i, s i ≠ t i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hExists
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The dual character kernel on points of the cube. -/
theorem sum_walsh_kernel {I : Type*} [Fintype I] [DecidableEq I] (x y : Cube I) :
    (∑ s : Cube I, walsh s x * walsh s y) =
      if x = y then (Fintype.card (Cube I) : ℝ) else 0 := by
  classical
  unfold walsh
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => walshBit b (x i) * walshBit b (y i))]
  simp_rw [sum_walshBit_mul]
  by_cases h : x = y
  · subst y
    simp [Fintype.card_bool]
  · rw [if_neg h]
    have hExists : ∃ i, x i ≠ y i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hExists
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Inversion of the normalized finite Walsh transform. -/
theorem walsh_inversion {I : Type*} [Fintype I] [DecidableEq I] (f : Cube I → ℝ) (x : Cube I) :
    f x = ∑ s : Cube I, walshCoeff f s * walsh s x := by
  classical
  let N : ℝ := Fintype.card (Cube I)
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Cube I) ≠ 0)
  symm
  calc
    _ = N⁻¹ * ∑ y : Cube I, f y * ∑ s : Cube I, walsh s y * walsh s x := by
      simp only [walshCoeff, correlation, average, N, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by
      simp_rw [sum_walsh_kernel]
      rw [Finset.sum_eq_single x]
      · rw [if_pos rfl]
        field_simp [N]
        exact mul_comm _ _
      · intro y _ hy
        rw [if_neg hy, mul_zero]
      · simp

/-- Parseval with the same uniform normalization. -/
theorem walsh_parseval {I : Type*} [Fintype I] [DecidableEq I] (f : Cube I → ℝ) :
    (∑ s : Cube I, walshCoeff f s ^ 2) = l2Sq f := by
  symm
  calc
    l2Sq f = average (fun x => f x * f x) := by simp [l2Sq, pow_two]
    _ = average (fun x => f x * ∑ s : Cube I, walshCoeff f s * walsh s x) := by
      apply congrArg average
      funext x
      rw [← walsh_inversion f x]
    _ = ∑ s : Cube I, average (fun x => f x * (walshCoeff f s * walsh s x)) := by
      simp only [average, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ s : Cube I, walshCoeff f s ^ 2 := by
      apply Finset.sum_congr rfl
      intro s _
      have he : (fun x => f x * (walshCoeff f s * walsh s x)) =
          (fun x => walshCoeff f s * (f x * walsh s x)) := by
        funext x
        ring
      rw [he, average_const_mul, pow_two]
      rfl

/-- One-coordinate mass of an `α`-correlated uniform pair of bits. -/
def noiseBitMass (α : ℝ) (p : Bool × Bool) : ℝ :=
  (1 + α * bitValue p.1 * bitValue p.2) / 4

/-- Independent product law of the correlated pairs. -/
def noisePairMass {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ) (p : I → Bool × Bool) : ℝ :=
  ∏ i, noiseBitMass α (p i)

theorem noiseBitMass_nonneg {α : ℝ} (h₀ : -1 ≤ α) (h₁ : α ≤ 1) (p : Bool × Bool) :
    0 ≤ noiseBitMass α p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [noiseBitMass, bitValue] <;> linarith

theorem noisePairMass_nonneg {I : Type*} [Fintype I] [DecidableEq I] {α : ℝ}
    (h₀ : -1 ≤ α) (h₁ : α ≤ 1) (p : I → Bool × Bool) : 0 ≤ noisePairMass α p :=
  Finset.prod_nonneg (fun i _ => noiseBitMass_nonneg h₀ h₁ (p i))

theorem noisePairMass_sum {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ) :
    (∑ p : I → Bool × Bool, noisePairMass α p) = 1 := by
  classical
  unfold noisePairMass
  rw [← Fintype.prod_sum]
  have h : (∑ p : Bool × Bool, noiseBitMass α p) = 1 := by
    rw [Fintype.sum_prod_type]
    norm_num [noiseBitMass, bitValue, Fintype.sum_bool]
    ring
  simp [h]

def noiseCorrelation {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ) (f g : Cube I → ℝ) : ℝ :=
  ∑ p : I → Bool × Bool, noisePairMass α p * f (fun i => (p i).1) * g (fun i => (p i).2)

private theorem noiseBit_walsh (α : ℝ) (a b : Bool) :
    (∑ p : Bool × Bool, noiseBitMass α p * walshBit a p.1 * walshBit b p.2) =
      if a = b then (if a = true then α else 1) else 0 := by
  rw [Fintype.sum_prod_type]
  cases a <;> cases b <;> norm_num [noiseBitMass, walshBit, bitValue, Fintype.sum_bool] <;> ring

/-- The noise operator acts diagonally on Walsh modes. -/
theorem noiseCorrelation_walsh {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ) (s t : Cube I) :
    noiseCorrelation α (walsh s) (walsh t) =
      if s = t then α ^ walshDegree s else 0 := by
  classical
  unfold noiseCorrelation noisePairMass walsh
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i p => noiseBitMass α p * walshBit (s i) p.1 * walshBit (t i) p.2)]
  simp_rw [noiseBit_walsh]
  by_cases h : s = t
  · subst t
    simp only [if_true]
    rw [← Finset.prod_filter]
    simp [walshDegree]
  · rw [if_neg h]
    have hExists : ∃ i, s i ≠ t i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hExists
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Noise correlation for finite Walsh expansions with explicit coefficients. -/
theorem noiseCorrelation_expansions {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ)
    (a b : Cube I → ℝ) :
    noiseCorrelation α (fun x => ∑ s, a s * walsh s x) (fun y => ∑ t, b t * walsh t y) =
      ∑ s : Cube I, α ^ walshDegree s * a s * b s := by
  classical
  have hbilin : noiseCorrelation α (fun x => ∑ s, a s * walsh s x)
        (fun y => ∑ t, b t * walsh t y) =
      ∑ s : Cube I, ∑ t : Cube I, a s * b t * noiseCorrelation α (walsh s) (walsh t) := by
    let entry (p : I → Bool × Bool) (s t : Cube I) :=
      a s * b t * (noisePairMass α p * walsh s (fun i => (p i).1) * walsh t (fun i => (p i).2))
    calc
      _ = ∑ p : I → Bool × Bool, ∑ s : Cube I, ∑ t : Cube I, entry p s t := by
        unfold noiseCorrelation
        apply Finset.sum_congr rfl
        intro p _
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        unfold entry
        ring
      _ = ∑ s : Cube I, ∑ t : Cube I, ∑ p : I → Bool × Bool, entry p s t := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_comm]
      _ = _ := by
        simp only [entry, noiseCorrelation, Finset.mul_sum]
  rw [hbilin]
  apply Finset.sum_congr rfl
  intro s _
  simp only [noiseCorrelation_walsh]
  rw [Finset.sum_eq_single s]
  · rw [if_pos rfl]
    ring
  · intro t _ hn
    rw [if_neg (Ne.symm hn), mul_zero]
  · simp

end
end LeanPapers.LowRankCuts



