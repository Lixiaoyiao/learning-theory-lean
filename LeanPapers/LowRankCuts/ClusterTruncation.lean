import LeanPapers.LowRankCuts.ReadHolder
import LeanPapers.LowRankCuts.SweepBudget
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Degree truncation of the product on a fixed fiber (Lemma B.5). -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {A : Type*} [Fintype A]

def clusterTruncation (u : A → ℝ) (ℓ : ℕ) : ℝ :=
  ∑ C ∈ (Finset.univ.powerset).filter (fun C : Finset A => C.card ≤ ℓ), ∏ i ∈ C, -u i

theorem clusterTruncation_exact (u : A → ℝ) {ℓ : ℕ} (hℓ : Fintype.card A ≤ ℓ) :
    clusterTruncation u ℓ = ∏ i, (1-u i) := by
  rw [clusterTruncation, Finset.filter_true_of_mem]
  · simpa only [sub_eq_add_neg] using (Finset.prod_one_add (f := fun i => -u i) Finset.univ).symm
  · intro C _
    exact (Finset.card_le_univ C).trans hℓ

/-- At degree greater than `ℓ`, reweighting each selected factor by `exp 1`
pays for the factor `exp (-ℓ)` outside the product. -/
theorem clusterTruncation_error (u : A → ℝ) (ℓ : ℕ) :
    |(∏ i, (1-u i)) - clusterTruncation u ℓ| ≤
      Real.exp (-(ℓ : ℝ) + Real.exp 1 * ∑ i, |u i|) := by
  let S : Finset (Finset A) := Finset.univ.powerset
  let F := S.filter (fun C => ¬C.card ≤ ℓ)
  let monomial (C : Finset A) := ∏ i ∈ C, -u i
  have hprod : (∏ i, (1-u i)) = ∑ C ∈ S, monomial C := by
    simpa only [sub_eq_add_neg] using Finset.prod_one_add (f := fun i => -u i) Finset.univ
  have heq : (∏ i, (1-u i)) - clusterTruncation u ℓ = ∑ C ∈ F, monomial C := by
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun C => C.card ≤ ℓ) monomial
    rw [hprod, ← hsplit]
    change (clusterTruncation u ℓ + _) - clusterTruncation u ℓ = _
    ring
  rw [heq]
  calc
    _ ≤ ∑ C ∈ F, |monomial C| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ C ∈ S, Real.exp (-(ℓ : ℝ)) * ∏ i ∈ C, Real.exp 1 * |u i| := by
      refine (Finset.sum_le_sum (s := F) ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity))
      intro C hC
      have hd : (ℓ : ℝ) ≤ C.card := by
        exact_mod_cast (lt_of_not_ge (Finset.mem_filter.mp hC).2).le
      simp only [monomial, Finset.abs_prod, abs_neg, Finset.prod_mul_distrib, Finset.prod_const,
        ← Real.exp_nat_mul, mul_one, ← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
        (Real.one_le_exp_iff.mpr (by linarith))
    _ = Real.exp (-(ℓ : ℝ)) * ∏ i, (1 + Real.exp 1 * |u i|) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
    _ ≤ Real.exp (-(ℓ : ℝ) + Real.exp 1 * ∑ i, |u i|) := by
      rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Finset.prod_le_prod (fun _ _ => by positivity)
        (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (Real.exp 1 * |u i|))

/-- A fourth-moment bound for truncating centered cluster indicators.
Taking the degree linear in the mass bound and in `log (1/γ)` gives the
desired fourth-moment error by comparing the exponent to `20 * log γ`. -/
theorem clusterTruncation_fourthMoment {n r : ℕ} (hr : 0 < r)
    (S : A → Finset (Fin n)) (T : A → Cube (Fin n) → ℝ)
    (hbit : ∀ i x, T i x = 0 ∨ T i x = 1)
    (hdep : ∀ i, CubeDependsOn (S i) (T i))
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ S i)).card ≤ r)
    (hp : ∀ i, average (T i) ≤ 1/2) (ℓ : ℕ) :
    let p := fun i => average (T i)
    let U := fun i x => (T i x - p i) / (1-p i)
    let μ := ∑ i, p i
    let t := 4 * Real.exp 1
    average (fun x => ((∏ i, (1-U i x)) - clusterTruncation (fun i => U i x) ℓ)^4) ≤
      Real.exp (-4 * (ℓ : ℝ) + 2*t*μ + μ*(Real.exp ((r : ℝ)*t)-1)/(r : ℝ)) := by
  let p (i : A) := average (T i)
  let U (i : A) (x : Cube (Fin n)) := (T i x - p i) / (1-p i)
  let μ := ∑ i, p i
  let t := 4 * Real.exp 1
  let K := -4 * (ℓ : ℝ) + 2*t*μ
  have hp₀ (i : A) : 0 ≤ p i :=
    average_nonneg (fun x => (hbit i x).elim (fun h => by rw [h]) (fun h => by rw [h]; norm_num))
  have hU (x : Cube (Fin n)) (i : A) : |U i x| ≤ T i x + 2 * p i := by
    have hpos : 0 < 1 - p i := by linarith [hp i]
    rcases hbit i x with h | h
    · simp only [U, h, zero_sub, abs_div, abs_neg, abs_of_nonneg (hp₀ i),
        abs_of_pos hpos, zero_add]
      apply (div_le_iff₀ hpos).mpr
      nlinarith [mul_nonneg (hp₀ i) (sub_nonneg.mpr (hp i))]
    · simp only [U, h, div_self hpos.ne', abs_one]
      linarith [hp₀ i]
  have hsum (x : Cube (Fin n)) : (∑ i, |U i x|) ≤ (∑ i, T i x) + 2*μ := by
    have ht := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hU x i)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, μ] using ht
  calc
    _ ≤ average (fun x : Cube (Fin n) => Real.exp K * Real.exp (t * ∑ i, T i x)) := by
      apply average_mono
      intro x
      let z := (∏ i, (1-U i x)) - clusterTruncation (fun i => U i x) ℓ
      have hz := clusterTruncation_error (fun i => U i x) ℓ
      change z^4 ≤ _
      have h4 := pow_le_pow_left₀ (abs_nonneg z) hz 4
      rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ z^4)] at h4
      refine h4.trans ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [K, t]
      push_cast
      have hh := mul_le_mul_of_nonneg_left (hsum x) (Real.exp_pos 1).le
      linarith
    _ = Real.exp K * average (fun x : Cube (Fin n) => Real.exp (t * ∑ i, T i x)) :=
      average_const_mul _ _
    _ ≤ Real.exp K * Real.exp (μ*(Real.exp ((r : ℝ)*t)-1)/(r : ℝ)) :=
      mul_le_mul_of_nonneg_left (read_exp_moment hr S T hbit hdep hread t) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]

/-- The explicit degree budget in B.5 gives fourth-moment error at most `γ^20`. -/
theorem clusterTruncation_fourthMoment_le {n r : ℕ} (hr : 0 < r)
    (S : A → Finset (Fin n)) (T : A → Cube (Fin n) → ℝ)
    (hbit : ∀ i x, T i x = 0 ∨ T i x = 1)
    (hdep : ∀ i, CubeDependsOn (S i) (T i))
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ S i)).card ≤ r)
    (hp : ∀ i, average (T i) ≤ 1/2) (ℓ : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hdegree : let μ := ∑ i, average (T i)
               let t := 4 * Real.exp 1
               2*t*μ + μ*(Real.exp ((r : ℝ)*t)-1)/(r : ℝ) - 20 * Real.log γ ≤ 4 * (ℓ : ℝ)) :
    let U := fun i x => (T i x - average (T i)) / (1-average (T i))
    average (fun x => ((∏ i, (1-U i x)) - clusterTruncation (fun i => U i x) ℓ)^4) ≤ γ^20 := by
  have h := clusterTruncation_fourthMoment hr S T hbit hdep hread hp ℓ
  refine h.trans ?_
  rw [← Real.exp_log hγ, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  dsimp only at hdegree
  linarith

private theorem l2_product_le_of_abs {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ)
    (hg : ∀ x, |g x| ≤ 1) : l2Norm (fun x => f x * g x) ≤ l2Norm f := by
  apply Real.sqrt_le_sqrt
  apply average_mono
  intro x
  have h := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hg x)
  rw [sq_abs, one_pow] at h
  calc
    (f x * g x)^2 = (f x)^2 * (g x)^2 := mul_pow _ _ _
    _ ≤ (f x)^2 * 1 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = (f x)^2 := mul_one _

private theorem l2_product_le_of_fourth {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : average (fun x => f x ^ 4) ≤ 16)
    (hg : average (fun x => g x ^ 4) ≤ γ^20) :
    l2Norm (fun x => f x * g x) ≤ 2 * γ^5 := by
  have h₁ : l2Norm (fun x => f x ^ 2) ≤ 4 := by
    unfold l2Norm l2Sq
    have h : (fun x => (f x ^ 2)^2) = (fun x => f x ^ 4) := by ext x; ring
    rw [h]
    simpa only [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
      using Real.sqrt_le_sqrt hf
  have h₂ : l2Norm (fun x => g x ^ 2) ≤ γ^10 := by
    unfold l2Norm l2Sq
    have h : (fun x => (g x ^ 2)^2) = (fun x => g x ^ 4) := by ext x; ring
    rw [h]
    simpa only [show γ^20 = (γ^10)^2 by ring, Real.sqrt_sq (pow_nonneg hγ 10)]
      using Real.sqrt_le_sqrt hg
  have he : l2Sq (fun x => f x * g x) = correlation (fun x => f x ^ 2) (fun x => g x ^ 2) := by
    unfold l2Sq correlation
    congr 1
    ext x
    ring
  have hh := (le_abs_self _).trans (abs_correlation_le (fun x => f x ^ 2) (fun x => g x ^ 2))
  have hbound := mul_le_mul h₁ h₂ (by unfold l2Norm; positivity) (by norm_num : (0:ℝ) ≤ 4)
  have hb := Real.sqrt_le_sqrt ((he.le.trans hh).trans hbound)
  rw [show (4:ℝ) * γ ^ 10 = (2 * γ^5)^2 by ring, Real.sqrt_sq (by positivity)] at hb
  exact hb

/-- Short-factor replacement followed by long-product truncation in Lemma B.5.
Here `long` includes its normalizing factor and `trunc` has the same factor. -/
theorem clusterTruncation_combined_l2 {Ω : Type*} [Fintype Ω]
    (short approx long trunc : Ω → ℝ) {γ δ : ℝ} (hγ : 0 ≤ γ)
    (hshort : l2Norm (fun x => short x - approx x) ≤ δ)
    (hlong : ∀ x, |long x| ≤ 1)
    (happrox : average (fun x => approx x ^ 4) ≤ 16)
    (htrunc : average (fun x => (long x - trunc x)^4) ≤ γ^20) :
    l2Norm (fun x => short x * long x - approx x * trunc x) ≤ δ + 2 * γ^5 := by
  let f (x : Ω) := (short x - approx x) * long x
  let g (x : Ω) := approx x * (long x - trunc x)
  have he : (fun x => short x * long x - approx x * trunc x) = fun x => f x + g x := by
    ext x
    dsimp [f, g]
    ring
  rw [he]
  exact (l2Norm_add_le f g).trans (add_le_add
    ((l2_product_le_of_abs _ _ hlong).trans hshort)
    (l2_product_le_of_fourth _ _ hγ happrox htrunc))

end
end LeanPapers.LowRankCuts
