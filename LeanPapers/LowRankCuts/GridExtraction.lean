import LeanPapers.LowRankCuts.ReadMarkers
import LeanPapers.LowRankCuts.SweepBudget
import LeanPapers.LowRankCuts.WidthCutRank
import Mathlib.Analysis.Normed.Module.Basic

/-! Two-variable Fourier coefficient extraction on the grid used in Appendix B. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators ComplexConjugate Classical

noncomputable section

/-- Grid indices and degrees for polynomials of degree at most `s` in each variable. -/
abbrev RootGridIndex (s : ℕ) := Fin (s + 1) × Fin (s + 1)

private def gridRoot (s : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((s + 1 : ℕ) : ℂ))

private theorem gridRoot_primitive (s : ℕ) : IsPrimitiveRoot (gridRoot s) (s + 1) :=
  Complex.isPrimitiveRoot_exp (s + 1) (Nat.succ_ne_zero s)

/-- The integer powers of the primitive root of order `s+1`. -/
def rootGridNode (s : ℕ) (k : Fin (s + 1)) : ℂ := gridRoot s ^ k.val

theorem norm_rootGridNode (s : ℕ) (k : Fin (s + 1)) : ‖rootGridNode s k‖ = 1 := by
  have h := Complex.norm_eq_one_of_pow_eq_one (gridRoot_primitive s).pow_eq_one (Nat.succ_ne_zero s)
  simp [rootGridNode, norm_pow, h]

private def gridWeight1 (s : ℕ) (d k : Fin (s + 1)) : ℂ :=
  ((s + 1 : ℕ) : ℂ)⁻¹ * conj ((rootGridNode s k) ^ d.val)

/-- The weight of a grid point in the functional extracting the selected degree. -/
def gridCoeffWeight (s : ℕ) (d k : RootGridIndex s) : ℂ :=
  gridWeight1 s d.1 k.1 * gridWeight1 s d.2 k.2

private theorem grid_modular_delta {m : ℕ} (d u : Fin m) : m ∣ (m - d.val + u.val) ↔ u = d := by
  have hd := d.isLt
  have hu := u.isLt
  have hm : 0 < m := Nat.zero_le d.val |>.trans_lt hd
  constructor
  · rintro ⟨k, hk⟩
    have hk₀ : 0 < k := by
      by_contra! h
      have hz : k = 0 := by omega
      rw [hz, mul_zero] at hk
      omega
    have hk₂ : k < 2 := by
      apply (Nat.mul_lt_mul_left hm).mp
      omega
    have he : k = 1 := by omega
    simp [he] at hk
    exact Fin.ext (by omega)
  · rintro rfl
    rw [Nat.sub_add_cancel hd.le]

private theorem univariate_grid_orthogonality (s : ℕ) (d u : Fin (s + 1)) :
    (∑ k : Fin (s + 1), gridWeight1 s d k * (rootGridNode s k) ^ u.val) = if u = d then 1 else 0 := by
  have hn : ((s + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  have hterm (k : Fin (s + 1)) :
      gridWeight1 s d k * (rootGridNode s k) ^ u.val =
        ((s + 1 : ℕ) : ℂ)⁻¹ * gridRoot s ^ ((s + 1 - d.val + u.val) * k.val) := by
    unfold gridWeight1 rootGridNode
    rw [← pow_mul, ← pow_mul, Nat.mul_comm k.val d.val, Nat.mul_comm k.val u.val,
      conj_root_power (gridRoot_primitive s) (Nat.succ_ne_zero s) d.isLt.le, mul_assoc, ← pow_add, ← Nat.add_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum, root_power_sum (gridRoot_primitive s)]
  by_cases h : u = d
  · rw [if_pos ((grid_modular_delta d u).mpr h), if_pos h, inv_mul_cancel₀ hn]
  · rw [if_neg (fun hdiv => h ((grid_modular_delta d u).mp hdiv)), if_neg h, mul_zero]

private theorem grid_orthogonality (s : ℕ) (d u : RootGridIndex s) :
    (∑ k : RootGridIndex s, gridCoeffWeight s d k *
      ((rootGridNode s k.1) ^ u.1.val * (rootGridNode s k.2) ^ u.2.val)) = if u = d then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ j : Fin (s + 1), gridWeight1 s d.1 j * (rootGridNode s j) ^ u.1.val) *
        (∑ k : Fin (s + 1), gridWeight1 s d.2 k * (rootGridNode s k) ^ u.2.val) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by unfold gridCoeffWeight; dsimp; ring)
    _ = _ := by
      rw [univariate_grid_orthogonality, univariate_grid_orthogonality]
      by_cases h₁ : u.1 = d.1 <;> by_cases h₂ : u.2 = d.2 <;> simp [Prod.ext_iff, h₁, h₂]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Evaluation from the bounded bidegree coefficient array. -/
def bivarEval {s : ℕ} (a : RootGridIndex s → V) (z t : ℂ) : V :=
  ∑ d, (z ^ d.1.val * t ^ d.2.val) • a d

/-- Extracting a coefficient is exactly a finite linear combination of grid values. -/
theorem grid_extract_coeff {s : ℕ} (a : RootGridIndex s → V) (d : RootGridIndex s) :
    (∑ k, gridCoeffWeight s d k • bivarEval a (rootGridNode s k.1) (rootGridNode s k.2)) = a d := by
  simp only [bivarEval, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, grid_orthogonality]
  have h (u : RootGridIndex s) : (if u = d then (1 : ℂ) else 0) • a u = if u = d then a u else 0 := by
    split <;> simp
  simp [h]

private theorem norm_gridWeight1 (s : ℕ) (d k : Fin (s + 1)) :
    ‖gridWeight1 s d k‖ = (((s + 1 : ℕ) : ℝ)⁻¹) := by
  rw [gridWeight1, norm_mul, norm_inv, Complex.norm_conj, norm_pow, norm_rootGridNode, one_pow, mul_one,
    Complex.norm_natCast]

/-- Every single-coefficient functional has absolute weight sum one. -/
theorem gridCoeffWeight_abs_sum (s : ℕ) (d : RootGridIndex s) : (∑ k, ‖gridCoeffWeight s d k‖) = 1 := by
  have hs : ((s + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  simp only [gridCoeffWeight, norm_mul, norm_gridWeight1, Finset.sum_const, Fintype.card_prod, Fintype.card_fin,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hs, mul_one]

/-- The degrees used in the truncated witness: `a ≤ j ≤ ℓ`. -/
def gridTruncDegrees (s ℓ : ℕ) : Finset (RootGridIndex s) :=
  Finset.univ.filter fun d => d.1.val ≤ ℓ ∧ d.2.val ≤ d.1.val

/-- The combined coefficient functional used in the witness. -/
def gridTruncWeight (s ℓ : ℕ) (R : ℝ) (k : RootGridIndex s) : ℂ :=
  ∑ d ∈ gridTruncDegrees s ℓ, (R : ℂ) ^ d.2.val * gridCoeffWeight s d k

/-- Apply the combined coefficient functional to arbitrary grid values. -/
def readGrid {s : ℕ} (ℓ : ℕ) (R : ℝ) (G : RootGridIndex s → V) : V :=
  ∑ k, gridTruncWeight s ℓ R k • G k

theorem gridTruncDegrees_card_le (s ℓ : ℕ) : (gridTruncDegrees s ℓ).card ≤ (ℓ + 1) ^ 2 := by
  let T := gridTruncDegrees s ℓ
  have hmem (d : T) : d.val.1.val ≤ ℓ ∧ d.val.2.val ≤ d.val.1.val := (Finset.mem_filter.mp d.property).2
  let f (d : T) : Fin (ℓ + 1) × Fin (ℓ + 1) :=
    (⟨d.val.1.val, Nat.lt_succ_of_le (hmem d).1⟩, ⟨d.val.2.val, Nat.lt_succ_of_le ((hmem d).2.trans (hmem d).1)⟩)
  have hf : Function.Injective f := fun d e h =>
    Subtype.ext (Prod.ext (Fin.ext (congrArg (fun p : Fin (ℓ + 1) × Fin (ℓ + 1) => p.1.val) h))
      (Fin.ext (congrArg (fun p : Fin (ℓ + 1) × Fin (ℓ + 1) => p.2.val) h)))
  have h := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod, Fintype.card_coe, T, pow_two] using h

/-- The triangular coefficient extraction weights have the bound used in B.12 and B.15. -/
theorem gridTruncWeight_abs_sum_le (s ℓ : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    (∑ k, ‖gridTruncWeight s ℓ R k‖) ≤ ((ℓ : ℝ) + 1) ^ 2 * R ^ ℓ := by
  let T := gridTruncDegrees s ℓ
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hcount : (T.card : ℝ) ≤ ((ℓ : ℝ) + 1) ^ 2 := by exact_mod_cast gridTruncDegrees_card_le s ℓ
  calc
    _ ≤ ∑ k : RootGridIndex s, ∑ d ∈ T, ‖(R : ℂ) ^ d.2.val * gridCoeffWeight s d k‖ :=
      Finset.sum_le_sum (fun k _ => norm_sum_le T (fun d => (R : ℂ) ^ d.2.val * gridCoeffWeight s d k))
    _ = ∑ d ∈ T, R ^ d.2.val := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR₀]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, gridCoeffWeight_abs_sum, mul_one]
    _ ≤ ∑ _d ∈ T, R ^ ℓ := by
      apply Finset.sum_le_sum
      intro d hd
      have h := (Finset.mem_filter.mp hd).2
      exact pow_le_pow_right₀ hR (h.2.trans h.1)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (pow_nonneg hR₀ _)

theorem readGrid_eq_truncatedCoefficients {s : ℕ} (ℓ : ℕ) (R : ℝ) (a : RootGridIndex s → V) :
    readGrid ℓ R (fun k => bivarEval a (rootGridNode s k.1) (rootGridNode s k.2)) =
      ∑ d ∈ gridTruncDegrees s ℓ, (R : ℂ) ^ d.2.val • a d := by
  simp only [readGrid, gridTruncWeight, Finset.sum_smul, ← smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, grid_extract_coeff]

/-- Uniform perturbations of the grid values propagate with at most the absolute weight sum. -/
theorem norm_readGrid_sub_le {s : ℕ} (ℓ : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (G H : RootGridIndex s → V) (B : ℝ) (hB : 0 ≤ B) (h : ∀ k, ‖G k - H k‖ ≤ B) :
    ‖readGrid ℓ R G - readGrid ℓ R H‖ ≤ (((ℓ : ℝ) + 1) ^ 2 * R ^ ℓ) * B := by
  simp only [readGrid, ← Finset.sum_sub_distrib, ← smul_sub]
  calc
    _ ≤ ∑ k : RootGridIndex s, ‖gridTruncWeight s ℓ R k‖ * ‖G k - H k‖ := by
      simpa only [norm_smul] using norm_sum_le Finset.univ (fun k : RootGridIndex s => gridTruncWeight s ℓ R k • (G k - H k))
    _ ≤ ∑ k : RootGridIndex s, ‖gridTruncWeight s ℓ R k‖ * B :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h k) (norm_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (gridTruncWeight_abs_sum_le s ℓ R hR) hB

section Product

variable {A : Type*} [Fintype A]

private def factorDegree (reg : A → Bool) (S : Finset A) : RootGridIndex (Fintype.card A) :=
  (⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S)⟩,
    ⟨(S.filter fun i => reg i).card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_le_univ S))⟩)

/-- Coefficients of the product whose regular factors include the extra marker variable. -/
def markerProductCoeff (reg : A → Bool) (f : A → ℂ) (d : RootGridIndex (Fintype.card A)) : ℂ :=
  ∑ S : Finset A, if factorDegree reg S = d then ∏ i ∈ S, -f i else 0

/-- Each cluster contributes one factor. The regular factors track their degree in `t`. -/
def markerProduct (reg : A → Bool) (f : A → ℂ) (z t : ℂ) : ℂ :=
  ∏ i, (1 - z * (if reg i then t else 1) * f i)

/-- The marked product has the bidegree required by the grid coefficient extraction. -/
theorem markerProduct_eq_bivarEval (reg : A → Bool) (f : A → ℂ) (z t : ℂ) :
    markerProduct reg f z t = bivarEval (markerProductCoeff reg f) z t := by
  have hfac (i : A) : 1 - z * (if reg i then t else 1) * f i =
      1 + z * ((if reg i then t else 1) * (-f i)) := by ring
  unfold markerProduct
  simp_rw [hfac]
  rw [Finset.prod_one_add, Finset.powerset_univ]
  have hS (S : Finset A) : (∏ i ∈ S, z * ((if reg i then t else 1) * (-f i))) =
      (z ^ (factorDegree reg S).1.val * t ^ (factorDegree reg S).2.val) * (∏ i ∈ S, -f i) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, factorDegree, ← mul_assoc]
    rw [← Finset.prod_filter, Finset.prod_const]
  simp_rw [hS]
  simp only [bivarEval, markerProductCoeff, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  have he (d : RootGridIndex (Fintype.card A)) :
      (z ^ d.1.val * t ^ d.2.val) * (if factorDegree reg S = d then (∏ i ∈ S, -f i) else 0) =
        if d = factorDegree reg S then (z ^ d.1.val * t ^ d.2.val) * (∏ i ∈ S, -f i) else 0 := by
    by_cases hd : d = factorDegree reg S
    · simp [hd]
    · simp [hd, Ne.symm hd]
  simp [he]

/-- Truncating the exceptional product discards terms with more than `ℓ` exceptional factors. -/
def markerProductTrimmedCoeff (reg : A → Bool) (f : A → ℂ) (ℓ : ℕ) (d : RootGridIndex (Fintype.card A)) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Finset A)).filter (fun S => (S.filter fun i => !reg i).card ≤ ℓ),
    if factorDegree reg S = d then ∏ i ∈ S, -f i else 0

/-- Truncation of the exceptional product preserves precisely the low total degrees
used in the extracted witness. -/
theorem markerProductTrimmedCoeff_eq_of_degree_le (reg : A → Bool) (f : A → ℂ) (ℓ : ℕ)
    (d : RootGridIndex (Fintype.card A)) (hd : d.1.val ≤ ℓ) :
    markerProductTrimmedCoeff reg f ℓ d = markerProductCoeff reg f d := by
  unfold markerProductTrimmedCoeff markerProductCoeff
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : factorDegree reg S = d
  · have h := (congrArg (fun k : RootGridIndex (Fintype.card A) => k.1.val) hS).trans_le hd
    have hfilter : (S.filter fun i => !reg i).card ≤ ℓ := (Finset.card_filter_le _ _).trans h
    simp only [if_pos hfilter]
  · simp [hS]

/-- The grid functional on the marked product as a sum over the chosen cluster subsets. -/
theorem readGrid_markerProduct_eq_subset_sum (reg : A → Bool) (f : A → ℂ) (ℓ : ℕ) (R : ℝ) :
    readGrid ℓ R (fun (k : RootGridIndex (Fintype.card A)) => markerProduct reg f
      (rootGridNode _ k.1) (rootGridNode _ k.2)) =
      ∑ S : Finset A, if S.card ≤ ℓ then (R : ℂ) ^ (S.filter fun i => reg i).card * (∏ i ∈ S, -f i) else 0 := by
  simp_rw [markerProduct_eq_bivarEval]
  rw [readGrid_eq_truncatedCoefficients]
  simp only [markerProductCoeff, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  have he (d : RootGridIndex (Fintype.card A)) : (R : ℂ) ^ d.2.val *
      (if factorDegree reg S = d then (∏ i ∈ S, -f i) else 0) =
      if d = factorDegree reg S then (R : ℂ) ^ d.2.val * (∏ i ∈ S, -f i) else 0 := by
    by_cases h : d = factorDegree reg S
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [he]
  rw [Finset.sum_ite_eq']
  have hmem : factorDegree reg S ∈ gridTruncDegrees (Fintype.card A) ℓ ↔ S.card ≤ ℓ := by
    simp [gridTruncDegrees, factorDegree, Finset.card_filter_le]
  by_cases hs : S.card ≤ ℓ
  · rw [if_pos (hmem.mpr hs), if_pos hs]
    rfl
  · rw [if_neg (fun h => hs (hmem.mp h)), if_neg hs]

end Product

section Witness

variable {Ω : Type*} [Fintype Ω]

/-- Complex-valued `L²` with the paper's normalized finite average. -/
def complexL2Norm (f : Ω → ℂ) : ℝ := l2Norm (fun x => ‖f x‖)

/-- Complex-valued `L⁴` with the same normalization. -/
def complexL4Norm (f : Ω → ℂ) : ℝ := Real.sqrt (l2Norm (fun x => ‖f x‖ ^ 2))

private theorem l2Norm_nonneg_mono {f g : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) :
    l2Norm f ≤ l2Norm g := by
  apply Real.sqrt_le_sqrt
  exact average_mono fun x => pow_le_pow_left₀ (hf x) (h x) 2

theorem real_l2Norm_scale (c : ℝ) (hc : 0 ≤ c) (f : Ω → ℝ) :
    l2Norm (fun x => c * f x) = c * l2Norm f := by
  unfold l2Norm l2Sq
  simp_rw [mul_pow, average_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem complexL2Norm_add_le (f g : Ω → ℂ) :
    complexL2Norm (fun x => f x + g x) ≤ complexL2Norm f + complexL2Norm g := by
  exact (l2Norm_nonneg_mono (fun _ => norm_nonneg _) (fun x => norm_add_le (f x) (g x))).trans
    (l2Norm_add_le (fun x => ‖f x‖) (fun x => ‖g x‖))

theorem complexL2Norm_scale (c : ℂ) (f : Ω → ℂ) :
    complexL2Norm (fun x => c * f x) = ‖c‖ * complexL2Norm f := by
  simp only [complexL2Norm, norm_mul, real_l2Norm_scale ‖c‖ (norm_nonneg c)]

theorem complexL2Norm_sum_le {ι : Type*} (S : Finset ι) (f : ι → Ω → ℂ) :
    complexL2Norm (fun x => ∑ i ∈ S, f i x) ≤ ∑ i ∈ S, complexL2Norm (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [complexL2Norm, l2Norm, l2Sq, average]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (complexL2Norm_add_le (f i) (fun x => ∑ j ∈ S, f j x)).trans (add_le_add le_rfl ih)

/-- A finite normalized Cauchy–Schwarz estimate for the product in the witness. -/
theorem complexL2Norm_mul_le (f g : Ω → ℂ) :
    complexL2Norm (fun x => f x * g x) ≤ complexL4Norm f * complexL4Norm g := by
  have h₀ : 0 ≤ complexL2Norm (fun x => f x * g x) := Real.sqrt_nonneg _
  have h₁ : 0 ≤ complexL4Norm f * complexL4Norm g := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ h₀ h₁).mp
  unfold complexL2Norm complexL4Norm
  have hf : 0 ≤ l2Norm (fun x => ‖f x‖ ^ 2) := Real.sqrt_nonneg _
  have hg : 0 ≤ l2Norm (fun x => ‖g x‖ ^ 2) := Real.sqrt_nonneg _
  rw [l2Norm_sq, mul_pow, Real.sq_sqrt hf, Real.sq_sqrt hg]
  simp only [l2Sq, norm_mul, mul_pow]
  have h := abs_correlation_le (fun x => ‖f x‖ ^ 2) (fun x => ‖g x‖ ^ 2)
  exact (le_abs_self _).trans h

theorem complexL4Norm_fourth (f : Ω → ℂ) : complexL4Norm f ^ 4 = average (fun x => ‖f x‖ ^ 4) := by
  have hs : complexL4Norm f ^ 2 = l2Norm (fun x => ‖f x‖ ^ 2) := Real.sq_sqrt (show 0 ≤ l2Norm _ from Real.sqrt_nonneg _)
  rw [show complexL4Norm f ^ 4 = (complexL4Norm f ^ 2) ^ 2 by ring, hs, l2Norm_sq]
  unfold l2Sq
  apply congrArg average
  funext x
  ring

/-- A fourth-moment bound in the form proved for the regular cluster factors. -/
theorem complexL4Norm_le_of_fourthMoment (f : Ω → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : average (fun x => ‖f x‖ ^ 4) ≤ B ^ 4) : complexL4Norm f ≤ B := by
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hB
  rw [complexL4Norm_fourth]
  exact h

theorem l2Norm_realPart_le (f : Ω → ℂ) : l2Norm (fun x => (f x).re) ≤ complexL2Norm f := by
  apply Real.sqrt_le_sqrt
  apply average_mono
  intro x
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f x)) 2

/-- A uniform bound on a pointwise factor bounds its multiplication operator in `L⁴`. -/
theorem complexL4Norm_mul_le_of_norm_le (f g : Ω → ℂ) {A : ℝ} (hA : 0 ≤ A) (hf : ∀ x, ‖f x‖ ≤ A) :
    complexL4Norm (fun x => f x * g x) ≤ A * complexL4Norm g := by
  unfold complexL4Norm
  rw [← Real.sqrt_sq hA, ← Real.sqrt_mul (sq_nonneg A)]
  apply Real.sqrt_le_sqrt
  rw [← real_l2Norm_scale (A ^ 2) (sq_nonneg A)]
  apply l2Norm_nonneg_mono (fun _ => sq_nonneg _)
  intro x
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf x) 2) (sq_nonneg _)

/-- Uniform grid `L⁴` control transfers to the extracted product in normalized `L²`. -/
theorem complexL2Norm_mul_readGrid_le {s : ℕ} (ℓ : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (P₀ : Ω → ℂ) (G : RootGridIndex s → Ω → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ k, complexL4Norm (G k) ≤ B) :
    complexL2Norm (fun x => P₀ x * readGrid ℓ R (fun k => G k x)) ≤
      (((ℓ : ℝ) + 1) ^ 2 * R ^ ℓ) * (complexL4Norm P₀ * B) := by
  have heq (x : Ω) : P₀ x * readGrid ℓ R (fun k => G k x) =
      ∑ k, gridTruncWeight s ℓ R k * (P₀ x * G k x) := by
    simp only [readGrid, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [heq]
  refine (complexL2Norm_sum_le Finset.univ _).trans ?_
  simp only [complexL2Norm_scale]
  calc
    _ ≤ ∑ k, ‖gridTruncWeight s ℓ R k‖ * (complexL4Norm P₀ * B) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (complexL2Norm_mul_le P₀ (G k)).trans (mul_le_mul_of_nonneg_left (hG k) (Real.sqrt_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (gridTruncWeight_abs_sum_le s ℓ R hR) (mul_nonneg (Real.sqrt_nonneg _) hB)

/-- The witness evaluated by the exact Fourier grid functional. -/
def gridWitness {s : ℕ} (ℓ : ℕ) (R : ℝ) (a₀ : ℂ) (P₀ : Ω → ℂ) (G : RootGridIndex s → Ω → ℂ) : Ω → ℂ :=
  fun x => 1 - 2 * a₀ * (P₀ x * readGrid ℓ R (fun k => G k x))

omit [Fintype Ω] in
theorem gridWitness_eq_coefficients {s : ℕ} (ℓ : ℕ) (R : ℝ) (a₀ : ℂ) (P₀ : Ω → ℂ)
    (a : RootGridIndex s → Ω → ℂ) (x : Ω) :
    gridWitness ℓ R a₀ P₀ (fun k y => bivarEval (fun d => a d y) (rootGridNode s k.1) (rootGridNode s k.2)) x =
      1 - 2 * a₀ * (P₀ x * ∑ d ∈ gridTruncDegrees s ℓ, (R : ℂ) ^ d.2.val * a d x) := by
  unfold gridWitness
  rw [readGrid_eq_truncatedCoefficients]
  rfl

omit [Fintype Ω] in
theorem gridWitness_markerProduct_eq_trimmed {A : Type*} [Fintype A] (reg : A → Bool)
    (f : A → Ω → ℂ) (ℓ : ℕ) (R : ℝ) (a₀ : ℂ) (P₀ : Ω → ℂ) :
    gridWitness ℓ R a₀ P₀ (fun (k : RootGridIndex (Fintype.card A)) x =>
      markerProduct reg (fun i => f i x) (rootGridNode _ k.1) (rootGridNode _ k.2)) =
    gridWitness ℓ R a₀ P₀ (fun (k : RootGridIndex (Fintype.card A)) x => bivarEval (markerProductTrimmedCoeff reg (fun i => f i x) ℓ)
      (rootGridNode _ k.1) (rootGridNode _ k.2)) := by
  simp_rw [markerProduct_eq_bivarEval]
  funext x
  rw [gridWitness_eq_coefficients ℓ R a₀ P₀ (fun d y => markerProductCoeff reg (fun i => f i y) d),
    gridWitness_eq_coefficients ℓ R a₀ P₀ (fun d y => markerProductTrimmedCoeff reg (fun i => f i y) ℓ d)]
  apply congrArg (fun a : ℂ => 1 - 2 * a₀ * (P₀ x * a))
  apply Finset.sum_congr rfl
  intro d hd
  rw [markerProductTrimmedCoeff_eq_of_degree_le _ _ _ _ (Finset.mem_filter.mp hd).2.1]

/-- B.12(2) at fixed grid values and the stated fourth-moment bounds. -/
theorem gridWitness_norm_le [Nonempty Ω] {s : ℕ} (ℓ : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (a₀ : ℂ) (ha₀ : ‖a₀‖ ≤ 1) (P₀ : Ω → ℂ) (hP₀ : complexL4Norm P₀ ≤ 2)
    (G : RootGridIndex s → Ω → ℂ) (B : ℝ) (hB : 0 ≤ B) (hG : ∀ k, complexL4Norm (G k) ≤ B) :
    complexL2Norm (gridWitness ℓ R a₀ P₀ G) ≤ 1 + 4 * (((ℓ : ℝ) + 1) ^ 2 * R ^ ℓ) * B := by
  let w (x : Ω) := P₀ x * readGrid ℓ R (fun k => G k x)
  let K := ((ℓ : ℝ) + 1) ^ 2 * R ^ ℓ
  have hw : complexL2Norm w ≤ K * (complexL4Norm P₀ * B) := complexL2Norm_mul_readGrid_le ℓ R hR P₀ G B hB hG
  have hOne : complexL2Norm (fun _ : Ω => (1 : ℂ)) = 1 := by simp [complexL2Norm, l2Norm, l2Sq, average_const]
  have hconst : ‖-(2 * a₀)‖ ≤ 2 := by
    rw [norm_neg, norm_mul]
    norm_num
    linarith
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hR) _)
  have hf : gridWitness ℓ R a₀ P₀ G = fun x => 1 + (-(2 * a₀)) * w x := by
    funext x
    unfold gridWitness w
    ring
  rw [hf]
  refine (complexL2Norm_add_le (fun _ => 1) (fun x => (-(2 * a₀)) * w x)).trans ?_
  rw [hOne, complexL2Norm_scale]
  have htotal := mul_le_mul hconst hw (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have hprod := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP₀ hB) hK
  change _ ≤ 1 + 4 * K * B
  nlinarith

/-- B.15's `L²` perturbation estimate for replacing the product values on the same grid. -/
theorem gridWitness_error_le {s : ℕ} (ℓ : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (a₀ : ℂ) (ha₀ : ‖a₀‖ ≤ 1) (P₀ : Ω → ℂ)
    (G H : RootGridIndex s → Ω → ℂ) (B : ℝ) (hB : 0 ≤ B) (hGH : ∀ k, complexL4Norm (fun x => G k x - H k x) ≤ B) :
    complexL2Norm (fun x => gridWitness ℓ R a₀ P₀ G x - gridWitness ℓ R a₀ P₀ H x) ≤
      2 * (((ℓ : ℝ) + 1) ^ 2 * R ^ ℓ) * complexL4Norm P₀ * B := by
  let w (x : Ω) := P₀ x * readGrid ℓ R (fun k => G k x - H k x)
  have hw := complexL2Norm_mul_readGrid_le ℓ R hR P₀ (fun k x => G k x - H k x) B hB hGH
  have hconst : ‖-(2 * a₀)‖ ≤ 2 := by
    rw [norm_neg, norm_mul]
    norm_num
    linarith
  have hdiff (x : Ω) : gridWitness ℓ R a₀ P₀ G x - gridWitness ℓ R a₀ P₀ H x = (-(2 * a₀)) * w x := by
    simp only [gridWitness, w, readGrid, smul_sub, Finset.sum_sub_distrib]
    ring
  simp_rw [hdiff]
  rw [complexL2Norm_scale]
  have htotal := mul_le_mul hconst hw (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

/-- B.15's weighted error bound when the regular factors are replaced by their truncated sum. -/
theorem gridWitness_regular_replace_error {s : ℕ} (ℓ : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (a₀ : ℂ) (ha₀ : ‖a₀‖ ≤ 1) (P₀ : Ω → ℂ) (E A A' : RootGridIndex s → Ω → ℂ)
    (Be Btail : ℝ) (he₀ : 0 ≤ Be) (ht₀ : 0 ≤ Btail) (hE : ∀ k x, ‖E k x‖ ≤ Be)
    (hTail : ∀ k, complexL4Norm (fun x => A k x - A' k x) ≤ Btail) :
    complexL2Norm (fun x => gridWitness ℓ R a₀ P₀ (fun k y => E k y * A k y) x -
      gridWitness ℓ R a₀ P₀ (fun k y => E k y * A' k y) x) ≤
      2 * (((ℓ : ℝ) + 1) ^ 2 * R ^ ℓ) * complexL4Norm P₀ * Be * Btail := by
  have h (k : RootGridIndex s) : complexL4Norm (fun x => E k x * A k x - E k x * A' k x) ≤ Be * Btail := by
    simp only [← mul_sub]
    exact (complexL4Norm_mul_le_of_norm_le (E k) (fun x => A k x - A' k x) he₀ (hE k)).trans
      (mul_le_mul_of_nonneg_left (hTail k) he₀)
  simpa only [mul_assoc] using gridWitness_error_le ℓ R hR a₀ ha₀ P₀
    (fun k x => E k x * A k x) (fun k x => E k x * A' k x) (Be * Btail) (mul_nonneg he₀ ht₀) h

end Witness

section CutRank

variable {X Y : Type*} [Fintype Y]

/-- Pointwise multiplication of cut matrices multiplies the separated rank bounds. -/
theorem rank_pointwise_mul_le {R : Type*} [Field R] (M N : Matrix X Y R) :
    Matrix.rank (fun x y => M x y * N x y : Matrix X Y R) ≤ M.rank * N.rank := by
  obtain ⟨L, U, hM⟩ := rank_factor M
  obtain ⟨A, B, hN⟩ := rank_factor N
  let T := Fin M.rank × Fin N.rank
  have hr := rank_le_index (fun x y => M x y * N x y : Matrix X Y R)
    (fun k : T => fun x => L k.1 x * A k.2 x) (fun k : T => fun y => U k.1 y * B k.2 y) (by
      intro x y
      change M x y * N x y = ∑ k : Fin M.rank × Fin N.rank, (L k.1 x * A k.2 x) * (U k.1 y * B k.2 y)
      rw [hM x y, hN x y, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring))
  simpa [T, Fintype.card_prod] using hr

/-- A rank-one lift does not increase the rank of the cut matrix. -/
theorem rank_pointwise_separated_mul_le {R : Type*} [Field R] (M : Matrix X Y R) (L : X → R) (U : Y → R) :
    Matrix.rank (fun x y => L x * U y * M x y : Matrix X Y R) ≤ M.rank := by
  obtain ⟨A, B, hM⟩ := rank_factor M
  have h := rank_le_index (fun x y => L x * U y * M x y : Matrix X Y R)
    (fun k x => L x * A k x) (fun k y => U y * B k y) (by
      intro x y
      change L x * U y * M x y = ∑ k, (L x * A k x) * (U y * B k y)
      rw [hM x y, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring))
  simpa using h

/-- The cut matrix obtained by combining the grid-point cut approximations. -/
def gridWitnessMatrix {s : ℕ} (ℓ : ℕ) (R : ℝ) (a₀ : ℂ) (P₀ : Matrix X Y ℂ)
    (G : RootGridIndex s → Matrix X Y ℂ) : Matrix X Y ℂ :=
  fun x y => 1 - 2 * a₀ * (P₀ x y * readGrid ℓ R (fun k => G k x y))

/-- The sum over the explicit grid pays one rank contribution per grid point. -/
theorem gridWitnessMatrix_rank_le {s : ℕ} (ℓ : ℕ) (R : ℝ) (a₀ : ℂ) (P₀ : Matrix X Y ℂ)
    (G : RootGridIndex s → Matrix X Y ℂ) :
    (gridWitnessMatrix ℓ R a₀ P₀ G).rank ≤ 1 + ∑ k, P₀.rank * (G k).rank := by
  obtain ⟨A, B, hP⟩ := rank_factor P₀
  choose L U hG using (fun k : RootGridIndex s => rank_factor (G k))
  let T := Σ k : RootGridIndex s, Fin P₀.rank × Fin (G k).rank
  let l (j : Option T) (x : X) : ℂ := j.elim 1
    (fun k => (-(2 * a₀)) * gridTruncWeight s ℓ R k.1 * (A k.2.1 x * L k.1 k.2.2 x))
  let u (j : Option T) (y : Y) : ℂ := j.elim 1 (fun k => B k.2.1 y * U k.1 k.2.2 y)
  have h := rank_le_index (gridWitnessMatrix ℓ R a₀ P₀ G) l u (by
    intro x y
    unfold gridWitnessMatrix readGrid
    rw [Fintype.sum_option]
    have he : (∑ k : T, l (some k) x * u (some k) y) =
        ∑ k : RootGridIndex s, (-(2 * a₀)) * P₀ x y * (gridTruncWeight s ℓ R k * G k x y) := by
      change (∑ k : Σ k : RootGridIndex s, Fin P₀.rank × Fin (G k).rank, l (some k) x * u (some k) y) = _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.sum_prod_type, hP x y, hG k x y]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin P₀.rank)))]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [l, u, Option.elim_some]
      ring
    rw [he]
    simp only [l, u, Option.elim_none, mul_one, smul_eq_mul, ← Finset.mul_sum]
    ring)
  simpa [T, Fintype.card_sigma, Fintype.card_prod, add_comm] using h

theorem gridWitnessMatrix_rank_le_gridCount {s : ℕ} (ℓ : ℕ) (R : ℝ) (a₀ : ℂ) (P₀ : Matrix X Y ℂ)
    (G : RootGridIndex s → Matrix X Y ℂ) {p q : ℕ} (hP : P₀.rank ≤ p) (hG : ∀ k, (G k).rank ≤ q) :
    (gridWitnessMatrix ℓ R a₀ P₀ G).rank ≤ 1 + (s + 1) ^ 2 * p * q := by
  apply (gridWitnessMatrix_rank_le ℓ R a₀ P₀ G).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _k : RootGridIndex s, p * q :=
      Finset.sum_le_sum (fun k _ => Nat.mul_le_mul hP (hG k))
    _ = _ := by simp [Fintype.card_prod, pow_two, Nat.mul_assoc]

/-- B.15's combined cut certificate from finite grid approximations. The same cube chart
can be instantiated with each prefix of a common bag order. -/
theorem gridWitness_real_cut_certificate {Ω : Type*} [Fintype Ω] {s : ℕ} (ℓ : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (view : Ω → X × Y) (a₀ : ℂ) (ha₀ : ‖a₀‖ ≤ 1) (P₀ : Matrix X Y ℂ)
    (G : RootGridIndex s → Ω → ℂ) (C : RootGridIndex s → Matrix X Y ℂ) {p q : ℕ}
    (hP : P₀.rank ≤ p) (hC : ∀ k, (C k).rank ≤ q) (B : ℝ) (hB : 0 ≤ B)
    (herr : ∀ k, complexL4Norm (fun x => G k x - C k (view x).1 (view x).2) ≤ B) :
    let M := (gridWitnessMatrix ℓ R a₀ P₀ C).map Complex.re
    M.rank ≤ 2 + 2 * (s + 1) ^ 2 * p * q ∧
      l2Norm (fun x => (gridWitness ℓ R a₀ (fun y => P₀ (view y).1 (view y).2) G x).re - M (view x).1 (view x).2) ≤
        2 * (((ℓ : ℝ) + 1) ^ 2 * R ^ ℓ) * complexL4Norm (fun y => P₀ (view y).1 (view y).2) * B := by
  constructor
  · refine (rank_real_part_le _).trans ?_
    have h := Nat.mul_le_mul_left 2 (gridWitnessMatrix_rank_le_gridCount ℓ R a₀ P₀ C hP hC)
    convert h using 1
    ring
  · let P (x : Ω) := P₀ (view x).1 (view x).2
    let H (k : RootGridIndex s) (x : Ω) := C k (view x).1 (view x).2
    have he := l2Norm_realPart_le (fun x => gridWitness ℓ R a₀ P G x - gridWitness ℓ R a₀ P H x)
    simp only [Complex.sub_re] at he
    exact he.trans (gridWitness_error_le ℓ R hR a₀ ha₀ P G H B hB herr)

private theorem l2Norm_mask_le {Ω : Type*} [Fintype Ω] (m f : Ω → ℝ) (hm : ∀ a, |m a| ≤ 1) :
    l2Norm (fun a => m a * f a) ≤ l2Norm f := by
  apply Real.sqrt_le_sqrt
  apply average_mono
  intro a
  have he := pow_le_pow_left₀ (abs_nonneg (m a)) (hm a) 2
  rw [sq_abs, one_pow] at he
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg (f a))).trans_eq (one_mul _)

/-- B.15’s factored and lifted cut certificate. It consumes complex regular-product
approximants on the common grid, and the short and exceptional factors at this cut. -/
theorem gridWitness_lifted_cut_certificate {Ω : Type*} [Fintype Ω] {s : ℕ} (ℓ : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (view : Ω → X × Y) (liftL : X → ℝ) (liftR : Y → ℝ) (hlift : ∀ x, |liftL (view x).1 * liftR (view x).2| ≤ 1)
    (a₀ : ℂ) (ha₀ : ‖a₀‖ ≤ 1) (P₀ : Matrix X Y ℂ) (E C : RootGridIndex s → Matrix X Y ℂ)
    (A : RootGridIndex s → Ω → ℂ) {p e q : ℕ} (hP : P₀.rank ≤ p) (hE : ∀ k, (E k).rank ≤ e)
    (hC : ∀ k, (C k).rank ≤ q) (Be Btail : ℝ) (he₀ : 0 ≤ Be) (ht₀ : 0 ≤ Btail)
    (hEnorm : ∀ k x, ‖E k (view x).1 (view x).2‖ ≤ Be)
    (hTail : ∀ k, average (fun x => ‖A k x - C k (view x).1 (view x).2‖ ^ 4) ≤ Btail ^ 4) :
    ∃ M : Matrix X Y ℝ, M.rank ≤ 2 + 2 * (s + 1) ^ 2 * p * e * q ∧
      l2Norm (fun x => liftL (view x).1 * liftR (view x).2 *
        (gridWitness ℓ R a₀ (fun y => P₀ (view y).1 (view y).2)
          (fun k y => E k (view y).1 (view y).2 * A k y) x).re - M (view x).1 (view x).2) ≤
        2 * (((ℓ : ℝ) + 1) ^ 2 * R ^ ℓ) * complexL4Norm (fun y => P₀ (view y).1 (view y).2) * Be * Btail := by
  let D (k : RootGridIndex s) : Matrix X Y ℂ := fun a b => E k a b * C k a b
  let G (k : RootGridIndex s) (x : Ω) := E k (view x).1 (view x).2 * A k x
  have hD (k : RootGridIndex s) : (D k).rank ≤ e * q :=
    (rank_pointwise_mul_le (E k) (C k)).trans (Nat.mul_le_mul (hE k) (hC k))
  have herr (k : RootGridIndex s) : complexL4Norm (fun x => G k x - D k (view x).1 (view x).2) ≤ Be * Btail := by
    simp only [G, D, ← mul_sub]
    apply (complexL4Norm_mul_le_of_norm_le (fun x => E k (view x).1 (view x).2)
      (fun x => A k x - C k (view x).1 (view x).2) he₀ (hEnorm k)).trans
    exact mul_le_mul_of_nonneg_left (complexL4Norm_le_of_fourthMoment _ ht₀ (hTail k)) he₀
  let N := (gridWitnessMatrix ℓ R a₀ P₀ D).map Complex.re
  have hb := gridWitness_real_cut_certificate ℓ R hR view a₀ ha₀ P₀ G D hP hD (Be * Btail) (mul_nonneg he₀ ht₀) herr
  refine ⟨(fun x y => liftL x * liftR y * N x y), ?_, ?_⟩
  · exact (rank_pointwise_separated_mul_le N liftL liftR).trans (by simpa only [N, Nat.mul_assoc] using hb.1)
  · let F (x : Ω) := (gridWitness ℓ R a₀ (fun y => P₀ (view y).1 (view y).2) G x).re
    let m (x : Ω) := liftL (view x).1 * liftR (view x).2
    have he : (fun x => m x * F x - m x * N (view x).1 (view x).2) =
        (fun x => m x * (F x - N (view x).1 (view x).2)) := by funext x; ring
    change l2Norm (fun x => m x * F x - m x * N (view x).1 (view x).2) ≤ _
    rw [he]
    apply (l2Norm_mask_le m _ hlift).trans
    simpa only [N, F, mul_assoc] using hb.2

end CutRank

end

end LeanPapers.LowRankCuts
