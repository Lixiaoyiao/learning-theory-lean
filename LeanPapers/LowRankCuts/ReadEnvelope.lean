import LeanPapers.LowRankCuts.MaskingEnergy
import LeanPapers.LowRankCuts.ReadDNF
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Complex.Basic

/-!
# Absolute Walsh envelope bound

For each factor, replace its coefficients by those of the all-positive
conjunction on the declared envelope support. Every product of characters
has a nonnegative mean, so this replacement majorizes the absolute mean.
The majorant product is the conjunction on the union of the supports.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def complexAverage {Ω : Type*} [Fintype Ω] (g : Ω → ℂ) : ℂ :=
  (Fintype.card Ω : ℂ)⁻¹ * ∑ x, g x

private theorem complexAverage_const_mul_ofReal {Ω : Type*} [Fintype Ω]
    (c : ℂ) (g : Ω → ℝ) :
    complexAverage (fun x => c * (g x : ℂ)) = c * (average g : ℂ) := by
  simp only [complexAverage, average, ← Finset.mul_sum, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  ring

def complexWalshExpansion (a : Cube I → ℂ) (x : Cube I) : ℂ :=
  ∑ s, a s * (walsh s x : ℂ)

omit [Fintype J] in
private theorem product_walsh_is_walsh (S : Finset J) (m : J → Cube I) :
    ∃ s : Cube I, ∀ x, (∏ j ∈ S, walsh (m j) x) = walsh s x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp [walsh, walshBit]⟩
  | insert j S hj ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨modeXor (m j) s, fun x => by rw [Finset.prod_insert hj, hs, walsh_mul_eq_xor]⟩

private theorem average_product_walsh_nonneg (m : J → Cube I) :
    0 ≤ average (fun x => ∏ j, walsh (m j) x) := by
  obtain ⟨s, hs⟩ := product_walsh_is_walsh Finset.univ m
  simp only [hs]
  have h : walsh (fun _ : I => false) = fun _ => (1 : ℝ) := by
    funext x
    simp [walsh, walshBit]
  have ho := walsh_orthonormal s (fun _ => false)
  simp only [h, correlation, mul_one] at ho
  rw [ho]
  split <;> norm_num

private theorem complexAverage_product_expansions (a : J → Cube I → ℂ) :
    complexAverage (fun x => ∏ j, complexWalshExpansion (a j) x) =
      ∑ m : J → Cube I, (∏ j, a j (m j)) *
        (average (fun x => ∏ j, walsh (m j) x) : ℂ) := by
  classical
  have h (x : Cube I) :
      (∏ j, complexWalshExpansion (a j) x) =
        ∑ m : J → Cube I, (∏ j, a j (m j)) * ((∏ j, walsh (m j) x : ℝ) : ℂ) := by
    unfold complexWalshExpansion
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp_rw [h]
  calc
    _ = ∑ m : J → Cube I,
        complexAverage (fun x => (∏ j, a j (m j)) * ((∏ j, walsh (m j) x : ℝ) : ℂ)) := by
      simp only [complexAverage, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      rw [complexAverage_const_mul_ofReal]

def modeWithin (S : Finset I) (s : Cube I) : Prop :=
  ∀ i, s i = true → i ∈ S

def envelopeCoeff (S : Finset I) (s : Cube I) : ℝ :=
  if modeWithin S s then ((2 : ℝ)^S.card)⁻¹ else 0

private theorem sum_modeWithin_walsh (S : Finset I) (x : Cube I) :
    (∑ s : Cube I, if modeWithin S s then walsh s x else 0) =
      ∏ i ∈ S, (1 + bitValue (x i)) := by
  classical
  let v (i : I) (b : Bool) : ℝ := if b = true ∧ i ∉ S then 0 else walshBit b (x i)
  have h (s : Cube I) : (if modeWithin S s then walsh s x else 0) = ∏ i, v i (s i) := by
    by_cases hs : modeWithin S s
    · rw [if_pos hs]
      unfold walsh
      apply Finset.prod_congr rfl
      intro i _
      have hn : ¬ (s i = true ∧ i ∉ S) := fun h => h.2 (hs i h.1)
      simp [v, hn]
    · rw [if_neg hs]
      unfold modeWithin at hs
      push Not at hs
      obtain ⟨i, hi, hS⟩ := hs
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [v, hi, hS])).symm
  simp_rw [h]
  rw [← Fintype.prod_sum]
  have hs (i : I) : (∑ b : Bool, v i b) = if i ∈ S then 1 + bitValue (x i) else 1 := by
    by_cases hi : i ∈ S <;> simp [v, walshBit, hi, add_comm]
  simp_rw [hs]
  rw [← Finset.prod_filter]
  simp

theorem envelope_expansion_eq_conjunction (S : Finset I) (x : Cube I) :
    (∑ s : Cube I, envelopeCoeff S s * walsh s x) =
      indicator (fun y : Cube I => ∀ i ∈ S, y i = true) x := by
  classical
  have he (s : Cube I) : envelopeCoeff S s * walsh s x =
      ((2 : ℝ)^S.card)⁻¹ * (if modeWithin S s then walsh s x else 0) := by
    by_cases hs : modeWithin S s <;> simp [envelopeCoeff, hs]
  simp_rw [he]
  rw [← Finset.mul_sum, sum_modeWithin_walsh]
  by_cases h : ∀ i ∈ S, x i = true
  · have hprod : (∏ i ∈ S, (1 + bitValue (x i))) = (2 : ℝ)^S.card := by
      calc
        _ = ∏ _ ∈ S, (2 : ℝ) := Finset.prod_congr rfl (fun i hi => by norm_num [h i hi, bitValue])
        _ = _ := by simp
    rw [hprod, inv_mul_cancel₀ (by positivity : ((2 : ℝ)^S.card) ≠ 0)]
    rw [indicator, if_pos h]
  · push Not at h
    obtain ⟨i, hi, hx⟩ := h
    have hx0 : x i = false := Bool.eq_false_of_not_eq_true hx
    have hp : (∏ i ∈ S, (1 + bitValue (x i))) = 0 :=
      Finset.prod_eq_zero hi (by norm_num [hx0, bitValue])
    rw [hp, mul_zero]
    have hnot : ¬∀ j ∈ S, x j = true := fun H => hx (H i hi)
    simp [indicator, hnot]

omit [DecidableEq J] in
private theorem average_envelope_product (support : J → Finset I) :
    average (fun x => ∏ j, ∑ s : Cube I, envelopeCoeff (support j) s * walsh s x) =
        ((2 : ℝ) ^ ((Finset.univ.biUnion support).card))⁻¹ := by
  classical
  let U := Finset.univ.biUnion support
  let c : Conjunction I := ⟨U, fun _ => true⟩
  have hp (x : Cube I) :
      (∏ j, ∑ s : Cube I, envelopeCoeff (support j) s * walsh s x) = indicator c.holds x := by
    simp_rw [envelope_expansion_eq_conjunction]
    by_cases h : c.holds x
    · have he (j : J) : ∀ i ∈ support j, x i = true :=
        fun i hi => h i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩)
      rw [indicator, if_pos h]
      apply Finset.prod_eq_one
      intro j _
      rw [indicator, if_pos (he j)]
    · have hu : ¬∀ i ∈ U, x i = true := h
      push Not at hu
      obtain ⟨i, hi, hx⟩ := hu
      obtain ⟨j, hj, hi'⟩ := Finset.mem_biUnion.mp hi
      have hnot : ¬∀ y ∈ support j, x y = true := fun hy => hx (hy i hi')
      have hzero : indicator (fun y : Cube I => ∀ i ∈ support j, y i = true) x = 0 := by
        simp [indicator, hnot]
      rw [Finset.prod_eq_zero hj hzero]
      simp [indicator, h]
  simp_rw [hp]
  exact conjunction_mass c

/-- Pointwise nonnegative coefficient majorants also majorize the absolute
mean of a product, since products of Walsh characters have nonnegative mean. -/
theorem walsh_product_majorant (a : J → Cube I → ℂ) (c : J → Cube I → ℝ)
    (ha : ∀ j s, ‖a j s‖ ≤ c j s) :
    ‖complexAverage (fun x => ∏ j, complexWalshExpansion (a j) x)‖ ≤
      average (fun x => ∏ j, ∑ s : Cube I, c j s * walsh s x) := by
  classical
  have hf : (∑ m : J → Cube I, (∏ j, c j (m j)) * average (fun x => ∏ j, walsh (m j) x)) =
      average (fun x => ∏ j, ∑ s : Cube I, c j s * walsh s x) := by
    have he := complexAverage_product_expansions (fun j s => (c j s : ℂ))
    have hl : (fun x => ∏ j, complexWalshExpansion (fun s => (c j s : ℂ)) x) =
        fun x => (↑(∏ j, ∑ s : Cube I, c j s * walsh s x) : ℂ) := by
      funext x
      simp only [complexWalshExpansion, Complex.ofReal_prod, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hl] at he
    have hv := complexAverage_const_mul_ofReal 1 (fun x => ∏ j, ∑ s : Cube I, c j s * walsh s x)
    simp only [one_mul] at hv
    rw [hv] at he
    exact_mod_cast he.symm
  rw [complexAverage_product_expansions]
  calc
    _ ≤ ∑ m : J → Cube I,
        ‖(∏ j, a j (m j)) * (average (fun x => ∏ j, walsh (m j) x) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m : J → Cube I, (∏ j, c j (m j)) * average (fun x => ∏ j, walsh (m j) x) := by
      apply Finset.sum_le_sum
      intro m _
      rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (average_product_walsh_nonneg m)]
      exact mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => ha j (m j)))
        (average_product_walsh_nonneg m)
    _ = _ := hf


/-- For one envelope per factor, the coefficient bound in B.7(1). -/
theorem walsh_product_single_envelope_bound (support : J → Finset I)
    (a : J → Cube I → ℂ)
    (ha : ∀ j s, ‖a j s‖ ≤
      if modeWithin (support j) s then ((2 : ℝ)^(support j).card)⁻¹ else 0) :
    ‖complexAverage (fun x => ∏ j, complexWalshExpansion (a j) x)‖ ≤
      ((2 : ℝ) ^ (Finset.univ.biUnion support).card)⁻¹ :=
  (walsh_product_majorant a (fun j => envelopeCoeff (support j)) ha).trans_eq
    (average_envelope_product support)

/-- The Walsh majorant for a sum of envelopes in each factor. The bound
sums over one envelope choice per factor, and keeps its actual union size. -/
theorem walsh_product_envelopes_bound {K : J → Type*} [∀ j, Fintype (K j)]
    (support : ∀ j, K j → Finset I) (w : ∀ j, K j → ℝ)
    (a : J → Cube I → ℂ)
    (ha : ∀ j s, ‖a j s‖ ≤ ∑ k, w j k *
      envelopeCoeff (support j k) s) :
    ‖complexAverage (fun x => ∏ j, complexWalshExpansion (a j) x)‖ ≤
      ∑ k : ∀ j, K j, (∏ j, w j (k j)) *
        ((2 : ℝ) ^ (Finset.univ.biUnion (fun j => support j (k j))).card)⁻¹ := by
  classical
  refine (walsh_product_majorant a _ ha).trans_eq ?_
  have he (x : Cube I) (j : J) :
      (∑ s : Cube I, (∑ k, w j k * envelopeCoeff (support j k) s) * walsh s x) =
        ∑ k, w j k * ∑ s, envelopeCoeff (support j k) s * walsh s x := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  simp_rw [he, Fintype.prod_sum, Finset.prod_mul_distrib]
  calc
    _ = ∑ k : ∀ j, K j, average (fun x : Cube I =>
          (∏ j, w j (k j)) * ∏ j, ∑ s : Cube I, envelopeCoeff (support j (k j)) s * walsh s x) := by
        simp only [average, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [average_const_mul, average_envelope_product]

/-- A uniform lower bound on union widths can replace all of the choice-specific
widths in the many-envelope bound. -/
theorem walsh_product_envelopes_union_bound {K : J → Type*} [∀ j, Fintype (K j)]
    (support : ∀ j, K j → Finset I) (w : ∀ j, K j → ℝ) (a : J → Cube I → ℂ)
    (hw : ∀ j k, 0 ≤ w j k)
    (ha : ∀ j s, ‖a j s‖ ≤ ∑ k, w j k * envelopeCoeff (support j k) s)
    (u : ℕ) (hu : ∀ k : ∀ j, K j, u ≤ (Finset.univ.biUnion (fun j => support j (k j))).card) :
    ‖complexAverage (fun x => ∏ j, complexWalshExpansion (a j) x)‖ ≤
      (∏ j, ∑ k, w j k) * ((2 : ℝ)^u)⁻¹ := by
  classical
  refine (walsh_product_envelopes_bound support w a ha).trans ?_
  rw [Fintype.prod_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun j _ => hw j (k j)))
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hu k))

end
end LeanPapers.LowRankCuts
