import A4CHRiskCutOrder
import A4CHCutApproximation
import A4BooleanLearningAssembly
import A4CHRationalFiniteGame

/-! The quantitative direct-sum contradiction using the same named
Bayes values in the single-task and product proofs. -/

open A4SectionRisk A4BooleanReal A4LearningCuts Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

private theorem rational_unit_power_bound (r : ℕ) {a : ℚ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    (1/2:ℚ)*min 1 ((r:ℚ)*a) ≤ 1-(1-a)^r := by
  have hNon : 0 ≤ (1-a)^r := pow_nonneg (sub_nonneg.mpr ha₁) _
  have hBa : 1+(r:ℚ)*a ≤ (1+a)^r := one_add_mul_le_pow (show (-2:ℚ) ≤ a by linarith) r
  have hprod : (1-a)^r*(1+(r:ℚ)*a) ≤ 1 := by
    calc
      _ ≤ (1-a)^r*(1+a)^r := mul_le_mul_of_nonneg_left hBa hNon
      _ ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr ha₁) (by linarith)) (by nlinarith [sq_nonneg a])
  have hPos : 0 < 1+(r:ℚ)*a := by positivity
  have hRat : (1-a)^r ≤ 1/(1+(r:ℚ)*a) := (le_div_iff₀ hPos).mpr hprod
  have hLower : (1/2:ℚ)*min 1 ((r:ℚ)*a) ≤ 1-1/(1+(r:ℚ)*a) := by
    have hEq : 1-1/(1+(r:ℚ)*a) = ((r:ℚ)*a)/(1+(r:ℚ)*a) := by field_simp; ring
    rw [hEq,le_div_iff₀ hPos]
    by_cases h : (r:ℚ)*a ≤ 1
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg r) ha) (sub_nonneg.mpr h)]
    · rw [min_eq_left (le_of_not_ge h)]
      linarith
  linarith

theorem exists_checked_directSum_cut_parameters (r : ℕ) (hr : 0 < r) {u l : ℚ} (hl : 0 < l)
    (h : u < (1/8:ℚ) * min 1 ((r:ℚ)*l)) :
    ∃ a c : ℚ, 0 ≤ a ∧ a < c ∧ c ≤ 1 ∧ 2*(1-a) < l ∧ u < 1-c^r := by
  let e : ℚ := min 1 l
  have he : 0 < e := lt_min zero_lt_one hl
  have he₁ : e ≤ 1 := min_le_left _ _
  have hel : e ≤ l := min_le_right _ _
  have hr' : (1:ℚ) ≤ r := by exact_mod_cast hr
  have hMin : min 1 ((r:ℚ)*l) = min 1 (r*e) := by
    by_cases hl₁ : l ≤ 1
    · rw [show e = l from min_eq_right hl₁]
    · have hl₁' : 1 ≤ l := (lt_of_not_ge hl₁).le
      rw [show e = 1 from min_eq_left hl₁',mul_one,min_eq_left hr']
      exact min_eq_left ((le_mul_of_one_le_right zero_le_one hl₁').trans
        (mul_le_mul_of_nonneg_right hr' (le_trans zero_le_one hl₁')))
  have hScale : (1/4:ℚ)*min 1 ((r:ℚ)*e) ≤ min 1 (r*(e/4)) := by
    apply le_min
    · have hh := mul_le_mul_of_nonneg_left (min_le_left (1:ℚ) ((r:ℚ)*e)) (by norm_num : (0:ℚ) ≤ 1/4)
      linarith
    · have hh := mul_le_mul_of_nonneg_left (min_le_right (1:ℚ) ((r:ℚ)*e)) (by norm_num : (0:ℚ) ≤ 1/4)
      nlinarith
  have hPow := rational_unit_power_bound r (show 0 ≤ e/4 by positivity) (show e/4 ≤ 1 by linarith)
  refine ⟨1-3*e/8,1-e/4,by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [hMin] at h
  linarith

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {T : Type} [Nonempty T]

/-- The two risk proofs use the identical single-task finite-prior
Bayes cuts. Their interaction forces a uniform clipped direct-sum
comparison on the original first-order risk predicates. -/
theorem modelRiskCuts_no_gap_from_Bayes {Γ : B} (d dr : ModelRiskCutNames B) (r : ℕ) (hr : 0 < r)
    (bayes : ∀ n : ℕ, (Fin (n+1) → T) → RationalPrior (Fin (n+1)) → bSet B)
    (hUnit : ∀ n f π, Γ ≤ bayes n f π ∈ᴮ roundedCutCarrier B ∧
      Γ ≤ bayes n f π ⊆ᴮ checkedCut 1)
    (hRat : d.rationals = modelRationalNameCarrier B) (hRatR : dr.rationals = modelRationalNameCarrier B)
    (hOrder : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ d.ratLess) = if a < b then ⊤ else ⊥)
    (hOrderR : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ dr.ratLess) = if a < b then ⊤ else ⊥)
    (hGrid : d.gridLess = modelGridLessGraph B) (hGridR : dr.gridLess = modelGridLessGraph B)
    (hSingle : ∀ Δ : B, Δ ≤ Γ → ∀ a c l : ℚ, 0 ≤ a → a < c → c ≤ 1 → 2*(1-a) < l →
      (∀ n f π, Δ ≤ checkedCut c ⊆ᴮ bayes n f π) → Δ ≤ riskUpperValue d (rationalTag l))
    (hProduct : ∀ Δ : B, Δ ≤ Γ → ∀ n f π, ∀ c u : ℚ, 0 ≤ c → c ≤ 1 →
      u < 1-c^r → Δ ≤ bayes n f π ⊆ᴮ checkedCut c → Δ ≤ riskLowerValue dr (rationalTag u))
    {u l : ℚ} (hu : u < (1/8:ℚ)*min 1 ((r:ℚ)*l)) :
    Γ ⊓ riskUpperValue dr (rationalTag u) ⊓ riskLowerValue d (rationalTag l) ≤ ⊥ := by
  let G := Γ ⊓ riskUpperValue dr (rationalTag u) ⊓ riskLowerValue d (rationalTag l)
  have hΓ : G ≤ Γ := inf_le_left.trans inf_le_left
  have hU : G ≤ riskUpperValue dr (rationalTag u) := inf_le_left.trans inf_le_right
  have hL : G ≤ riskLowerValue d (rationalTag l) := inf_le_right
  by_cases hl : 0 < l
  · obtain ⟨a,c,ha,hac,hc,hLlt,hUlt⟩ := exists_checked_directSum_cut_parameters r hr hl hu
    have hBayes (n : ℕ) (f : Fin (n+1) → T) (π : RationalPrior (Fin (n+1))) :
        G ≤ checkedCut c ⊆ᴮ bayes n f π := by
      rw [← compl_compl (checkedCut c ⊆ᴮ bayes n f π)]
      apply le_compl_iff_disjoint_right.mpr
      apply disjoint_iff_inf_le.mpr
      let D := G ⊓ (checkedCut c ⊆ᴮ bayes n f π)ᶜ
      have hD : D ≤ Γ := inf_le_left.trans hΓ
      have hCap : D ≤ bayes n f π ⊆ᴮ checkedCut c :=
        (le_inf hD inf_le_right).trans (cut_upper_on_not_lower (Γ := Γ) (hUnit n f π).1 c)
      have hBelow := hProduct D hD n f π c u (ha.trans hac.le) hc hUlt hCap
      exact (le_inf (inf_le_left.trans hU) hBelow).trans (riskUpper_lower_disjoint dr le_rfl hRatR hOrderR hGridR)
    exact (le_inf (hSingle G hΓ a c l ha hac hc hLlt hBayes) hL).trans
      (riskUpper_lower_disjoint d le_rfl hRat hOrder hGrid)
  · let f : Fin (0+1) → T := fun _ => Classical.choice ‹Nonempty T›
    let p : RationalPrior (Fin (0+1)) := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
    have hRu : ((r:ℚ)*l) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hl)
    have hNeg : u < 1-(1:ℚ)^r := by
      rw [min_eq_right (hRu.trans zero_le_one)] at hu
      simpa only [one_pow,sub_self] using hu.trans_le
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℚ) ≤ 1/8) hRu)
    have hcap := hΓ.trans (hUnit 0 f p).2
    have hBelow := hProduct G hΓ 0 f p 1 u zero_le_one le_rfl hNeg hcap
    exact (le_inf hU hBelow).trans (riskUpper_lower_disjoint dr le_rfl hRatR hOrderR hGridR)

structure NamedBayesRiskBridge (d dr : ModelRiskCutNames B) (r : ℕ) (Γ : B)
    (bayes : ∀ n : ℕ, (Fin (n+1) → T) → RationalPrior (Fin (n+1)) → bSet B) : Prop where
  unit : ∀ n f π, Γ ≤ bayes n f π ∈ᴮ roundedCutCarrier B ∧ Γ ≤ bayes n f π ⊆ᴮ checkedCut 1
  single : ∀ Δ : B, Δ ≤ Γ → ∀ a c l : ℚ, 0 ≤ a → a < c → c ≤ 1 → 2*(1-a) < l →
    (∀ n f π, Δ ≤ checkedCut c ⊆ᴮ bayes n f π) → Δ ≤ riskUpperValue d (rationalTag l)
  product : ∀ Δ : B, Δ ≤ Γ → ∀ n f π, ∀ c u : ℚ, 0 ≤ c → c ≤ 1 →
    u < 1-c^r → Δ ≤ bayes n f π ⊆ᴮ checkedCut c → Δ ≤ riskLowerValue dr (rationalTag u)

/-- The assembled Bayes bounds refute the actual first-order asymptotic
comparison. Only the checked arithmetic fields of the risk data are
installed here; its observations, labels and laws remain the given ones. -/
theorem modelLearningFormula_false_of_namedBayesBridges {Γ : B}
    (marginal product : ℕ → ModelRiskCutNames B) (r : ℕ → ℕ) (hr : ∀ n, 0 < r n)
    (bayes : ℕ → ∀ n : ℕ, (Fin (n+1) → T) → RationalPrior (Fin (n+1)) → bSet B)
    (hBridge : ∀ n, NamedBayesRiskBridge (atomicGridNames (marginal n)) (atomicGridNames (product n)) (r n) Γ (bayes n)) :
    let d := booleanSectionLearningRelations (atomicGridNames ∘ product) (atomicGridNames ∘ marginal) r
    Γ ≤ (boolean_realize_bounded_formula (S := V B)
      (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
        (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil)ᶜ := by
  apply booleanSectionLearningFormula_false_of_cutGap _ _ _ (1/8) (by norm_num)
  intro n u l hu
  exact modelRiskCuts_no_gap_from_Bayes (atomicGridNames (marginal n)) (atomicGridNames (product n)) (r n) (hr n)
    (bayes n) (hBridge n).unit rfl rfl (atomicGridNames_rat_lt _) (atomicGridNames_rat_lt _) rfl rfl
    (hBridge n).single (hBridge n).product hu

#print axioms exists_checked_directSum_cut_parameters
#print axioms modelRiskCuts_no_gap_from_Bayes
#print axioms modelLearningFormula_false_of_namedBayesBridges

end A4CH
