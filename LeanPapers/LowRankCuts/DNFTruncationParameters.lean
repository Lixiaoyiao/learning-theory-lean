import LeanPapers.LowRankCuts.ActiveClusterBudgets
import LeanPapers.LowRankCuts.NativeUnmaskedApproximation

/-! Explicit shared trimming and truncation parameters for the fiber approximation. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

def dnfWidthCutoff (s : ℕ) (γ : ℝ) : ℕ :=
  ⌈Real.log (((s:ℝ)+1)/γ^12) / Real.log 2⌉₊

theorem dnfWidthCutoff_budget (s : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (s:ℝ) * dyadicMass (dnfWidthCutoff s γ) ≤ γ^12 := by
  let x := ((s:ℝ)+1)/γ^12
  let w := dnfWidthCutoff s γ
  have hx : 0 < x := by unfold x; positivity
  have hl : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hceil : Real.log x ≤ (w:ℝ) * Real.log 2 :=
    (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hpow : x ≤ (2:ℝ)^w := by
    have h := Real.exp_le_exp.mpr hceil
    rw [Real.exp_log hx, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
    exact h
  have hs := (div_le_iff₀ (pow_pos hγ 12)).mp hpow
  unfold dyadicMass
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

def dnfDenseMass (r : ℕ) (γ : ℝ) : ℝ :=
  2*(r:ℝ)*Real.log (2/γ^5)

theorem dnfDenseMass_distance (r : ℕ) (hr : 0 < r) {γ mass : ℝ}
    (hγ : 0 < γ) (hmassLong : dnfDenseMass r γ ≤ mass) :
    2 * Real.exp (-mass / (2*(r:ℝ))) ≤ γ^5 := by
  have hpos : 0 < 2*(r:ℝ) := by positivity
  have hn : -mass / (2*(r:ℝ)) ≤ -Real.log (2/γ^5) := by
    apply (div_le_iff₀ hpos).mpr
    unfold dnfDenseMass at hmassLong
    linarith
  calc
    _ ≤ 2 * Real.exp (-Real.log (2/γ^5)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hn) zero_le_two
    _ = _ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp

def dnfMomentSlope (r : ℕ) : ℝ :=
  (Real.exp ((r:ℝ)*(4*Real.exp 1))-1)/(r:ℝ)

theorem dnfMomentSlope_nonneg (r : ℕ) : 0 ≤ dnfMomentSlope r := by
  unfold dnfMomentSlope
  exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))) (Nat.cast_nonneg _)

def dnfShortDegree (r : ℕ) (γ : ℝ) : ℕ :=
  ⌈(dnfDenseMass r γ * dnfMomentSlope r - 20*Real.log γ)/4⌉₊

def dnfLongDegree (r : ℕ) (γ : ℝ) : ℕ :=
  ⌈(dnfDenseMass r γ * (8*Real.exp 1 + dnfMomentSlope r) - 20*Real.log γ)/4⌉₊

theorem dnfShortDegree_fourth {n r : ℕ} (hr : 0 < r) {A : Type*} [Fintype A]
    (C : A → Conjunction (Fin n))
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    {γ : ℝ} (hγ : 0 < γ) (hmass : (∑ i, dyadicMass (C i).support.card) ≤ dnfDenseMass r γ) :
    average (fun x => ((∏ i, (1-indicator (C i).holds x)) -
      shortConjunctionPolynomial C (dnfShortDegree r γ) x)^4) ≤ γ^20 := by
  refine (shortConjunctionPolynomial_fourthMoment hr C hread _).trans ?_
  rw [show γ^20 = Real.exp ((20:ℕ)*Real.log γ) by rw [Real.exp_nat_mul, Real.exp_log hγ]]
  apply Real.exp_le_exp.mpr
  have ht := mul_le_mul_of_nonneg_right hmass (dnfMomentSlope_nonneg r)
  have hceil := Nat.le_ceil ((dnfDenseMass r γ * dnfMomentSlope r - 20*Real.log γ)/4)
  have he : (∑ i, dyadicMass (C i).support.card) *
      (Real.exp ((r:ℝ)*(4*Real.exp 1))-1)/(r:ℝ) =
      (∑ i, dyadicMass (C i).support.card) * dnfMomentSlope r := by
    rw [dnfMomentSlope,mul_div_assoc]
  rw [he]
  unfold dnfShortDegree
  change -4 * (↑⌈(dnfDenseMass r γ * dnfMomentSlope r - 20*Real.log γ)/4⌉₊:ℝ) +
    (∑ i, dyadicMass (C i).support.card) * dnfMomentSlope r ≤ _
  push_cast
  linarith

theorem dnfLongDegree_fourth {n r : ℕ} (hr : 0 < r) {A N : Type*}
    [Fintype A] [DecidableEq N] (C : N → Conjunction (Fin n)) (terms : A → Finset N)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ clusterUnion C (terms i))).card ≤ r)
    (hp : ∀ i, average (clusterOr C (terms i)) ≤ 1/2)
    {γ : ℝ} (hγ : 0 < γ) (hmass : (∑ i, average (clusterOr C (terms i))) ≤ dnfDenseMass r γ) :
    average (fun x => ((∏ i, (1-centeredCluster C (terms i) x)) -
      clusterTruncation (fun i => centeredCluster C (terms i) x) (dnfLongDegree r γ))^4) ≤ γ^20 := by
  apply clusterTruncation_fourthMoment_le hr (fun i => clusterUnion C (terms i)) (fun i => clusterOr C (terms i))
    (fun i => clusterOr_is_bit C (terms i)) (fun i => clusterOr_dependsOn C (terms i)) hread hp _ hγ
  dsimp only
  have hceil := Nat.le_ceil ((dnfDenseMass r γ * (8*Real.exp 1+dnfMomentSlope r) - 20*Real.log γ)/4)
  have h := mul_le_mul_of_nonneg_right hmass
    (show 0 ≤ 8*Real.exp 1+dnfMomentSlope r from add_nonneg (by positivity) (dnfMomentSlope_nonneg r))
  let μ := ∑ i, average (clusterOr C (terms i))
  have he : 2*(4*Real.exp 1)*μ + μ*(Real.exp ((r:ℝ)*(4*Real.exp 1))-1)/(r:ℝ) =
      μ*(8*Real.exp 1+dnfMomentSlope r) := by unfold dnfMomentSlope; ring
  change 2*(4*Real.exp 1)*μ + μ*(Real.exp ((r:ℝ)*(4*Real.exp 1))-1)/(r:ℝ) -
    20*Real.log γ ≤ 4*(dnfLongDegree r γ:ℝ)
  rw [he]
  unfold dnfLongDegree μ
  linarith

end
end LeanPapers.LowRankCuts
