import LeanPapers.LowRankCuts.DNFTruncationParameters

/-! Common explicit fourth-moment budgets for all sparse fibers. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

def dnfUnionGain (r : ℕ) : ℝ := 1+dnfCloseThreshold r/2

def dnfMomentP (r : ℕ) : ℝ := 1+dnfCloseThreshold r/4

def dnfMomentQ (r : ℕ) : ℝ := dnfMomentP r/(dnfMomentP r-1)

def dnfMaskDecay (r : ℕ) : ℝ := Real.log 2 * (dnfUnionGain r/dnfMomentP r-1)

def dnfEnvelopeNorm (r : ℕ) : ℝ := 2*(2:ℝ)^r

def dnfEnvelopeMass (r : ℕ) (γ : ℝ) : ℝ := (2:ℝ)^r*dnfDenseMass r γ

def dnfClusterWidthFactor (r : ℕ) : ℕ := r*2^r

def dnfDependencyDegreeFactor (r : ℕ) : ℕ := r*dnfClusterWidthFactor r

def dnfIndependentL4 (r : ℕ) (γ : ℝ) : ℝ :=
  Real.exp (dnfEnvelopeMass r γ * (Real.exp ((r:ℝ)*(4*dnfEnvelopeNorm r))-1)/(4*(r:ℝ)))

def dnfDependentPrefactor (r : ℕ) (γ : ℝ) : ℝ :=
  (Real.exp (dnfEnvelopeMass r γ * (Real.exp ((r:ℝ)*(4*dnfMomentQ r*dnfEnvelopeNorm r))-1)/(r:ℝ)))^(1/dnfMomentQ r) *
    (dnfEnvelopeNorm r ^ 2 * (dnfDependencyDegreeFactor r:ℝ) * (2/dnfMaskDecay r)) * dnfDenseMass r γ

def dnfShortWidth (r : ℕ) (γ : ℝ) : ℕ :=
  r+1+⌈(2/dnfMaskDecay r)*Real.log ((1+dnfDependentPrefactor r γ)/γ^20)⌉₊

theorem dnfMoment_exponents (r : ℕ) :
    (dnfMomentP r).HolderConjugate (dnfMomentQ r) ∧ dnfMomentP r < dnfUnionGain r ∧ 0 < dnfMaskDecay r := by
  have h := (dnfCloseThreshold_budget r).1
  have hp : 1 < dnfMomentP r := by unfold dnfMomentP; linarith
  have hlt : dnfMomentP r < dnfUnionGain r := by unfold dnfMomentP dnfUnionGain; linarith
  refine ⟨(Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl, hlt, ?_⟩
  unfold dnfMaskDecay
  exact mul_pos (Real.log_pos (by norm_num)) (sub_pos.mpr ((one_lt_div (by linarith)).mpr hlt))

theorem dnfDenseMass_nonneg (r : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    0 ≤ dnfDenseMass r γ := by
  unfold dnfDenseMass
  have hp : γ^5 ≤ 1 := by simpa using pow_le_pow_left₀ hγ.le hγ₁ 5
  have hl : 1 ≤ 2 / γ^5 := (le_div_iff₀ (pow_pos hγ 5)).mpr (by linarith)
  exact mul_nonneg (by positivity) (Real.log_nonneg hl)

theorem dnfShortWidth_ge (r : ℕ) (γ : ℝ) : r+1 ≤ dnfShortWidth r γ := by
  unfold dnfShortWidth
  omega

theorem dnfIndependentL4_exact (r : ℕ) (γ : ℝ) :
    Real.exp (dnfEnvelopeMass r γ * (Real.exp ((r:ℝ)*(4*dnfEnvelopeNorm r))-1)/(r:ℝ)) =
      dnfIndependentL4 r γ ^ 4 := by
  by_cases hr : r=0
  · subst r
    simp [dnfIndependentL4]
  unfold dnfIndependentL4
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  field_simp

theorem dnfDependent_budget (r : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    dnfDependentPrefactor r γ * Real.exp (-(dnfMaskDecay r/2)*(dnfShortWidth r γ:ℝ)) ≤ γ^20 := by
  let c := dnfDependentPrefactor r γ
  let t := dnfMaskDecay r/2
  let W := dnfShortWidth r γ
  have ht : 0 < t := half_pos (dnfMoment_exponents r).2.2
  have hc : 0 ≤ c := by
    unfold c dnfDependentPrefactor
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg zero_le_two (dnfMoment_exponents r).2.2.le))) (dnfDenseMass_nonneg r hγ hγ₁)
  have hx : 0 < (1+c)/γ^20 := by positivity
  let x := (1+c)/γ^20
  have hceil : (1/t)*Real.log x ≤ (W:ℝ) := by
    have hh := Nat.le_ceil ((2/dnfMaskDecay r)*Real.log x)
    have hle : (⌈(2/dnfMaskDecay r)*Real.log x⌉₊:ℝ) ≤ (W:ℝ) := by
      exact_mod_cast (Nat.le_add_left _ _ : ⌈(2/dnfMaskDecay r)*Real.log x⌉₊ ≤ W)
    have he : 1/t = 2/dnfMaskDecay r := by unfold t; ring
    rw [he]
    exact hh.trans hle
  have hlog : Real.log x ≤ t*(W:ℝ) := by
    rw [one_div, ← div_eq_inv_mul] at hceil
    exact (div_le_iff₀ ht).mp hceil |>.trans_eq (mul_comm _ _)
  have hb : Real.exp (-t*(W:ℝ)) ≤ Real.exp (-Real.log x) := by
    apply Real.exp_le_exp.mpr
    linarith
  change c * Real.exp (-t*(W:ℝ)) ≤ γ^20
  calc
    _ ≤ (1+c)*Real.exp (-t*(W:ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ (1+c)*Real.exp (-Real.log x) := mul_le_mul_of_nonneg_left hb (by linarith)
    _ = _ := by
      rw [Real.exp_neg, Real.exp_log hx]
      field_simp

end
end LeanPapers.LowRankCuts
