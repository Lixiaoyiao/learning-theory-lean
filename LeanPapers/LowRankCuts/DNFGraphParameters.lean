import LeanPapers.LowRankCuts.DNFMaskParameters

/-! A common noise floor and explicit graph-estimation targets for B.9–B.10. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators
noncomputable section

def dnfGraphNoise (D : ℕ) : ℝ := 1 - 1 / (8*((D:ℝ)+1))

theorem dnfGraphNoise_budget (D : ℕ) :
    0 < dnfGraphNoise D ∧ dnfGraphNoise D < 1 ∧ 1/2 ≤ (dnfGraphNoise D ^ 2)^D := by
  let u := 1 / (8*((D:ℝ)+1))
  let a := dnfGraphNoise D
  have hu : 0 < u := by unfold u; positivity
  have hden : 0 < 8*((D:ℝ)+1) := by positivity
  have hu₈ : u ≤ 1/8 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hA : a = 1-u := rfl
  have ha : 0 < a ∧ a < 1 := ⟨by linarith,by linarith⟩
  refine ⟨ha.1,ha.2,?_⟩
  have he : -2*u ≤ a^2-1 := by rw [hA]; nlinarith [sq_nonneg u]
  have hd : (D:ℝ)*u ≤ 1/8 := by
    unfold u
    rw [mul_one_div]
    exact (div_le_iff₀ hden).mpr (by linarith)
  have hBern := one_add_mul_le_pow (a := a^2-1) (by nlinarith [sq_nonneg a]) D
  rw [add_sub_cancel] at hBern
  refine le_trans ?_ hBern
  have hx := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) D)
  nlinarith

def dnfGraphEnergyTarget (γ B α : ℝ) (D : ℕ) : ℝ :=
  (γ/(64*B))^2 * (α^2)^D

def dnfGraphThreshold (γ B α : ℝ) (D d : ℕ) : ℝ :=
  min 1 (dnfGraphEnergyTarget γ B α D * (1-α)/(4*((d:ℝ)+1)))

def dnfGraphPrecision (γ B α : ℝ) (D n : ℕ) : ℝ :=
  dnfGraphEnergyTarget γ B α D/(8*((n:ℝ)^2+1))

theorem dnfGraph_estimation_budgets (D d n : ℕ) {B γ α : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (hα : 0 < α) (hα₁ : α < 1) :
    0 < dnfGraphThreshold γ B α D d ∧ dnfGraphThreshold γ B α D d ≤ 1 ∧
      0 < dnfGraphPrecision γ B α D n := by
  have ht : 0 < dnfGraphEnergyTarget γ B α D := by unfold dnfGraphEnergyTarget; positivity
  exact ⟨lt_min zero_lt_one (div_pos (mul_pos ht (sub_pos.mpr hα₁)) (by positivity)),
    min_le_left _ _, by unfold dnfGraphPrecision; positivity⟩

theorem dnfGraph_loss_budget (D d n card : ℕ) {γ B α : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (hα : 0 < α) (hα₁ : α < 1) (hc : card ≤ n^2) :
    let τ := dnfGraphThreshold γ B α D d
    let η := dnfGraphPrecision γ B α D n
    8*(B * Real.sqrt ((2*τ*d*(1-α)⁻¹+4*η*card)/(α^2)^D)) ≤ γ/8 := by
  let τ := dnfGraphThreshold γ B α D d
  let η := dnfGraphPrecision γ B α D n
  let T := dnfGraphEnergyTarget γ B α D
  have hT : 0 ≤ T := by unfold T dnfGraphEnergyTarget; positivity
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have ha : 0 < 1-α := sub_pos.mpr hα₁
  have hτ : 2*τ*(d:ℝ)*(1-α)⁻¹ ≤ T/2 := by
    calc
      _ ≤ 2*(T*(1-α)/(4*((d:ℝ)+1)))*(d:ℝ)*(1-α)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) hd) (inv_nonneg.mpr ha.le)
      _ = T/2*((d:ℝ)/((d:ℝ)+1)) := by
        field_simp [ha.ne', show (d:ℝ)+1 ≠ 0 by positivity]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((div_le_one₀ (by positivity)).mpr (by linarith))
  have hη : 4*η*(card:ℝ) ≤ T/2 := by
    have hm : (card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hc
    calc
      _ = T/2*((card:ℝ)/((n:ℝ)^2+1)) := by
        unfold η dnfGraphPrecision T
        field_simp [show (n:ℝ)^2+1 ≠ 0 by positivity]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one₀ (by positivity)).mpr (by linarith))
  have hbound : (2*τ*d*(1-α)⁻¹+4*η*card)/(α^2)^D ≤ (γ/(64*B))^2 := by
    apply (div_le_iff₀ (by positivity : 0 < (α^2)^D)).mpr
    change _ ≤ T
    linarith
  have hs := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_sq (by positivity)] at hs
  dsimp only
  change 8*(B*Real.sqrt ((2*τ*d*(1-α)⁻¹+4*η*card)/(α^2)^D)) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hB.le) (by norm_num)).trans_eq ?_
  field_simp
  norm_num

end
end LeanPapers.LowRankCuts
