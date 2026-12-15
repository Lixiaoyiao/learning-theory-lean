import Juntas.PairMoment
import Juntas.Statistics
import Juntas.Binary
import Mathlib.Algebra.Order.Ring.Pow

/-! Noise semigroup, stationarity and a uniform finite mixing bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X : Type} [Fintype X]

def walk (K : X → Law X) : ℕ → X → Law X
  | 0, x => Law.point x
  | j+1, x => (walk K j x).bind K

theorem Close.of_dominates {μ ν : Law X} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, (1-ε)*ν.w x ≤ μ.w x) : Close ε μ ν := by
  have hl (g : X → ℝ) (hg : Test g) : ν.mean g - μ.mean g ≤ ε := by
    have hh : (1-ε)*ν.mean g ≤ μ.mean g := by
      rw [Law.mean,Law.mean,mul_sum]
      apply sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h i) (hg i).1
    nlinarith [(ν.test_mean hg).2]
  intro g hg
  have he := hl (fun x => 1 - g x)
    (fun x => ⟨sub_nonneg.mpr (hg x).2, sub_le_self _ (hg x).1⟩)
  rw [Law.mean_sub,Law.mean_sub,Law.mean_const,Law.mean_const] at he
  rw [abs_le]
  constructor <;> linarith [hl g hg]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)

theorem Law.ext_chi (μ ν : Law (Cube ι)) (h : ∀ s, μ.mean (chi s) = ν.mean (chi s)) :
    μ = ν := by
  apply Law.ext_mean
  intro f
  have hu (κ : Law (Cube ι)) : κ.mean f = ∑ s, hat f s * κ.mean (chi s) := by
    simp_rw [← Law.mean_smul]
    rw [← Law.mean_sum κ univ (fun x s => hat f s * chi s x)]
    simp_rw [inversion]
  rw [hu,hu ν]
  simp_rw [h]

def noiseStep (x : Cube ι) : Law (Cube ι) :=
  (noiseLaw ρ h₀ h₁ ι).map (shift x)

theorem step_coeff (x s : Cube ι) :
    (noiseStep h₀ h₁ x).mean (chi s) = chi s x * ρ^(supp s).card := by
  rw [noiseStep,Law.mean_map]
  simp only [chi_shift,Law.mean_smul,noise_character]

theorem walk_eq (j : ℕ) (x : Cube ι) :
    walk (noiseStep h₀ h₁) j x =
      noiseStep (pow_nonneg h₀ j) (pow_le_one₀ h₀ h₁) x := by
  induction j with
  | zero =>
    apply Law.ext_chi
    intro s
    rw [walk,Law.mean_point,step_coeff]
    simp
  | succ j ih =>
    apply Law.ext_chi
    intro s
    rw [walk,ih,Law.mean_bind,step_coeff]
    simp_rw [step_coeff h₀ h₁ _ s]
    rw [Law.mean_mul,step_coeff,pow_succ ρ,mul_pow,mul_assoc]

theorem step_stationary :
    (Law.uniform (Cube ι)).bind (noiseStep h₀ h₁) = Law.uniform _ := by
  apply Law.ext_mean
  intro f
  rw [Law.mean_bind]
  simp only [noiseStep,Law.mean_map]
  rw [Law.mean_comm]
  refine Eq.trans ?_ ((noiseLaw ρ h₀ h₁ ι).mean_const _)
  apply congrArg (noiseLaw ρ h₀ h₁ ι).mean
  funext z
  rw [Law.mean_uniform,Law.mean_uniform]
  exact avg_equiv (shift_involutive z).toPerm _ _ (fun _ => rfl)

theorem step_distance (x : Cube ι) :
    Close (Fintype.card ι * ρ) (noiseStep h₀ h₁ x) (Law.uniform _) := by
  let e : Equiv.Perm (Cube ι) := (shift_involutive x).toPerm
  have he : noiseStep h₀ h₁ x = (noiseLaw ρ h₀ h₁ ι).map e := by
    apply congrArg (noiseLaw ρ h₀ h₁ ι).map
    funext z
    exact shift_comm x z
  rw [he,← Law.map_equiv_uniform e]
  apply Close.map
  apply Close.of_dominates (by positivity)
  intro z
  have hh : 1 - Fintype.card ι * ρ ≤ (1-ρ)^Fintype.card ι := by
    simpa only [mul_neg,sub_eq_add_neg] using
      one_add_mul_le_pow (by linarith : -2 ≤ -ρ) (Fintype.card ι)
  calc
    _ ≤ (1-ρ)^Fintype.card ι * (Law.uniform (Cube ι)).w z :=
      mul_le_mul_of_nonneg_right hh (Law.nonneg _ _)
    _ = ∏ _i : ι, (1-ρ)/2 := by
      simp [Law.uniform,Cube,div_eq_mul_inv,mul_pow]
    _ ≤ _ := by
      apply prod_le_prod
      · exact fun _ _ => by linarith
      intro i _
      change (1-ρ)/2 ≤ (1+ρ*signBit (z i))/2
      cases z i <;> simp [signBit] <;> linarith

theorem walk_mixing (j : ℕ) (x : Cube ι) :
    Close (Fintype.card ι * ρ^j) (walk (noiseStep h₀ h₁) j x) (Law.uniform _) := by
  rw [walk_eq]
  exact step_distance _ _ _

end Juntas
