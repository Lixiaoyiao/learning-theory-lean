import Juntas.Law
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Hoeffding's lemma for finite real experiments. We differentiate the
log partition function twice; its second derivative is a tilted variance. -/
noncomputable section
open Finset Real
namespace Juntas.Law
variable {α : Type} [Fintype α]

theorem exists_positive (μ : Law α) : ∃ x, 0 < μ.w x := by
  by_contra! h
  have he := sum_nonpos (s := univ) (f := μ.w) (fun x _ => h x)
  rw [μ.total] at he
  linarith

private theorem deriv_tilt (μ : Law α) (f a : α → ℝ) (t : ℝ) :
    HasDerivAt (fun u => μ.mean fun x => a x * exp (u * f x))
      (μ.mean fun x => a x * f x * exp (t * f x)) t := by
  unfold mean
  apply HasDerivAt.fun_sum
  intro x _
  have h := (((hasDerivAt_id' t).mul_const (f x)).exp.const_mul (a x)).const_mul (μ.w x)
  convert h using 1
  ring

theorem mgf_bound (μ : Law α) (f : α → ℝ) {c R : ℝ}
    (hb : ∀ x, |f x - c| ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    μ.mean (fun x => exp (t * f x)) ≤ exp (t * μ.mean f + t^2 * R^2 / 2) := by
  let Z (u : ℝ) := μ.mean (fun x => exp (u * f x))
  let M (u : ℝ) := μ.mean (fun x => f x * exp (u * f x))
  let V (u : ℝ) := μ.mean (fun x => f x * f x * exp (u * f x))
  have hZ (u : ℝ) : 0 < Z u := by
    obtain ⟨x,hx⟩ := μ.exists_positive
    exact sum_pos' (fun y _ => mul_nonneg (μ.nonneg y) (exp_pos _).le)
      ⟨x,mem_univ _,mul_pos hx (exp_pos _)⟩
  have dZ (u : ℝ) : HasDerivAt Z (M u) u := by
    simpa only [Z,M,one_mul] using deriv_tilt μ f (fun _ => 1) u
  have dM (u : ℝ) : HasDerivAt M (V u) u := deriv_tilt μ f f u
  have hV (u : ℝ) : V u ≤ 2*c*M u + (R^2-c^2)*Z u := by
    unfold M Z V
    rw [← mean_smul,← mean_smul,← mean_add]
    apply mean_mono
    intro x
    have hsq : (f x - c)^2 ≤ R^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
    have h := mul_le_mul_of_nonneg_right hsq (exp_pos (u * f x)).le
    linarith
  have hm : Monotone (fun u => u*R^2 - M u / Z u) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun u => 1 * R^2 - (V u * Z u - M u * M u) / (Z u)^2)
    · intro u
      exact ((hasDerivAt_id' u).mul_const (R^2)).sub ((dM u).fun_div (dZ u) (hZ u).ne')
    · intro u
      change 0 ≤ 1 * R^2 - (V u * Z u - M u * M u) / (Z u)^2
      rw [sub_nonneg,div_le_iff₀ (by have := hZ u; positivity)]
      have hv := mul_le_mul_of_nonneg_right (hV u) (hZ u).le
      linarith [sq_nonneg (M u - c*Z u)]
  have hz : Z 0 = 1 := by simp [Z]
  have h0 : M 0 = μ.mean f := by simp [M]
  let g (u : ℝ) := u * μ.mean f + u^2 * R^2 / 2 - log (Z u)
  have dg (u : ℝ) : HasDerivAt g (μ.mean f + u*R^2 - M u / Z u) u := by
    have d := (((hasDerivAt_id' u).mul_const (μ.mean f)).add
      ((((hasDerivAt_id' u).pow 2).mul_const (R^2)).div_const 2)).sub
      ((dZ u).log (hZ u).ne')
    convert d using 1
    norm_num
    ring
  have hg : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f' := fun u => μ.mean f + u * R^2 - M u / Z u)
    · exact fun u _ => (dg u).continuousAt.continuousWithinAt
    · exact fun u _ => (dg u).hasDerivWithinAt
    · intro u hu
      have hu' : 0 ≤ u := interior_subset hu
      have h := hm hu'
      simp only [hz,h0,zero_mul,div_one] at h
      linarith
  have h := hg (Set.self_mem_Ici) (Set.mem_Ici.mpr ht) ht
  have hg0 : g 0 = 0 := by simp [g,hz]
  rw [hg0] at h
  exact (log_le_iff_le_exp (hZ t)).mp (sub_nonneg.mp h)

end Juntas.Law
