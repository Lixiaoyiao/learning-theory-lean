import Juntas.Coordinate
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Distances with a public random seed. The seed is drawn once and is
visible to the test, even under conditional tensorization. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {A X Y J : Type} [Fintype A] [Fintype X] [Fintype Y]

def JointClose (ε : ℝ) (p : Law A) (K L : A → Law X) : Prop :=
  ∀ g : A → X → ℝ, (∀ a, Test (g a)) →
    |p.mean (fun a => (K a).mean (g a)) - p.mean (fun a => (L a).mean (g a))| ≤ ε

variable {p : Law A} {K L : A → Law X} {ε : ℝ}

theorem JointClose.post (h : JointClose ε p K L) (f : A → X → Law Y) :
    Close ε (p.bind fun a => (K a).bind (f a)) (p.bind fun a => (L a).bind (f a)) := by
  intro g hg
  simp only [Law.mean_bind]
  exact h _ fun _ _ => Law.test_mean _ hg

theorem JointClose.ignore (h : JointClose ε p K L) :
    Close ε (p.bind K) (p.bind L) := by
  intro g hg
  rw [Law.mean_bind,Law.mean_bind]
  exact h (fun _ => g) fun _ => hg

theorem JointClose.iid (h : JointClose ε p K L) (m : ℕ) :
    JointClose (m*ε) p (fun a => (K a).iid m) (fun a => (L a).iid m) := by
  induction m with
  | zero =>
    intro g _
    simp only [Law.mean,Law.iid,Law.piLaw,Fintype.prod_empty,Nat.cast_zero,zero_mul,
      sub_self,abs_zero,le_refl]
  | succ m ih =>
    intro g hg
    simp only [Law.mean_iid_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    let f (a : A) (xs : Fin m → X) :=
      (K a).mean (fun x => g a (Fin.cons x xs))
    let F (a : A) (x : X) :=
      (L a).iid m |>.mean (fun xs => g a (Fin.cons x xs))
    have he (a : A) (P : Law (Fin m → X)) : (K a).mean
        (fun x => P.mean (fun xs => g a (Fin.cons x xs))) = P.mean (f a) := by
      rw [Law.mean_comm]
    refine le_trans (abs_sub_le _ (p.mean fun a => (K a).mean (F a)) _) (add_le_add ?_ ?_)
    · unfold F
      simp_rw [he]
      exact ih f (fun a _ => Law.test_mean _ (fun _ => hg a _))
    · exact h F (fun a _ => Law.test_mean _ (fun _ => hg a _))

theorem Law.mean_sq (p : Law A) (g : A → ℝ) : p.mean g ^ 2 ≤ p.mean (fun a => g a ^ 2) := by
  have hh : 0 ≤ p.mean (fun a => (g a)^2 - (2*p.mean g)*g a + p.mean g ^ 2) := by
    apply p.mean_nonneg
    intro x
    linarith [sq_nonneg (g x - p.mean g)]
  rw [Law.mean_add,Law.mean_sub,Law.mean_smul,Law.mean_const] at hh
  linarith

def energy (μ ν : Law X) := ∑ x, (μ.w x - ν.w x)^2

theorem test_energy (μ ν : Law X) {g : X → ℝ} (hg : Test g) :
    (μ.mean g - ν.mean g)^2 ≤ (Fintype.card X : ℝ) / 4 * energy μ ν := by
  have he : μ.mean g - ν.mean g = ∑ x, (g x - 1/2) * (μ.w x - ν.w x) := by
    simp only [Law.mean,mul_sub,sub_mul,sum_sub_distrib,← mul_sum,Law.total]
    simp only [mul_comm]
    ring
  rw [he,energy]
  apply le_trans (sum_mul_sq_le_sq_mul_sq _ _ _)
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _x : X, (1:ℝ)/4 := sum_le_sum fun x _ => by
      obtain ⟨h₀,h₁⟩ := hg x
      nlinarith
    _ = _ := by simp; ring

theorem joint_of_energy (p : Law A) (K L : A → Law X) {d : ℝ}
    (h : p.mean (fun a => energy (K a) (L a)) ≤ d) :
    JointClose (Real.sqrt (Fintype.card X * d)/2) p K L := by
  intro g hg
  rw [← Law.mean_sub]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq_abs]
  have hh := (p.mean_sq (fun a => (K a).mean (g a) - (L a).mean (g a))).trans
    (p.mean_mono (fun a => test_energy _ _ (hg a)))
  rw [Law.mean_smul] at hh
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]

end Juntas
