import Juntas.Signed
import Juntas.PathMap
import Juntas.Extra

/-! The signed identity remains true after an unknown shift. This
is the form used when the response hides a linear function. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Signed
variable {X Y : Type} [Fintype X] [Fintype Y] {op : X → X → X}
    {μ ν : Law X} (S : Signed op μ ν)

theorem equiv_weight (e : X ≃ Y) (μ : Law X) (x : X) :
    (μ.map e).w (e x) = μ.w x := by
  rw [Law.map_w,← μ.prob_point]
  exact Law.prob_congr _ fun _ => e.injective.eq_iff

def transport (e : X ≃ Y) (m : Y → Y → Y) (h : ∀ x y, e (op x y) = m (e x) (e y)) :
    Signed m (μ.map e) (ν.map e) where
  k y := S.k (e.symm y)
  total := by rw [← e.sum_comp]; simp [S.total]
  correct y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← e.sum_comp,equiv_weight]
    simpa only [equiv_weight,← h,Equiv.symm_apply_apply] using S.correct x
  left y := by
    intro z
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨a,rfl⟩ := e.surjective z
    rw [← h,← h,S.left]
  right z := by
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨a,rfl⟩ := e.surjective z
    dsimp only
    rw [← h,← h]
    exact congrArg e (S.right a x)

theorem transport_mass (e : X ≃ Y) (m : Y → Y → Y)
    (h : ∀ x y, e (op x y) = m (e x) (e y)) :
    absMass (S.transport e m h).k = absMass S.k := by
  rw [absMass,← e.sum_comp,absMass]
  simp only [transport,Equiv.symm_apply_apply]

variable [AddCommGroup X] (C : Signed (· + ·) μ ν)

theorem shifted (u : X) (g : X → ℝ) :
    (μ.addNoise u).mean (C.adjust g) =
    (1-1/absMass C.k)/2 + (ν.addNoise u).mean g / absMass C.k := by
  rw [Law.addNoise,Law.addNoise,Law.mean_map,Law.mean_map]
  refine Eq.trans ?_ (C.adjusted_mean (fun x => g (u+x)))
  apply congrArg μ.mean
  funext x
  simp [adjust,add_assoc]

theorem translated_random {T : Type} [Fintype T] (π₁ : Law T)
    (v : T → X) (g : X → ℝ) :
    (π₁.bind (fun t => μ.addNoise (v t))).mean (C.adjust g) -
      (Law.uniform X).mean (C.adjust g) =
    ((π₁.bind (fun t => ν.addNoise (v t))).mean g - (Law.uniform X).mean g) / absMass C.k := by
  rw [Law.mean_bind,Law.mean_bind,C.adjusted_uniform]
  simp only [C.shifted,Law.mean_add,Law.mean_const,div_eq_mul_inv,Law.mean_mul]
  ring

end Juntas.Signed
