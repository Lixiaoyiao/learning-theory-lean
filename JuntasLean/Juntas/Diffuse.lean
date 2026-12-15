import Juntas.Plain
import Juntas.HalfBounds

/-! Uniform inward drift parameters. Each fixed nonzero error gives
distinct outputs, hence at most one hit in a point fiber. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

theorem Law.uniform_injection {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    {f : X → Y} (hf : Function.Injective f) (t : Y) :
    ((Law.uniform X).map f).w t ≤ 1/(Fintype.card X : ℝ) := by
  rw [Law.map_w,Law.prob_uniform]
  by_cases h : ∃ x, f x = t
  · obtain ⟨x,rfl⟩ := h
    simp only [hf.eq_iff,mass_eq,le_refl]
  push Not at h
  simp [mass,h,avg_const]

theorem Law.w_mono_mean {X Y : Type} [Fintype X] [Fintype Y] (μ : Law X)
    (z : X) {K : X → Law Y} (t : Y) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x, x ≠ z → (K x).w t ≤ δ) :
    μ.w z * (K z).w t ≤ (μ.bind K).w t ∧
    (μ.bind K).w t ≤ μ.w z * (K z).w t + δ := by
  let g (x : X) := if x = z then (K z).w t else 0
  have he : μ.mean g = μ.w z * (K z).w t := by simp [g,Law.mean,mul_ite]
  rw [← he]
  constructor
  · apply μ.mean_mono
    intro x
    by_cases hx : x = z
    · simp [g,hx]
    simp [g,hx,(K x).nonneg]
  · calc
      _ ≤ μ.mean (fun x => g x + δ) := by
        apply μ.mean_mono
        intro x
        by_cases hx : x = z
        · simp [hx,g,hd]
        simp [g,hx,h x hx]
      _ = _ := by rw [Law.mean_add,Law.mean_const]

namespace LWE
variable {B C H q : ℕ} {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)

def driftOut (C : ℕ) (a : Fin H) (e : Tri E) (i : Fin (C^23)) :=
  dest a (offset C (drift C a i) (σ.digits e))

theorem drift_zero (a : Fin H) (i : Fin (C^23)) :
    driftOut σ C a (rep3 σ.z) i = a := by simp [driftOut,offset,radix]

include m in
theorem dest_drift {a : Fin H} (ha : ¬mid (2*radius C) a)
    (e : Tri E) (i : Fin (C^23)) :
    ((driftOut σ C a e i).val:ℤ) = a.val + offset C (drift C a i) (σ.digits e) := by
  by_cases he : e = rep3 σ.z
  · simp [he,drift_zero,offset,radix]
  obtain ⟨t,_,ht⟩ := inward_safe σ m ha he i
  unfold driftOut
  rw [dest_eq ht,ht]

include m in
theorem drift_injective {a : Fin H} (ha : ¬mid (2*radius C) a)
    {e : Tri E} (he : e ≠ rep3 σ.z) : Function.Injective (driftOut σ C a e) := by
  intro i j hij
  have hh := congrArg (fun t : Fin H => (t.val:ℤ)) hij
  dsimp only at hh
  rw [dest_drift σ m ha,dest_drift σ m ha,offset,offset] at hh
  apply drift_separated m a
  apply mul_right_cancel₀ (pow_ne_zero 2 ((σ.radix_zero m.bound e).not.mpr he))
  linarith

variable [NeZero C]

def driftK (C : ℕ) [NeZero C] (a : Fin H) :=
  (tripleLaw σ.μ).bind fun e => (Law.uniform (Fin (C^23))).map (driftOut σ C a e)

include m in
theorem leakage (a : Fin H) (ha : load σ C a < 1) (t : Fin H) :
    (if a = t then σ.p^3 else 0) ≤ (driftK σ C a).w t ∧
      (driftK σ C a).w t ≤ (if a = t then σ.p^3 else 0) + 1/(C:ℝ)^23 := by
  have hn : ¬mid (2*radius C) a := fun h => ha.ne (load_deep σ m.bound _ h)
  let K (e : Tri E) := (Law.uniform (Fin (C^23))).map (driftOut σ C a e)
  have hk (e) (he : e ≠ rep3 σ.z) : (K e).w t ≤ 1/(C:ℝ)^23 := by
    simpa using Law.uniform_injection (drift_injective σ m hn he) t
  have hh := (tripleLaw σ.μ).w_mono_mean (rep3 σ.z) t (by positivity) (K := K) hk
  have he : K (rep3 σ.z) = Law.point a := by
    apply Law.ext_mean
    intro g
    simp [K,Law.mean_map,drift_zero,Law.mean_point]
  rw [triple_point,he] at hh
  change (if a = t then σ.p^3 else 0) ≤ ((tripleLaw σ.μ).bind K).w t ∧
      ((tripleLaw σ.μ).bind K).w t ≤ _
  by_cases h : a = t <;> simpa [Law.point,h,Noise.p] using hh

end LWE
end Juntas
