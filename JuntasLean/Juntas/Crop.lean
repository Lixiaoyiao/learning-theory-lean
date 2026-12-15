import Juntas.DecodeLinear
import Juntas.PublicDecoder
import Juntas.Colors
import Juntas.Regroup

/-! Reducing word-shaped LPN to a standard binary LPN challenge, with
unused columns dropped by a public linear projection. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {T V R : Type} [AddCommGroup T] [Fintype T] [Module F2 T]
    [AddCommGroup V] [Fintype V] [Module F2 V]
    [AddCommGroup R] [Fintype R] [Module F2 R]

theorem uniform_linear_map (P : V →ₗ[F2] R) (h : Function.Surjective P) :
    (Law.uniform _).map P = Law.uniform R := by
  apply uniform_of_action
  intro y
  obtain ⟨v,rfl⟩ := h y
  exact ⟨Equiv.addRight v,fun x => P.map_add x v⟩

theorem project_maps (P : V →ₗ[F2] R) (h : Function.Surjective P) :
    (Law.uniform (T →ₗ[F2] V)).map (fun A => P.comp A) = Law.uniform _ := by
  obtain ⟨s,hs⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  apply uniform_of_action
  intro y
  refine ⟨Equiv.addRight (s.comp y),fun a => ?_⟩
  ext x
  change P (a x + s (y x)) = P (a x) + y x
  rw [map_add,show P (s (y x)) = y x from DFunLike.congr_fun hs (y x)]

theorem project_lpn (P : V →ₗ[F2] R) (h : Function.Surjective P) (μ : Law V)
    (D : (T →ₗ[F2] R) → R → ℝ) :
    lpnGap μ (fun A z => D (P.comp A) (P z)) = lpnGap (μ.map P) D := by
  unfold lpnGap
  rw [← Law.mean_uniform,← Law.mean_uniform (α := T →ₗ[F2] R),← project_maps P h,Law.mean_map]
  apply congrArg (Law.uniform _).mean
  funext A
  have hn : avg (fun x => D (P.comp A) (P x)) = avg (D (P.comp A)) := by
    rw [← Law.mean_uniform,← Law.mean_uniform (α := R),← uniform_linear_map P h,Law.mean_map]
  rw [hn]
  simp only [response,Law.mean_bind,Law.addNoise,Law.mean_map,map_add,LinearMap.comp_apply]

variable {K J B L : Type} [AddCommGroup K] [Module F2 K] (c : Codec K)
  (e : Arrangement (J × Bits) L B)

def binaryNoise (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (B : Type) [Fintype B] [DecidableEq B] :=
  (errors B η h₀ h₁).map (fun z i => digit2.symm (z i))

def crop : (B → F2) →ₗ[F2] (J → K) where
  toFun z j := c.bits.symm (fun i => digit2 (z (e (.inl (j,i)))))
  map_add' x y := by
    funext j
    rw [Pi.add_apply,← c.decode_add]
    apply congrArg c.bits.symm
    funext i
    exact digit_add _ _
  map_smul' a x := by
    rcases f2_cases a with rfl|rfl
    · simp [show digit2 0 = false by decide]
      funext j
      exact c.decode_zero
    simp

theorem crop_surj : Function.Surjective (crop c e) := by
  intro v
  let z := fun b => Sum.elim (fun p : J × Bits => digit2.symm (c.bits (v p.1) p.2))
    (fun _ => 0) (e.symm b)
  refine ⟨z,?_⟩
  funext j
  simp [crop,z]

variable [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] [Fintype K] {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)

theorem crop_error :
    (binaryNoise η h₀ h₁ B).map (crop c e) = fieldNoise c h₀ h₁ J := by
  let cut : (J × Bits) ≃ (J × Bits) := Equiv.refl _
  let trim := fun z : Cube B => (ungroup e Bool z).1
  have hh : (errors B η h₀ h₁).map trim = errors (J × Bits) η h₀ h₁ := by
    have he := iid_ungroup e (coin η h₀ h₁)
    apply Law.ext_mean
    intro f
    have ht := congrArg (fun p => Law.mean p (fun z => f z.1)) he
    dsimp only at ht
    rw [Law.mean_map,Law.mean_prodLaw] at ht
    simp only [Law.mean_const] at ht
    rw [Law.mean_map]
    exact ht
  have hc : (errors (J × Bits) η h₀ h₁).map (Law.cut cut) = allRaw h₀ h₁ J :=
    Law.pi_cut _ _
  rw [binaryNoise,Law.map_comp,fieldNoise,← hc,← hh,Law.map_comp,Law.map_comp]
  apply congrArg (Law.map _)
  funext z j
  change c.bits.symm (fun i => digit2 (digit2.symm (z (e (.inl (j,i)))))) = _
  simp only [Equiv.apply_symm_apply]
  rfl

end Juntas.Decoding
