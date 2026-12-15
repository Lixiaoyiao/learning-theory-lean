import Juntas.UniversalSum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.ZMod.Basic

/-! Putting the selected columns in systematic form. These lemmas
use arbitrary finite-dimensional vector spaces, so no choice of binary
basis is built into the argument. -/
noncomputable section
open Module
open scoped Classical
namespace Juntas.Decoding
abbrev F2 := ZMod 2

variable {F E V T R : Type} [Field F] [AddCommGroup E] [Module F E]
  [AddCommGroup V] [Module F V] [AddCommGroup T] [Module F T]
  [AddCommGroup R] [Module F R]

scoped instance linFinite [Fintype E] [Fintype V] : Fintype (E →ₗ[F] V) :=
  Fintype.ofInjective (fun L : E →ₗ[F] V => (L : E → V)) DFunLike.coe_injective

def juxtapose (F V T R : Type) [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup T] [Module F T] [AddCommGroup R] [Module F R] :
    ((V →ₗ[F] R) × (T →ₗ[F] R)) ≃ (V × T →ₗ[F] R) where
  toFun z := z.1.coprod z.2
  invFun L := (L.comp (LinearMap.inl F V T),L.comp (LinearMap.inr F V T))
  left_inv p := by ext <;> simp
  right_inv L := by ext x <;> simp

def recode (P : (V × T) ≃ₗ[F] E) (U : R ≃ₗ[F] R) :
    ((V →ₗ[F] R) × (T →ₗ[F] R)) ≃ (E →ₗ[F] R) :=
  (juxtapose F V T R).trans
    ⟨fun L => U.toLinearMap.comp (L.comp P.symm.toLinearMap),
      fun B => U.symm.toLinearMap.comp (B.comp P.toLinearMap),
      fun L => by ext x <;> simp,fun B => by ext x; simp⟩

theorem recode_apply (P : (V × T) ≃ₗ[F] E) (U : R ≃ₗ[F] R)
    (L : V →ₗ[F] R) (A : T →ₗ[F] R) (x : V) (t : T) :
    recode P U (L,A) (P (x,t)) = U (L x + A t) := by
  change U ((L.coprod A) (P.symm (P (x,t)))) = _
  rw [P.symm_apply_apply]; rfl

variable [FiniteDimensional F E] [FiniteDimensional F T]

theorem systematic_form (C : E →ₗ[F] V) (h : Function.Surjective C)
    (hd : finrank F E = finrank F V + finrank F T) :
    ∃ P : (V × T) ≃ₗ[F] E, ∀ x t, C (P (x,t)) = x := by
  have hr := LinearMap.range_eq_top.mpr h
  obtain ⟨s,hs⟩ := C.exists_rightInverse_of_surjective hr
  have hv (x : V) : C (s x) = x := DFunLike.congr_fun hs x
  have hk : finrank F T = finrank F (LinearMap.ker C) := by
    have he := C.finrank_range_add_finrank_ker
    rw [hr,finrank_top,hd] at he
    omega
  let B := LinearEquiv.ofFinrankEq T (LinearMap.ker C) hk
  let F' := s.coprod ((LinearMap.ker C).subtype.comp B.toLinearMap)
  have hp (x t) : C (F' (x,t)) = x := by
    change C (s x + (B t).val) = x
    rw [map_add,hv,show C (B t).val = 0 from (B t).property,add_zero]
  have hi : Function.Injective F' := by
    rintro ⟨x,t⟩ ⟨x',t'⟩ he
    have hx : x = x' := (hp x t).symm.trans ((congrArg C he).trans (hp x' t'))
    subst x'
    change s x + (B t).val = s x + (B t').val at he
    exact Prod.ext rfl (B.injective (Subtype.ext (add_left_cancel he)))
  have hb : Function.Bijective F' := by
    refine ⟨hi,fun y => ?_⟩
    have hy : y - s (C y) ∈ LinearMap.ker C := by
      rw [LinearMap.mem_ker,map_sub,hv,sub_self]
    obtain ⟨t,ht⟩ := B.surjective ⟨_,hy⟩
    refine ⟨(C y,t),?_⟩
    change s (C y) + (B t).val = y
    rw [ht]
    exact add_sub_cancel _ _
  exact ⟨LinearEquiv.ofBijective F' hb,hp⟩

end Juntas.Decoding
