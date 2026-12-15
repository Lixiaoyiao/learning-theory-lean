import Juntas.LinearBlocks
import Juntas.RandomColumns
import Mathlib.FieldTheory.Finite.GaloisField

/-! Rank of a random linear projection. A nonzero annihilating
functional costs exactly one full row of constraints. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding
variable {F E V : Type} [Field F] [Fintype F] [AddCommGroup E] [Module F E]
    [Fintype E] [AddCommGroup V] [Module F V] [Fintype V]

omit [Fintype F] in
theorem card_lin : Fintype.card (E →ₗ[F] V) =
    (Fintype.card V) ^ finrank F E := by
  let b := Module.finBasis F E
  have hh : (Fin (finrank F E) → V) ≃ (E →ₗ[F] V) := (b.constr F).toEquiv
  rw [← Fintype.card_congr hh,Fintype.card_fun,Fintype.card_fin]

theorem card_dual : Fintype.card (V →ₗ[F] F) = Fintype.card V := by
  rw [card_lin,← Module.card_eq_pow_finrank]

theorem projection_uniform (f : V →ₗ[F] F) (hf : f ≠ 0) :
    (Law.uniform (E →ₗ[F] V)).map (fun C => f.comp C) = Law.uniform _ := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (show (fun y => f y) ≠ fun _ => 0 from
    fun h => hf (LinearMap.ext fun y => congrFun h y))
  change f x ≠ 0 at hx
  let w := (f x)⁻¹ • x
  have hw : f w = 1 := by simp [w,hx]
  apply uniform_of_action
  intro y
  let a := y.smulRight w
  refine ⟨Equiv.addRight a,fun C => ?_⟩
  ext t
  change f (C t + y t • w) = f (C t) + y t
  rw [map_add,map_smul,hw,smul_eq_mul,mul_one]

theorem rank_failure :
    (Law.uniform (E →ₗ[F] V)).prob (fun C => ¬Function.Surjective C) ≤
      (Fintype.card V:ℝ) / Fintype.card E := by
  let p := Law.uniform (E →ₗ[F] V)
  let R (f : V →ₗ[F] F) (C : E →ₗ[F] V) := f ≠ 0 ∧ f.comp C = 0
  have h (f : V →ₗ[F] F) : p.prob (R f) ≤ 1 / (Fintype.card E : ℝ) := by
    by_cases hf : f = 0
    · simp [R,hf,Law.prob]
    refine le_trans (p.prob_mono (Q := fun C => f.comp C = 0) (fun _ h => h.2)) ?_
    rw [← Law.map_w p (fun C => f.comp C) (0 : E →ₗ[F] F)]
    unfold p
    rw [projection_uniform f hf]
    simp only [Law.uniform,card_dual,le_refl]
  refine le_trans (p.prob_mono ?_) ((finite_union p univ R (fun f _ => h f)).trans ?_)
  · intro C hn
    have hh : LinearMap.range C < ⊤ :=
      lt_top_iff_ne_top.mpr (fun he => hn (LinearMap.range_eq_top.mp he))
    obtain ⟨f,hf,ht⟩ := (LinearMap.range C).exists_le_ker_of_lt_top hh
    exact ⟨f,mem_univ _,hf,LinearMap.ext fun x => ht ⟨x,rfl⟩⟩
  rw [card_univ,card_dual,mul_one_div]

theorem binary_rank {E V : Type} [AddCommGroup E] [Module F2 E] [Fintype E]
    [AddCommGroup V] [Module F2 V] [Fintype V] {d : ℕ}
    (hd : finrank F2 E = finrank F2 V + d) :
    (Law.uniform (E →ₗ[F2] V)).prob (fun C => ¬Function.Surjective C) ≤ 1/(2:ℝ)^d := by
  refine le_trans rank_failure ?_
  rw [Module.card_eq_pow_finrank (K := F2) (V := E),
      Module.card_eq_pow_finrank (K := F2) (V := V),hd,pow_add]
  simp only [F2,ZMod.card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  exact le_rfl

end Juntas.Decoding
