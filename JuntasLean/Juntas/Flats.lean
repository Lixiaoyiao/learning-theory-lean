import Juntas.Rank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Affine spaces of codimension at least g are contained in fibers
of g independent linear forms. The descriptions counted below include
dependent tuples as well. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding

variable {K Y : Type} [Field K] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] {g : ℕ}

def Flat (K : Type) [Field K] {Y : Type} [AddCommGroup Y] [Module K Y]
    (g : ℕ) (P : Y → Prop) :=
  ∃ (U : Submodule K Y) (z : Y), g ≤ finrank K (Y ⧸ U) ∧ ∀ y, P y ↔ y - z ∈ U

abbrev System (K Y : Type) [Field K] [AddCommGroup Y] [Module K Y] (g : ℕ) :=
  (Y →ₗ[K] (Fin g → K)) × (Fin g → K)

def systemTest (a : System K Y g) (y : Y) := a.1 y = a.2

theorem projection_exists (h : g ≤ finrank K Y) :
    ∃ L : Y →ₗ[K] (Fin g → K), Function.Surjective L := by
  let T := Fin (finrank K Y-g) → K
  have he : finrank K Y = finrank K ((Fin g → K) × T) := by
    unfold T
    rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ he
  exact ⟨(LinearMap.fst K _ T).comp e.toLinearMap,fun v =>
    ⟨e.symm (v,0),by simp⟩⟩

theorem dominates {P : Y → Prop} (h : Flat K g P) :
    ∃ a : System K Y g, Function.Surjective a.1 ∧ ∀ y, P y → systemTest a y := by
  obtain ⟨U,z,hg,hp⟩ := h
  obtain ⟨L,hL⟩ := projection_exists hg
  refine ⟨(L.comp U.mkQ,L (U.mkQ z)),hL.comp U.mkQ_surjective,fun y hy => ?_⟩
  have he : U.mkQ y = U.mkQ z := by
    rw [← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero U).mpr ((hp y).mp hy)
  exact congrArg L he

omit [FiniteDimensional K Y] in
theorem flat_linear {Z : Type} [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (L : Y →ₗ[K] Z) (hl : Function.Surjective L) (z : Z)
    (hg : g ≤ finrank K Z) : Flat K g (fun y => L y = z) := by
  obtain ⟨x,rfl⟩ := hl z
  refine ⟨LinearMap.ker L,x,?_,fun y => ?_⟩
  · rw [(L.quotKerEquivOfSurjective hl).finrank_eq]
    exact hg
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]

variable [Fintype K] [Fintype Y]

omit [FiniteDimensional K Y] in
theorem system_count : Fintype.card (System K Y g) =
    Fintype.card K ^ (g*(finrank K Y+1)) := by
  rw [Fintype.card_prod,card_lin,Fintype.card_fun,Fintype.card_fin,← pow_mul,← pow_add]
  ring_nf

omit [FiniteDimensional K Y] in
theorem system_uniform (a : System K Y g) (h : Function.Surjective a.1) :
    (Law.uniform Y).prob (systemTest a) = 1 / (Fintype.card K:ℝ)^g := by
  have hu : (Law.uniform Y).map a.1 = Law.uniform _ := by
    apply uniform_of_action
    intro y
    obtain ⟨v,rfl⟩ := h y
    exact ⟨Equiv.addRight v,fun x => map_add a.1 x v⟩
  change (Law.uniform Y).prob (fun y => a.1 y = a.2) = _
  rw [← Law.map_w,hu]
  simp only [Law.uniform,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

end Juntas.Decoding
