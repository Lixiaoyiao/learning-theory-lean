import Juntas.Adaptive
import Mathlib.Data.Nat.ModEq

/-! Reading a complete vector by blocks of g coordinates. The last
block is padded cyclically with distinct coordinates. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding
variable {g r t : ℕ}

def chunk (h : 0 < r) (i : Fin t) (j : Fin g) : Fin r :=
  ⟨(i.val*g+j.val)%r,Nat.mod_lt _ h⟩

theorem chunk_inj (hr : 0 < r) (h : g ≤ r) (i : Fin t) :
    Function.Injective (chunk (g := g) hr i) := by
  intro x y he
  have ha : x.val % r = y.val % r :=
    Nat.ModEq.add_left_cancel' (i.val*g) (congrArg Fin.val he)
  rw [Nat.mod_eq_of_lt (x.isLt.trans_le h),Nat.mod_eq_of_lt (y.isLt.trans_le h)] at ha
  exact Fin.ext ha

theorem chunk_cover (hr : 0 < r) (hg : 0 < g) (ht : r ≤ t*g) (x : Fin r) :
    ∃ i : Fin t, ∃ j : Fin g, chunk hr i j = x := by
  refine ⟨⟨x.val/g,(Nat.div_lt_iff_lt_mul hg).mpr (x.isLt.trans_le ht)⟩,
    ⟨x.val%g,Nat.mod_lt _ hg⟩,Fin.ext ?_⟩
  change (x.val/g*g+x.val%g)%r = x.val
  rw [Nat.div_add_mod' _ _,Nat.mod_eq_of_lt x.isLt]

variable {K Y O : Type} [Field K] [Fintype K] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y]

def projection (K : Type) [Field K] {g r : ℕ} (p : Fin g → Fin r) :
    (Fin r → K) →ₗ[K] (Fin g → K) where
  toFun z := z ∘ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_complete (f : Y → O) (hg : 0 < g) (hr : g ≤ finrank K Y)
    (ht : finrank K Y ≤ t*g) :
    Queries K g (t*Fintype.card K^g) f := by
  let r := finrank K Y
  have h : 0 < r := hg.trans_le hr
  let e : Y ≃ₗ[K] (Fin r → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,Fintype.card_fin])
  let C (i : Fin t) := (projection K (chunk (g := g) h i)).comp e.toLinearMap
  let P (p : Fin t × (Fin g → K)) (y : Y) := C p.1 y = p.2
  refine nonadaptive univ P ?_ f ?_ ?_
  · rintro ⟨i,z⟩ _
    apply flat_linear (C i) _ z (by rw [finrank_pi,Fintype.card_fin])
    exact (chunk_inj h hr i).surjective_comp_right.comp e.surjective
  · intro x y hxy
    apply congrArg f
    apply e.injective
    funext a
    obtain ⟨i,j,rfl⟩ := chunk_cover h hg ht a
    exact congrFun (show C i x = C i y from (hxy (i,C i y) (mem_univ _)).mpr rfl) j
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

end Juntas.Decoding
