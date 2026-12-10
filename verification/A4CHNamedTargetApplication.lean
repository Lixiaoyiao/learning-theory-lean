import A4CHNamedGraphOfValues

/-! Evaluate an actual target function graph on its named input. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def targetApplicationValue (key y : bSet B) : B :=
  ⨆ f : bSet B, ⨆ x : bSet B, (key =ᴮ bSet.pair f x) ⊓ (bSet.pair x y ∈ᴮ f)

private theorem targetApplicationValue_key_ext (y : bSet B) : bSet.B_ext (fun k => targetApplicationValue k y) := by
  unfold targetApplicationValue
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const))

private theorem targetApplicationValue_out_ext (k : bSet B) : bSet.B_ext (targetApplicationValue k) := by
  unfold targetApplicationValue
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right))

private theorem targetApplicationValue_pair (f x y : bSet B) :
    targetApplicationValue (bSet.pair f x) y = (bSet.pair x y ∈ᴮ f) := by
  unfold targetApplicationValue
  apply le_antisymm _ (le_iSup_of_le f (le_iSup_of_le x (le_inf bSet.bv_refl le_rfl)))
  apply iSup_le
  intro f'
  apply iSup_le
  intro x'
  let D := (bSet.pair f x =ᴮ bSet.pair f' x') ⊓ (bSet.pair x' y ∈ᴮ f')
  have he := bSet.pair_eq_pair_iff.mp (inf_le_left : D ≤ bSet.pair f x =ᴮ bSet.pair f' x')
  exact bSet.mem_congr (bSet.pair_congr (bSet.bv_symm he.2) bSet.bv_refl) (bSet.bv_symm he.1) inf_le_right

/-- The actual graph of the test-only map from a target and input to the
value of that target at that input. -/
def namedTargetApplicationGraph (T X Y : bSet B) : bSet B :=
  namedGraphOfValues (bSet.prod T X) Y targetApplicationValue

theorem namedTargetApplicationGraph_lookup (T X Y f x y : bSet B) :
    (bSet.pair (bSet.pair f x) y ∈ᴮ namedTargetApplicationGraph T X Y) =
      ((bSet.pair f x ∈ᴮ bSet.prod T X) ⊓ (y ∈ᴮ Y)) ⊓ (bSet.pair x y ∈ᴮ f) := by
  rw [namedTargetApplicationGraph,
    namedGraphOfValues_mem _ _ _ targetApplicationValue_key_ext targetApplicationValue_out_ext,
    targetApplicationValue_pair]

set_option maxHeartbeats 1100000 in
theorem namedTargetApplicationGraph_is_function {Γ : B} (T X Y : bSet B)
    (hT : Γ ≤ T ⊆ᴮ bSet.functions X Y) :
    Γ ≤ bSet.is_function (bSet.prod T X) Y (namedTargetApplicationGraph T X Y) := by
  apply namedGraphOfValues_is_function _ _ _ targetApplicationValue_key_ext targetApplicationValue_out_ext
  · intro k
    let D := Γ ⊓ (k ∈ᴮ bSet.prod T X)
    obtain ⟨f,hf,x,hx,hEq⟩ := bSet.mem_prod_iff₂.mp (inf_le_right : D ≤ k ∈ᴮ bSet.prod T X)
    have hF : D ≤ bSet.is_function X Y f := bSet.mem_functions_iff.mp
      (bSet.mem_of_mem_subset (inf_le_left.trans hT) hf)
    obtain ⟨y,hy,he⟩ := namedFunction_value_exists hF hx
    exact le_iSup_of_le y (le_inf hy (le_iSup_of_le f (le_iSup_of_le x (le_inf hEq he))))
  · intro D k y z hD hk hy hz
    obtain ⟨f,hf,x,_,hEq⟩ := bSet.mem_prod_iff₂.mp hk
    have hF : D ≤ bSet.is_func f := (bSet.mem_functions_iff.mp
      (bSet.mem_of_mem_subset (hD.trans hT) hf)).trans (inf_le_left.trans inf_le_left)
    have hy' : D ≤ bSet.pair x y ∈ᴮ f :=
      ((le_inf hEq hy).trans (targetApplicationValue_key_ext y k (bSet.pair f x))).trans_eq (targetApplicationValue_pair f x y)
    have hz' : D ≤ bSet.pair x z ∈ᴮ f :=
      ((le_inf hEq hz).trans (targetApplicationValue_key_ext z k (bSet.pair f x))).trans_eq (targetApplicationValue_pair f x z)
    exact bSet.eq_of_is_func_of_eq hF bSet.bv_refl hy' hz'

#print axioms namedTargetApplicationGraph_is_function

end A4CH
