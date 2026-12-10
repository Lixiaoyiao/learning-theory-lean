import A4GeneratedBorel

/-! An actual typed function graph formed by comprehension of its
Boolean-valued extensional value relation. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The named graph of typed keys and values whose actual pair satisfies
the model relation. -/
def namedGraphOfValues (X Y : bSet B) (F : bSet B → bSet B → B) : bSet B :=
  let D := bSet.prod X Y
  bSet.subset.mk (u := D) (fun i => ⨆ x : bSet B, ⨆ y : bSet B,
    (D.func i =ᴮ bSet.pair x y) ⊓ F x y)

theorem namedGraphOfValues_mem (X Y : bSet B) (F : bSet B → bSet B → B)
    (hKey : ∀ y, bSet.B_ext (fun x => F x y)) (hVal : ∀ x, bSet.B_ext (F x)) (x y : bSet B) :
    (bSet.pair x y ∈ᴮ namedGraphOfValues X Y F) = ((x ∈ᴮ X) ⊓ (y ∈ᴮ Y)) ⊓ F x y := by
  unfold namedGraphOfValues
  rw [comprehension_mem_value _ _ (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)))]
  apply le_antisymm
  · refine le_inf (le_inf (bSet.mem_left_of_prod_mem inf_le_left) (bSet.mem_right_of_prod_mem inf_le_left)) ?_
    apply inf_le_right.trans
    apply iSup_le
    intro x'
    apply iSup_le
    intro y'
    let D := (bSet.pair x y =ᴮ bSet.pair x' y') ⊓ F x' y'
    have he := bSet.pair_eq_pair_iff.mp
      (inf_le_left : D ≤ bSet.pair x y =ᴮ bSet.pair x' y')
    have hF : D ≤ F x y' := (le_inf (bSet.bv_symm he.1) inf_le_right).trans (hKey y' x' x)
    exact (le_inf (bSet.bv_symm he.2) hF).trans (hVal x y' y)
  · exact le_inf (bSet.prod_mem (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))
      (le_iSup_of_le x (le_iSup_of_le y (le_inf bSet.bv_refl inf_le_right)))

set_option maxHeartbeats 1200000 in
theorem namedGraphOfValues_is_function {Γ : B} (X Y : bSet B) (F : bSet B → bSet B → B)
    (hKey : ∀ y, bSet.B_ext (fun x => F x y)) (hVal : ∀ x, bSet.B_ext (F x))
    (hTot : ∀ x : bSet B, Γ ⊓ (x ∈ᴮ X) ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ F x y)
    (hUnique : ∀ (D : B) (x y z : bSet B), D ≤ Γ → D ≤ x ∈ᴮ X → D ≤ F x y → D ≤ F x z → D ≤ y =ᴮ z) :
    Γ ≤ bSet.is_function X Y (namedGraphOfValues X Y F) := by
  let g := namedGraphOfValues X Y F
  have hMem (x y : bSet B) := namedGraphOfValues_mem X Y F hKey hVal x y
  refine le_inf (le_inf ?_ ?_) bSet.subset.mk_subset
  · apply le_iInf
    intro x
    apply le_iInf
    intro x'
    apply le_iInf
    intro y
    apply le_iInf
    intro z
    rw [← deduction,← deduction]
    let D := (Γ ⊓ ((bSet.pair x y ∈ᴮ g) ⊓ (bSet.pair x' z ∈ᴮ g))) ⊓ (x =ᴮ x')
    have hD : D ≤ Γ := inf_le_left.trans inf_le_left
    have hxy : D ≤ ((x ∈ᴮ X) ⊓ (y ∈ᴮ Y)) ⊓ F x y :=
      (inf_le_left.trans (inf_le_right.trans inf_le_left)).trans_eq (hMem x y)
    have hxz : D ≤ ((x' ∈ᴮ X) ⊓ (z ∈ᴮ Y)) ⊓ F x' z :=
      (inf_le_left.trans (inf_le_right.trans inf_le_right)).trans_eq (hMem x' z)
    exact hUnique D x y z hD (hxy.trans (inf_le_left.trans inf_le_left)) (hxy.trans inf_le_right)
      ((le_inf (bSet.bv_symm inf_le_right) (hxz.trans inf_le_right)).trans (hKey z x' x))
  · apply le_iInf
    intro x
    rw [← deduction]
    refine (le_inf le_rfl (hTot x)).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    refine le_inf (inf_le_right.trans inf_le_left) ?_
    rw [hMem]
    exact le_inf (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right)

/-- Apply a genuine typed function under an arbitrary local condition
to obtain its actual named value and lookup. -/
theorem namedFunction_value_exists {D : B} {X Y g x : bSet B}
    (h : D ≤ bSet.is_function X Y g) (hx : D ≤ x ∈ᴮ X) :
    ∃ y : bSet B, (D ≤ y ∈ᴮ Y) ∧ D ≤ bSet.pair x y ∈ᴮ g := by
  have ht := (le_inf ((bSet.is_total_of_is_function h).trans (iInf_le _ x)) hx).trans bv_imp_elim
  obtain ⟨y,hy⟩ := bSet.exists_convert ht (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  exact ⟨y,hy.trans inf_le_left,hy.trans inf_le_right⟩

#print axioms namedGraphOfValues_is_function
#print axioms namedFunction_value_exists

end A4CH
