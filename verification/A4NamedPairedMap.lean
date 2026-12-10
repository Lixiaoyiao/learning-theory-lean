import A4CHNamedGraphOfValues

/-! Product of two actual named functions, with componentwise
evaluation for decision-key encodings. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def pairedMapValue (f g z w : bSet B) : B :=
  ⨆ a : bSet B, ⨆ c : bSet B, ⨆ b : bSet B, ⨆ d : bSet B,
    ((z =ᴮ bSet.pair a c) ⊓ (w =ᴮ bSet.pair b d)) ⊓
    ((bSet.pair a b ∈ᴮ f) ⊓ (bSet.pair c d ∈ᴮ g))

private theorem pairedMapValue_source_ext (f g w : bSet B) :
    bSet.B_ext (fun z => pairedMapValue f g z w) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf
      (bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const) bSet.B_ext_const))))

private theorem pairedMapValue_target_ext (f g z : bSet B) :
    bSet.B_ext (pairedMapValue f g z) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf
      (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left) bSet.B_ext_const))))

def namedPairedMap (S T U W f g : bSet B) : bSet B :=
  namedGraphOfValues (bSet.prod S T) (bSet.prod U W) (pairedMapValue f g)

theorem namedPairedMap_evaluates {D : B} {S T U W f g a c b d : bSet B}
    (ha : D ≤ a ∈ᴮ S) (hc : D ≤ c ∈ᴮ T) (hb : D ≤ b ∈ᴮ U) (hd : D ≤ d ∈ᴮ W)
    (hf : D ≤ bSet.pair a b ∈ᴮ f) (hg : D ≤ bSet.pair c d ∈ᴮ g) :
    D ≤ bSet.pair (bSet.pair a c) (bSet.pair b d) ∈ᴮ namedPairedMap S T U W f g := by
  rw [namedPairedMap,namedGraphOfValues_mem _ _ _ (pairedMapValue_source_ext f g) (pairedMapValue_target_ext f g)]
  exact le_inf (le_inf (bSet.prod_mem ha hc) (bSet.prod_mem hb hd))
    (le_iSup_of_le a (le_iSup_of_le c (le_iSup_of_le b (le_iSup_of_le d
      (le_inf (le_inf bSet.bv_refl bSet.bv_refl) (le_inf hf hg))))))

private theorem pairedMapValue_unique {D : B} {f g z w a c b d : bSet B}
    (hf : D ≤ bSet.is_func f) (hg : D ≤ bSet.is_func g)
    (hz : D ≤ z =ᴮ bSet.pair a c) (h₁ : D ≤ bSet.pair a b ∈ᴮ f) (h₂ : D ≤ bSet.pair c d ∈ᴮ g) :
    D ⊓ pairedMapValue f g z w ≤ w =ᴮ bSet.pair b d := by
  unfold pairedMapValue
  simp only [inf_iSup_eq']
  apply iSup_le
  intro a'
  apply iSup_le
  intro c'
  apply iSup_le
  intro b'
  apply iSup_le
  intro d'
  let E := D ⊓ (((z =ᴮ bSet.pair a' c') ⊓ (w =ᴮ bSet.pair b' d')) ⊓
    ((bSet.pair a' b' ∈ᴮ f) ⊓ (bSet.pair c' d' ∈ᴮ g)))
  have hp := bSet.pair_eq_pair_iff.mp (bSet.bv_trans
    (bSet.bv_symm (inf_le_left.trans hz))
    (inf_le_right.trans (inf_le_left.trans inf_le_left)) :
    E ≤ bSet.pair a c =ᴮ bSet.pair a' c')
  have hb := bSet.eq_of_is_func_of_eq (inf_le_left.trans hf) hp.1 (inf_le_left.trans h₁)
    (inf_le_right.trans (inf_le_right.trans inf_le_left))
  have hd := bSet.eq_of_is_func_of_eq (inf_le_left.trans hg) hp.2 (inf_le_left.trans h₂)
    (inf_le_right.trans (inf_le_right.trans inf_le_right))
  exact bSet.bv_trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    (bSet.pair_congr (bSet.bv_symm hb) (bSet.bv_symm hd))

theorem namedPairedMap_is_function {G : B} {S T U W f g : bSet B}
    (hf : G ≤ bSet.is_function S U f) (hg : G ≤ bSet.is_function T W g) :
    G ≤ bSet.is_function (bSet.prod S T) (bSet.prod U W) (namedPairedMap S T U W f g) := by
  apply namedGraphOfValues_is_function _ _ _ (pairedMapValue_source_ext f g) (pairedMapValue_target_ext f g)
  · intro z
    let D := G ⊓ (z ∈ᴮ bSet.prod S T)
    obtain ⟨s,hs,t,ht,hst⟩ := bSet.mem_prod_iff₂.mp (show D ≤ z ∈ᴮ bSet.prod S T from inf_le_right)
    obtain ⟨u,hu,hsu⟩ := namedFunction_value_exists (inf_le_left.trans hf) hs
    obtain ⟨w,hw,htw⟩ := namedFunction_value_exists (inf_le_left.trans hg) ht
    exact le_iSup_of_le (bSet.pair u w) (le_inf (bSet.prod_mem hu hw)
      (le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le u (le_iSup_of_le w
        (le_inf (le_inf hst bSet.bv_refl) (le_inf hsu htw)))))))
  · intro D z u v hDG hz hU hV
    obtain ⟨s,hs,t,ht,hst⟩ := bSet.mem_prod_iff₂.mp hz
    obtain ⟨x,_,hsx⟩ := namedFunction_value_exists (hDG.trans hf) hs
    obtain ⟨y,_,hty⟩ := namedFunction_value_exists (hDG.trans hg) ht
    have hF := hDG.trans (hf.trans (inf_le_left.trans inf_le_left))
    have hG := hDG.trans (hg.trans (inf_le_left.trans inf_le_left))
    exact bSet.bv_trans ((le_inf le_rfl hU).trans (pairedMapValue_unique hF hG hst hsx hty))
      (bSet.bv_symm ((le_inf le_rfl hV).trans (pairedMapValue_unique hF hG hst hsx hty)))

/-- Actual identity conversion on a carrier. -/
def namedIdentityMap (X : bSet B) : bSet B := namedGraphOfValues X X (fun x y => x =ᴮ y)

theorem namedIdentityMap_pair {D : B} {X x : bSet B} (hx : D ≤ x ∈ᴮ X) :
    D ≤ bSet.pair x x ∈ᴮ namedIdentityMap X := by
  rw [namedIdentityMap,namedGraphOfValues_mem _ _ _ (fun _ => bSet.B_ext_bv_eq_left) (fun _ => bSet.B_ext_bv_eq_right)]
  exact le_inf (le_inf hx hx) bSet.bv_refl

theorem namedIdentityMap_is_function (X : bSet B) :
    (⊤ : B) ≤ bSet.is_function X X (namedIdentityMap X) := by
  apply namedGraphOfValues_is_function _ _ _ (fun _ => bSet.B_ext_bv_eq_left) (fun _ => bSet.B_ext_bv_eq_right)
  · intro x
    exact le_iSup_of_le x (le_inf inf_le_right bSet.bv_refl)
  · intro D x y z _ _ hy hz
    exact bSet.bv_trans (bSet.bv_symm hy) hz

#print axioms namedPairedMap_evaluates
#print axioms namedPairedMap_is_function
end A4CH
