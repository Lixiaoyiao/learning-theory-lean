import A4NamedRepeatedMapBorel
import A4CHNamedIidProductSeries

/-! Rectangle inverse images of actual paired named functions. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem pair_prod_mem_eq (a b A C : bSet B) :
    (bSet.pair a b ∈ᴮ bSet.prod A C) = ((a ∈ᴮ A) ⊓ (b ∈ᴮ C)) :=
  le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
    (bSet.prod_mem inf_le_left inf_le_right)

private theorem equal_mem_on {D : B} {a b : bSet B} (E : bSet B) (h : D ≤ a =ᴮ b) :
    D ⊓ (a ∈ᴮ E) = D ⊓ (b ∈ᴮ E) :=
  le_antisymm (le_inf inf_le_left (bSet.mem_congr (inf_le_left.trans h) bSet.bv_refl inf_le_right))
    (le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans h)) bSet.bv_refl inf_le_right))

theorem namedPairedMap_preimage_rectangle {G : B} {S T U W f g : bSet B}
    (hf : G ≤ bSet.is_function S U f) (hg : G ≤ bSet.is_function T W g) (A C : bSet B) :
    G ≤ namedPreimage (namedPairedMap S T U W f g) (bSet.prod S T) (bSet.prod A C) =ᴮ
      bSet.prod (namedPreimage f S A) (namedPreimage g T C) := by
  let K := bSet.prod S T
  let h := namedPairedMap S T U W f g
  let P := namedPreimage h K (bSet.prod A C)
  let Q := bSet.prod (namedPreimage f S A) (namedPreimage g T C)
  apply namedEvent_eq_of_mem
  intro z
  change G ⊓ (z ∈ᴮ P) = G ⊓ (z ∈ᴮ Q)
  let D := G ⊓ (z ∈ᴮ K)
  have hD : D ≤ G := inf_le_left
  obtain ⟨a,ha,b,hb,hz⟩ := bSet.mem_prod_iff₂.mp (inf_le_right : D ≤ z ∈ᴮ K)
  obtain ⟨u,hu,hU⟩ := namedFunction_value_exists (hD.trans hf) ha
  obtain ⟨w,hw,hW⟩ := namedFunction_value_exists (hD.trans hg) hb
  have hF : D ≤ bSet.is_func h := (hD.trans (namedPairedMap_is_function hf hg)).trans (inf_le_left.trans inf_le_left)
  have hEval : D ≤ bSet.pair z (bSet.pair u w) ∈ᴮ h :=
    bSet.mem_congr (bSet.pair_congr (bSet.bv_symm hz) bSet.bv_refl) bSet.bv_refl
      (namedPairedMap_evaluates ha hb hu hw hU hW)
  have hPS : (z ∈ᴮ P) ≤ z ∈ᴮ K := (namedPreimage_mem h K (bSet.prod A C) z).le.trans inf_le_left
  have hQS : (z ∈ᴮ Q) ≤ z ∈ᴮ K := by
    obtain ⟨a,ha,b,hb,hz⟩ := bSet.mem_prod_iff₂.mp (le_rfl : (z ∈ᴮ Q) ≤ _)
    exact bSet.mem_congr (bSet.bv_symm hz) bSet.bv_refl
      (bSet.prod_mem ((ha.trans_eq (namedPreimage_mem f S A a)).trans inf_le_left)
        ((hb.trans_eq (namedPreimage_mem g T C b)).trans inf_le_left))
  have hLeft : D ⊓ (a ∈ᴮ namedPreimage f S A) = D ⊓ (u ∈ᴮ A) :=
    namedPreimage_value_on ((hD.trans hf).trans (inf_le_left.trans inf_le_left)) ha hU
  have hRight : D ⊓ (b ∈ᴮ namedPreimage g T C) = D ⊓ (w ∈ᴮ C) :=
    namedPreimage_value_on ((hD.trans hg).trans (inf_le_left.trans inf_le_left)) hb hW
  calc
    G ⊓ (z ∈ᴮ P) = D ⊓ (z ∈ᴮ P) := by rw [inf_assoc, inf_eq_right.mpr hPS]
    _ = D ⊓ (bSet.pair u w ∈ᴮ bSet.prod A C) := namedPreimage_value_on hF inf_le_right hEval
    _ = D ⊓ (bSet.pair a b ∈ᴮ Q) := by
      change D ⊓ (bSet.pair u w ∈ᴮ bSet.prod A C) =
        D ⊓ (bSet.pair a b ∈ᴮ bSet.prod (namedPreimage f S A) (namedPreimage g T C))
      rw [pair_prod_mem_eq,pair_prod_mem_eq]
      exact (inf_inf_distrib_left _ _ _).trans
        ((congrArg₂ (· ⊓ ·) hLeft.symm hRight.symm).trans (inf_inf_distrib_left _ _ _).symm)
    _ = D ⊓ (z ∈ᴮ Q) := (equal_mem_on Q hz).symm
    _ = G ⊓ (z ∈ᴮ Q) := by rw [inf_assoc, inf_eq_right.mpr hQS]

#print axioms namedPairedMap_preimage_rectangle

end A4CH