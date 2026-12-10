import A4CHNamedScoreSup
import A4CHNamedRectangleSections

/-! Bayes equality cells of a standard training/test experiment are
actual rectangles when each readout depends only on its own record. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B]

def namedFactorBayesCell (Z g : bSet B) (t : Θ → bSet B) (p : Θ → Θ → Bool) : bSet B :=
  namedFiniteBooleanCell Z (fun i : Θ × Θ => graphAgreementEvent Z g (t i.1) (t i.2))
    (fun i => p i.1 i.2)

theorem namedFactorBayesCell_sigma [Fintype Θ] {G : B} {Z σ g : bSet B}
    (t : Θ → bSet B) (p : Θ → Θ → Bool) (hσ : G ≤ sigmaFamilyValue Z σ)
    (h : ∀ i j, G ≤ graphAgreementEvent Z g (t i) (t j) ∈ᴮ σ) :
    G ≤ namedFactorBayesCell Z g t p ∈ᴮ σ :=
  namedFiniteBooleanCell_sigma _ _ hσ (fun i => h i.1 i.2)

private theorem agree_ctx {D : B} {Z Z' g g' a b z z' u v : bSet B}
    (hz : D ≤ z ∈ᴮ Z) (hz' : D ≤ z' ∈ᴮ Z')
    (hF : D ≤ bSet.is_func g) (hF' : D ≤ bSet.is_func g')
    (ha : D ≤ bSet.pair (bSet.pair a z) u ∈ᴮ g) (hb : D ≤ bSet.pair (bSet.pair b z) v ∈ᴮ g)
    (ha' : D ≤ bSet.pair (bSet.pair a z') u ∈ᴮ g') (hb' : D ≤ bSet.pair (bSet.pair b z') v ∈ᴮ g') :
    D ⊓ (z ∈ᴮ graphAgreementEvent Z g a b) = D ⊓ (z' ∈ᴮ graphAgreementEvent Z' g' a b) := by
  rw [graphAgreementEvent_mem,graphAgreementEvent_mem,← inf_assoc,← inf_assoc,inf_eq_left.mpr hz,inf_eq_left.mpr hz',
    graphAgreementValue_lookup_eq g a b z u v hF ha hb,graphAgreementValue_lookup_eq g' a b z' u v hF' ha' hb']

private theorem restrict_bit {D a b : B} (h : D ⊓ a = D ⊓ b) (v : Bool) :
    D ⊓ (if v then a else aᶜ) = D ⊓ (if v then b else bᶜ) := by
  cases v
  · change D ⊓ aᶜ = D ⊓ bᶜ
    have he (x : B) : D ⊓ (D ⊓ x)ᶜ = D ⊓ xᶜ := by
      rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
    rw [← he a,← he b,h]
  · exact h

variable {G : B} {S X obs lab ot lt : bSet B}

set_option maxHeartbeats 1600000 in
/-- The literal finite Bayes equality event equals the product of its
training and test equality cells, on the actual named record carriers. -/
theorem namedBayesPattern_eq_rectangle (t : Θ → bSet B) (p : BayesPattern Θ)
    (hO : G ≤ bSet.is_func obs) (hL : G ≤ bSet.is_func lab)
    (ho : G ≤ bSet.is_func ot) (hl : G ≤ bSet.is_func lt)
    (hRead : ∀ s x : bSet B, ∃ a y : Θ → bSet B, ∀ i,
      let D := (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
      D ≤ (bSet.pair (bSet.pair (t i) (bSet.pair s x)) (a i) ∈ᴮ obs) ⊓
        (bSet.pair (bSet.pair (t i) s) (a i) ∈ᴮ ot) ⊓
        (bSet.pair (bSet.pair (t i) (bSet.pair s x)) (y i) ∈ᴮ lab) ⊓
        (bSet.pair (bSet.pair (t i) x) (y i) ∈ᴮ lt)) :
    G ≤ namedBayesPattern (bSet.prod S X) obs lab t p =ᴮ
      bSet.prod (namedFactorBayesCell S ot t p.1) (namedFactorBayesCell X lt t p.2) := by
  let Z := bSet.prod S X
  let P := namedBayesPattern Z obs lab t p
  let A := namedFactorBayesCell S ot t p.1
  let C := namedFactorBayesCell X lt t p.2
  have hPair (s x : bSet B) :
      let D := (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
      D ⊓ (bSet.pair s x ∈ᴮ P) = D ⊓ ((s ∈ᴮ A) ⊓ (x ∈ᴮ C)) := by
    let D := (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
    let z := bSet.pair s x
    have hD : D ≤ G := inf_le_left.trans inf_le_left
    have hs : D ≤ s ∈ᴮ S := inf_le_left.trans inf_le_right
    have hx : D ≤ x ∈ᴮ X := inf_le_right
    have hz : D ≤ z ∈ᴮ Z := bSet.prod_mem hs hx
    obtain ⟨a,y,hReadAt⟩ := hRead s x
    let E (ij : Bool × Θ × Θ) := graphAgreementEvent Z (if ij.1 then obs else lab) (t ij.2.1) (t ij.2.2)
    let F (ij : Bool × Θ × Θ) := if ij.1 then (s ∈ᴮ graphAgreementEvent S ot (t ij.2.1) (t ij.2.2))
      else (x ∈ᴮ graphAgreementEvent X lt (t ij.2.1) (t ij.2.2))
    let b (ij : Bool × Θ × Θ) := if ij.1 then p.1 ij.2.1 ij.2.2 else p.2 ij.2.1 ij.2.2
    have hMem (ij : Bool × Θ × Θ) : D ⊓ (z ∈ᴮ E ij) = D ⊓ F ij := by
      rcases ij with ⟨flag,i,j⟩
      cases flag
      · exact agree_ctx hz hx (hD.trans hL) (hD.trans hl)
          ((hReadAt i).trans (inf_le_left.trans inf_le_right)) ((hReadAt j).trans (inf_le_left.trans inf_le_right))
          ((hReadAt i).trans inf_le_right) ((hReadAt j).trans inf_le_right)
      · exact agree_ctx hz hs (hD.trans hO) (hD.trans ho)
          ((hReadAt i).trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
          ((hReadAt j).trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
          ((hReadAt i).trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
          ((hReadAt j).trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    change D ⊓ (z ∈ᴮ namedFiniteBooleanCell Z E b) = D ⊓
      ((s ∈ᴮ namedFactorBayesCell S ot t p.1) ⊓ (x ∈ᴮ namedFactorBayesCell X lt t p.2))
    rw [namedFiniteBooleanCell_mem,← inf_assoc,inf_eq_left.mpr hz,
      inf_iInf_of_local_eq (fun ij => restrict_bit (hMem ij) (b ij))]
    unfold namedFactorBayesCell
    rw [namedFiniteBooleanCell_mem,namedFiniteBooleanCell_mem]
    apply le_antisymm
    · refine le_inf inf_le_left (le_inf (le_inf (inf_le_left.trans hs) ?_) (le_inf (inf_le_left.trans hx) ?_))
      · exact le_iInf fun i => inf_le_right.trans
          (iInf_le (fun ij => if b ij then F ij else (F ij)ᶜ) (true,i))
      · exact le_iInf fun i => inf_le_right.trans
          (iInf_le (fun ij => if b ij then F ij else (F ij)ᶜ) (false,i))
    · apply le_inf inf_le_left
      apply le_iInf
      rintro ⟨flag,i,j⟩
      cases flag
      · exact inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ (i,j))))
      · exact inf_le_right.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ (i,j))))
  have hP : G ≤ P ⊆ᴮ Z := bSet.subset.mk_subset
  have hA : G ≤ A ⊆ᴮ S := bSet.subset.mk_subset
  have hC : G ≤ C ⊆ᴮ X := bSet.subset.mk_subset
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro z
    let D := G ⊓ (z ∈ᴮ P)
    have hz : D ≤ z ∈ᴮ Z := bSet.mem_of_mem_subset (inf_le_left.trans hP) inf_le_right
    obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp hz
    have hZ : D ≤ (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X) := le_inf (le_inf inf_le_left hs) hx
    have hp : D ≤ bSet.pair s x ∈ᴮ P := bSet.mem_congr he bSet.bv_refl inf_le_right
    have hp' := ((le_inf hZ hp).trans_eq (hPair s x)).trans inf_le_right
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (bSet.prod_mem (hp'.trans inf_le_left) (hp'.trans inf_le_right))
  · apply namedEvent_subset_of_mem
    intro z
    let D := G ⊓ (z ∈ᴮ bSet.prod A C)
    obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp (show D ≤ z ∈ᴮ bSet.prod A C from inf_le_right)
    have hZ : D ≤ (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X) := le_inf
      (le_inf inf_le_left (bSet.mem_of_mem_subset (inf_le_left.trans hA) hs))
      (bSet.mem_of_mem_subset (inf_le_left.trans hC) hx)
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
      (((le_inf hZ (le_inf hs hx)).trans_eq (hPair s x).symm).trans inf_le_right)

#print axioms namedBayesPattern_eq_rectangle

end A4CH
