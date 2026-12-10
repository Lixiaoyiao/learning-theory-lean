import A4CHNamedBayesPatterns
import A4CHNamedHahnPartitions
import A4CHNamedScoreSup

/-! Equality events for measurable named readouts into a countably
separated label space. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedGraphPreimage (Z g t U : bSet B) : bSet B :=
  bSet.subset.mk (u := Z) (fun i => ⨆ y : bSet B, (y ∈ᴮ U) ⊓
    (bSet.pair (bSet.pair t (Z.func i)) y ∈ᴮ g))

theorem namedGraphPreimage_mem (Z g t U z : bSet B) :
    (z ∈ᴮ namedGraphPreimage Z g t U) = (z ∈ᴮ Z) ⊓
      (⨆ y : bSet B, (y ∈ᴮ U) ⊓ (bSet.pair (bSet.pair t z) y ∈ᴮ g)) := by
  unfold namedGraphPreimage
  refine comprehension_mem_value Z (fun x => ⨆ y : bSet B, (y ∈ᴮ U) ⊓ (bSet.pair (bSet.pair t x) y ∈ᴮ g)) ?_ z
  exact bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const (fun x w =>
    bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl inf_le_left) bSet.bv_refl)
      bSet.bv_refl inf_le_right))

theorem namedGraphPreimage_lookup_on {G : B} (Z g t U z y : bSet B)
    (hs : G ≤ z ∈ᴮ Z) (hFun : G ≤ bSet.is_func g)
    (h : G ≤ bSet.pair (bSet.pair t z) y ∈ᴮ g) :
    G ⊓ (z ∈ᴮ namedGraphPreimage Z g t U) = G ⊓ (y ∈ᴮ U) := by
  rw [namedGraphPreimage_mem,← inf_assoc,inf_eq_left.mpr hs,inf_iSup_eq']
  apply le_antisymm
  · apply iSup_le
    intro w
    exact le_inf inf_le_left (bSet.mem_congr
      (bSet.eq_of_is_func_of_eq (inf_le_left.trans hFun) bSet.bv_refl
        (inf_le_right.trans inf_le_right) (inf_le_left.trans h))
      bSet.bv_refl (inf_le_right.trans inf_le_left))
  · exact le_iSup_of_le y (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans h)))

private def agreeMembership (Z U V : bSet B) : bSet B :=
  namedRelativeComplement Z
    (namedUnion₂ (namedRelativeInter Z U (namedRelativeComplement Z V))
      (namedRelativeInter Z V (namedRelativeComplement Z U)))

private theorem agreeMembership_sigma {G : B} {Z σ U V : bSet B}
    (hσ : G ≤ sigmaFamilyValue Z σ) (hU : G ≤ U ∈ᴮ σ) (hV : G ≤ V ∈ᴮ σ) :
    G ≤ agreeMembership Z U V ∈ᴮ σ :=
  namedRelativeComplement_sigma hσ (namedUnion₂_sigma hσ
    (namedRelativeInter_sigma hσ hU (namedRelativeComplement_sigma hσ hV))
    (namedRelativeInter_sigma hσ hV (namedRelativeComplement_sigma hσ hU)))

private theorem agreeMembership_mem (Z U V z : bSet B) :
    (z ∈ᴮ agreeMembership Z U V) = (z ∈ᴮ Z) ⊓ biimp (z ∈ᴮ U) (z ∈ᴮ V) := by
  simp only [agreeMembership,namedRelativeComplement_mem,namedUnion₂_mem,namedRelativeInter_mem]
  let q := z ∈ᴮ Z
  let a := z ∈ᴮ U
  let b := z ∈ᴮ V
  change q ⊓ ((q ⊓ (a ⊓ (q ⊓ bᶜ))) ⊔ (q ⊓ (b ⊓ (q ⊓ aᶜ))))ᶜ = q ⊓ biimp a b
  have h (x y : B) : q ⊓ (x ⊓ (q ⊓ y)) = q ⊓ (x ⊓ y) := by
    rw [inf_left_comm x q,inf_left_idem]
  rw [h,h,← inf_sup_left,compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq,compl_sup,compl_inf,compl_inf,
    compl_compl,compl_compl]
  rfl

private theorem ctx_biimp_eq' {G a b c d : B} (h₁ : G ⊓ a = G ⊓ c) (h₂ : G ⊓ b = G ⊓ d) :
    G ⊓ biimp a b = G ⊓ biimp c d := by
  have restrictImp (x y : B) : G ⊓ ((G ⊓ x) ⟹ (G ⊓ y)) = G ⊓ (x ⟹ y) := by
    rw [imp,imp,compl_inf,sup_assoc,inf_sup_left,inf_compl_eq_bot,bot_sup_eq,inf_sup_left,
      inf_left_idem,← inf_sup_left]
  have restrictInf (x y : B) : G ⊓ (x ⊓ y) = (G ⊓ x) ⊓ (G ⊓ y) := by
    exact le_antisymm (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (le_inf inf_le_left (inf_le_right.trans inf_le_right)))
      (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
  have hRest (x y : B) : G ⊓ biimp (G ⊓ x) (G ⊓ y) = G ⊓ biimp x y := by
    unfold biimp
    rw [restrictInf _ _,restrictInf _ _,restrictImp,restrictImp]
  rw [← hRest a b, h₁,h₂,hRest]

/-- The equal-readout event is measurable when the chosen countably
many separating tests have measurable inverse images. -/
theorem graphAgreementEvent_measurable_of_countable_tests {G : B} {Z σ g a b : bSet B}
    (C : ℕ → bSet B) (hσ : G ≤ sigmaFamilyValue Z σ) (hf : G ≤ bSet.is_func g)
    (hA : ∀ n, G ≤ namedGraphPreimage Z g a (C n) ∈ᴮ σ)
    (hB : ∀ n, G ≤ namedGraphPreimage Z g b (C n) ∈ᴮ σ)
    (hRead : ∀ z, ∃ y w : bSet B,
      (G ⊓ (z ∈ᴮ Z) ≤ bSet.pair (bSet.pair a z) y ∈ᴮ g) ∧
      (G ⊓ (z ∈ᴮ Z) ≤ bSet.pair (bSet.pair b z) w ∈ᴮ g) ∧
      (G ⊓ (z ∈ᴮ Z) ⊓ (⨅ n, biimp (y ∈ᴮ C n) (w ∈ᴮ C n)) ≤ y =ᴮ w)) :
    G ≤ graphAgreementEvent Z g a b ∈ᴮ σ := by
  let E (n : ℕ) := agreeMembership Z (namedGraphPreimage Z g a (C n)) (namedGraphPreimage Z g b (C n))
  have hMeas := namedHahnIntersection_sigma E hσ (fun n => agreeMembership_sigma hσ (hA n) (hB n))
  refine bSet.mem_congr ?_ bSet.bv_refl hMeas
  apply namedEvent_eq_of_mem
  intro z
  obtain ⟨y,w,hy,hw,hSep⟩ := hRead z
  let D := G ⊓ (z ∈ᴮ Z)
  rw [namedHahnIntersection_mem,graphAgreementEvent_mem,← inf_assoc,← inf_assoc]
  change D ⊓ (⨅ n, z ∈ᴮ E n) = D ⊓ graphAgreementValue g a b z
  rw [graphAgreementValue_lookup_eq g a b z y w (inf_le_left.trans hf) hy hw]
  have hAt (n : ℕ) : D ⊓ (z ∈ᴮ E n) = D ⊓ biimp (y ∈ᴮ C n) (w ∈ᴮ C n) := by
    dsimp only [E]
    rw [agreeMembership_mem,← inf_assoc,inf_eq_left.mpr (show D ≤ z ∈ᴮ Z from inf_le_right)]
    exact ctx_biimp_eq' (namedGraphPreimage_lookup_on Z g a (C n) z y inf_le_right (inf_le_left.trans hf) hy)
      (namedGraphPreimage_lookup_on Z g b (C n) z w inf_le_right (inf_le_left.trans hf) hw)
  rw [inf_iInf_of_local_eq hAt]
  apply le_antisymm (le_inf inf_le_left hSep)
  apply le_inf inf_le_left
  apply le_iInf
  intro n
  exact le_inf (deduction.mp (bSet.mem_congr (inf_le_left.trans inf_le_right) bSet.bv_refl inf_le_right))
    (deduction.mp (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans inf_le_right)) bSet.bv_refl inf_le_right))

#print axioms graphAgreementEvent_measurable_of_countable_tests

end A4CH
