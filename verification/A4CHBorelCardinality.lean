import A4CHDerivationExhaustion
import A4CHConceptEnumeration
import Mathlib.SetTheory.Cardinal.Order

/-! Choose codes inside the Boolean model. A ground well-order refines
overlapping presentations of one internal set to disjoint conditions;
this makes the selected-code graph an actual internal injection. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def earlierEqual (S : bSet B) (i : S.type) : B :=
  ⨆ j : { j : S.type // WellOrderingRel j i },
    S.bval j.val ⊓ (S.func i =ᴮ S.func j.val)

private def firstPresentation (S : bSet B) (i : S.type) : B :=
  S.bval i ⊓ (earlierEqual S i)ᶜ

private theorem firstPresentation_disjoint (S : bSet B) {i j : S.type}
    (hij : i ≠ j) : (firstPresentation S i ⊓ firstPresentation S j) ⊓
      (S.func i =ᴮ S.func j) ≤ ⊥ := by
  have hOne (i j : S.type) (hr : WellOrderingRel i j) :
      (firstPresentation S i ⊓ firstPresentation S j) ⊓ (S.func i =ᴮ S.func j) ≤ ⊥ := by
    have he : (firstPresentation S i ⊓ firstPresentation S j) ⊓ (S.func i =ᴮ S.func j) ≤ earlierEqual S j :=
      le_iSup_of_le ⟨i,hr⟩ (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) (bSet.bv_symm inf_le_right))
    exact ((le_inf he (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans_eq inf_compl_eq_bot)
  rcases trichotomous_of WellOrderingRel i j with h | h | h
  · exact hOne i j h
  · exact (hij h).elim
  · exact (le_inf (le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_left))
      (bSet.bv_symm inf_le_right)).trans (hOne j i h)

private theorem firstPresentation_cover (S : bSet B) (a : bSet B) :
    (a ∈ᴮ S) ≤ ⨆ i : S.type, firstPresentation S i ⊓ (a =ᴮ S.func i) := by
  rw [bSet.mem_unfold]
  apply iSup_le
  intro i
  induction i using WellOrderingRel.isWellOrder.wf.induction with
  | h i ih =>
    let V := S.bval i ⊓ (a =ᴮ S.func i)
    have hv : V = (V ⊓ (earlierEqual S i)ᶜ) ⊔ (V ⊓ earlierEqual S i) := by
      rw [← inf_sup_left,compl_sup_eq_top,inf_top_eq]
    change V ≤ _
    rw [hv]
    apply sup_le
    · exact le_iSup_of_le i (by simpa only [V,firstPresentation,inf_right_comm] using (le_rfl : V ⊓ (earlierEqual S i)ᶜ ≤ _))
    · unfold earlierEqual
      rw [inf_iSup_eq']
      apply iSup_le
      intro j
      exact (le_inf (inf_le_right.trans inf_le_left)
        (bSet.bv_trans (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))).trans (ih j.val j.property)

private def firstChoiceGraph (S : bSet B) (F : S.type → bSet B) : bSet B :=
  bSet.mk S.type (fun i => bSet.pair (S.func i) (F i)) (firstPresentation S)

private theorem firstChoiceGraph_mem (S : bSet B) (F : S.type → bSet B) (a b : bSet B) :
    (bSet.pair a b ∈ᴮ firstChoiceGraph S F) =
      ⨆ i : S.type, firstPresentation S i ⊓ (bSet.pair a b =ᴮ bSet.pair (S.func i) (F i)) := by
  rw [bSet.mem_unfold]
  rfl

private theorem firstChoiceGraph_function {Γ : B} (S T : bSet B) (F : S.type → bSet B)
    (hT : ∀ i, Γ ⊓ S.bval i ≤ F i ∈ᴮ T) : Γ ≤ bSet.is_func' S T (firstChoiceGraph S F) := by
  apply le_inf
  · apply le_iInf
    intro a
    apply le_iInf
    intro a₂
    apply le_iInf
    intro b
    apply le_iInf
    intro b₂
    rw [← deduction,← deduction,firstChoiceGraph_mem,firstChoiceGraph_mem]
    simp only [inf_iSup_eq',iSup_inf_eq']
    apply iSup_le
    intro j
    apply iSup_le
    intro i
    let L := firstPresentation S i ⊓ (bSet.pair a b =ᴮ bSet.pair (S.func i) (F i))
    let R := firstPresentation S j ⊓ (bSet.pair a₂ b₂ =ᴮ bSet.pair (S.func j) (F j))
    let Δ := (Γ ⊓ (L ⊓ R)) ⊓ (a =ᴮ a₂)
    change Δ ≤ b =ᴮ b₂
    have heq (a b : bSet B) (i : S.type) :
        firstPresentation S i ⊓ (bSet.pair a b =ᴮ bSet.pair (S.func i) (F i)) ≤
          (a =ᴮ S.func i) ⊓ (b =ᴮ F i) :=
      (bSet.pair_eq_pair_iff.mp inf_le_right).elim le_inf
    have hi₁ := (heq a b i).trans inf_le_left
    have hi₂ := (heq a b i).trans inf_le_right
    have hj₁ := (heq a₂ b₂ j).trans inf_le_left
    have hj₂ := (heq a₂ b₂ j).trans inf_le_right
    by_cases h : i = j
    · subst j
      exact bSet.bv_trans (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans hi₂)))
        (bSet.bv_symm (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans hj₂))))
    · have hp : Δ ≤ S.func i =ᴮ S.func j := bSet.bv_trans (bSet.bv_symm (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans hi₁))))
        (bSet.bv_trans inf_le_right (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans hj₁))))
      exact ((le_inf (inf_le_left.trans (inf_le_right.trans (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_left)))) hp).trans (firstPresentation_disjoint S h)).trans bot_le
  · apply le_iInf
    intro a
    rw [← deduction]
    refine (le_inf inf_le_left (inf_le_right.trans (firstPresentation_cover S a))).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le (F i)
    refine le_inf ((le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans (hT i)) ?_
    rw [firstChoiceGraph_mem]
    exact le_iSup_of_le i (le_inf (inf_le_right.trans inf_le_left)
      (bSet.pair_congr (inf_le_right.trans inf_le_right) bSet.bv_refl))

private theorem firstChoiceGraph_injective {Γ : B} (S : bSet B) (F : S.type → bSet B)
    (hinj : ∀ i j, ((Γ ⊓ S.bval i) ⊓ S.bval j) ⊓ (F i =ᴮ F j) ≤ S.func i =ᴮ S.func j) :
    Γ ≤ bSet.is_inj (firstChoiceGraph S F) := by
  apply le_iInf
  intro a
  apply le_iInf
  intro a₂
  apply le_iInf
  intro b
  apply le_iInf
  intro b₂
  rw [← deduction,firstChoiceGraph_mem,firstChoiceGraph_mem]
  simp only [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro j
  apply iSup_le
  intro i
  let L := firstPresentation S i ⊓ (bSet.pair a b =ᴮ bSet.pair (S.func i) (F i))
  let R := firstPresentation S j ⊓ (bSet.pair a₂ b₂ =ᴮ bSet.pair (S.func j) (F j))
  let Δ := Γ ⊓ ((L ⊓ R) ⊓ (b =ᴮ b₂))
  change Δ ≤ a =ᴮ a₂
  have heq (a b : bSet B) (i : S.type) :
      firstPresentation S i ⊓ (bSet.pair a b =ᴮ bSet.pair (S.func i) (F i)) ≤
        (a =ᴮ S.func i) ⊓ (b =ᴮ F i) :=
    (bSet.pair_eq_pair_iff.mp inf_le_right).elim le_inf
  have hi₁ := (heq a b i).trans inf_le_left
  have hi₂ := (heq a b i).trans inf_le_right
  have hj₁ := (heq a₂ b₂ j).trans inf_le_left
  have hj₂ := (heq a₂ b₂ j).trans inf_le_right
  have he : Δ ≤ F i =ᴮ F j := bSet.bv_trans (bSet.bv_symm (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans hi₂))))
    (bSet.bv_trans (inf_le_right.trans inf_le_right) (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans hj₂))))
  have h := (le_inf (le_inf (le_inf inf_le_left
    (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))))
    (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))))) he).trans (hinj i j)
  exact bSet.bv_trans (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans hi₁)))
    (bSet.bv_trans h (bSet.bv_symm (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans hj₁)))))

/-- A countably generated internal Borel algebra injects into the model's
binary reals. The same actual real cannot evaluate to two distinct sets. -/
theorem generatedBorel_injects_reals {Γ : B} {X G generators : bSet B}
    (hFunc : Γ ≤ bSet.is_func generators)
    (hG : Γ ≤ G ⊆ᴮ bSet.bv_powerset X)
    (hIndex : Γ ≤ ⨅ S : bSet B, (S ∈ᴮ G) ⟹
      ⨆ i : bSet B, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i S ∈ᴮ generators)) :
    Γ ≤ bSet.injects_into (generatedBorelName X G) binaryReals := by
  let S := generatedBorelName X G
  have codes (i : S.type) : ∃ c : bSet B, Γ ⊓ S.bval i ≤ codedDerivationValue X generators c (S.func i) := by
    have h := generatedBorel_hasDerivationCode (inf_le_left.trans hFunc) (inf_le_left.trans hG)
      (inf_le_left.trans hIndex) (inf_le_right.trans (bSet.mem_mk' S i))
    exact bSet.exists_convert h (codedDerivationValue_code_ext X generators (S.func i))
  choose F hF using codes
  apply le_iSup_of_le (firstChoiceGraph S F)
  apply le_inf
  · exact firstChoiceGraph_function S binaryReals F (fun i => (hF i).trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  · apply firstChoiceGraph_injective S F
    intro i j
    apply codedDerivationValue_functional
    · exact (inf_le_left.trans inf_le_left).trans (hF i)
    · have hJ : ((Γ ⊓ S.bval i) ⊓ S.bval j) ⊓ (F i =ᴮ F j) ≤
          codedDerivationValue X generators (F j) (S.func j) :=
        (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
          (inf_le_left.trans inf_le_right)).trans (hF j)
      exact (le_inf (bSet.bv_symm inf_le_right) hJ).trans
        (codedDerivationValue_code_ext X generators (S.func j) (F j) (F i))

/-- An internal sequence whose image is the generator family supplies
the hypotheses of the real coding theorem directly. -/
theorem imageGeneratedBorel_injects_reals {Γ : B} {X generators : bSet B}
    (hFunc : Γ ≤ bSet.is_func generators) :
    Γ ≤ bSet.injects_into
      (generatedBorelName X (bSet.image bSet.omega (bSet.bv_powerset X) generators)) binaryReals := by
  apply generatedBorel_injects_reals hFunc
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro A
    rw [← deduction]
    exact (bSet.mem_image_iff.mp inf_le_right).1
  · apply le_iInf
    intro A
    rw [← deduction]
    exact (bSet.mem_image_iff.mp inf_le_right).2

open collapse_algebra in
/-- The actual collapse model enumerates all measurable binary-labelled
concepts on any internally countably generated source. -/
theorem collapse_enumerates_countablyGeneratedBorelConcepts {Γ : 𝔹_collapse} {X generators : bSet 𝔹_collapse}
    (hFunc : Γ ≤ bSet.is_func generators)
    (hNonempty : Γ ≤ bSet.exists_mem (namedBorelConcepts X binaryReals
      (bSet.image bSet.omega (bSet.bv_powerset X) generators) namedCoordinateGenerators)) :
    Γ ≤ bSet.surjects_onto omegaOne (namedBorelConcepts X binaryReals
      (bSet.image bSet.omega (bSet.bv_powerset X) generators) namedCoordinateGenerators) :=
  collapse_enumerates_namedBorelConcepts (imageGeneratedBorel_injects_reals hFunc) hNonempty

#print axioms collapse_enumerates_countablyGeneratedBorelConcepts
#print axioms generatedBorel_injects_reals
#print axioms imageGeneratedBorel_injects_reals

end A4CH


