import A4NamedDecoderImageSections
import A4CHNamedProbabilityGraphRepresentation

/-! A native generating family lifts all measurable sections into the
given named sigma algebra. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4CH A4Borel Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4Probability
namespace NamedNativePoints

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

variable {I X : Type} [MeasurableSpace X] [MeasurableEq X]

private def sectionGenerators (basis : Set (Set X)) : Set (Set (Sample I × X)) :=
  range (fun A : {A : Set (Sample I) // MeasurableSet A} => Prod.fst ⁻¹' A.val) ∪
    (Set.preimage Prod.snd '' basis)

omit [MeasurableEq X] in
private theorem sectionGenerators_eq (basis : Set (Set X))
    (hgen : MeasurableSpace.generateFrom basis = (inferInstance : MeasurableSpace X)) :
    MeasurableSpace.generateFrom (sectionGenerators (I := I) basis) =
      (inferInstance : MeasurableSpace (Sample I × X)) := by
  let M := MeasurableSpace.generateFrom (sectionGenerators (I := I) basis)
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ (⟨A,rfl⟩ | ⟨C,hC,rfl⟩)
    · exact A.property.preimage measurable_fst
    · exact ((congrArg (fun m => @MeasurableSet _ m C) hgen).mp
        (MeasurableSpace.measurableSet_generateFrom hC)).preimage measurable_snd
  · change (inferInstance : MeasurableSpace (Sample I)).comap Prod.fst ⊔
      (inferInstance : MeasurableSpace X).comap Prod.snd ≤ M
    apply sup_le
    · have hf : @Measurable (Sample I × X) (Sample I) M _ Prod.fst := by
        intro A hA
        exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨⟨A,hA⟩,rfl⟩)
      exact measurable_iff_comap_le.mp hf
    · rw [← hgen,MeasurableSpace.comap_generateFrom]
      apply MeasurableSpace.generateFrom_le
      intro A hA
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr hA)

private theorem event_gate (P : NamedNativePoints I X) (σ : Name I)
    (hσ : (⊤ : B I) ≤ sigmaFamilyValue P.carrier σ) (A : Set (Sample I)) (hA : MeasurableSet A) :
    (⊤ : B I) ≤ P.event ⟨Prod.fst ⁻¹' A,hA.preimage measurable_fst⟩ ∈ᴮ σ := by
  let E : DecoderImageSectionData I X := ⟨Prod.fst ⁻¹' A,hA.preimage measurable_fst⟩
  let N := P.event E
  let Γ := (ofSet A hA : B I)
  have hFull : Γ ≤ N =ᴮ P.carrier := by
    apply P.event_eq_of_readings (le_top.trans (P.event_subset E)) bSet.subset_self
    intro f
    rw [P.event_mem,top_le_iff.mp (P.typed f),inf_top_eq]
    change Γ ⊓ Γ = Γ
    exact le_antisymm inf_le_left (le_inf le_rfl le_rfl)
  have hEmpty : Γᶜ ≤ N =ᴮ (∅ : Name I) := by
    apply P.event_eq_of_readings (le_top.trans (P.event_subset E)) bSet.empty_subset
    intro f
    rw [P.event_mem,show (P.point f ∈ᴮ (∅ : Name I)) = (⊥ : B I) from
      le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le]
    change Γᶜ ⊓ Γ = Γᶜ ⊓ ⊥
    rw [compl_inf_eq_bot,inf_bot_eq]
  refine (sup_compl_eq_top (x := Γ)).ge.trans (sup_le ?_ ?_)
  · exact bSet.mem_congr (bSet.bv_symm hFull) bSet.bv_refl (le_top.trans (sigmaFamilyValue_ambient hσ))
  · exact bSet.mem_congr (bSet.bv_symm hEmpty) bSet.bv_refl
      (le_top.trans (hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))

theorem event_compl (P : NamedNativePoints I X) (E : DecoderImageSectionData I X) :
    (⊤ : B I) ≤ P.event ⟨E.valᶜ,E.property.compl⟩ =ᴮ
      namedRelativeComplement P.carrier (P.event E) := by
  apply P.event_eq_of_readings (P.event_subset _) ?_
  · intro f
    rw [top_inf_eq,top_inf_eq,P.event_mem,namedRelativeComplement_mem,
      top_le_iff.mp (P.typed f),top_inf_eq,P.event_mem]
    unfold sectionTest
    rw [← ofSet_compl]
    rfl
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    exact inf_le_right.trans inf_le_left

theorem event_union (P : NamedNativePoints I X) (E : ℕ → DecoderImageSectionData I X) :
    (⊤ : B I) ≤ P.event ⟨⋃ n, (E n).val,MeasurableSet.iUnion fun n => (E n).property⟩ =ᴮ
      namedIndexedUnion (fun n => P.event (E n)) := by
  apply P.event_eq_of_readings (P.event_subset _) ?_
  · intro f
    rw [top_inf_eq,top_inf_eq,P.event_mem,namedIndexedUnion_mem]
    simp only [P.event_mem]
    unfold sectionTest
    rw [← ofSet_iUnion]
    exact ofSet_congr (preimage_iUnion) _ _
  · apply namedEvent_subset_of_mem
    intro z
    rw [top_inf_eq,namedIndexedUnion_mem]
    exact iSup_le (fun n => bSet.mem_of_mem_subset (le_top.trans (P.event_subset (E n))) le_rfl)

theorem event_empty (P : NamedNativePoints I X) :
    (⊤ : B I) ≤ P.event ⟨∅,MeasurableSet.empty⟩ =ᴮ (∅ : Name I) := by
  apply P.event_eq_of_readings (P.event_subset _) bSet.empty_subset
  intro f
  rw [top_inf_eq,top_inf_eq,P.event_mem]
  exact (ofSet_congr (preimage_empty) _ MeasurableSet.empty).trans
    (ofSet_empty.trans (le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le).symm)

set_option maxHeartbeats 1400000 in
/-- All jointly measurable native sections are named measurable once
the same has been verified for a generating family of native tests. -/
theorem event_mem_of_nativeBasis (P : NamedNativePoints I X) (σ : Name I) (basis : Set (Set X))
    (hσ : (⊤ : B I) ≤ sigmaFamilyValue P.carrier σ)
    (hgen : MeasurableSpace.generateFrom basis = (inferInstance : MeasurableSpace X))
    (htest : ∀ (S : Set X), S ∈ basis → ∀ hS : MeasurableSet S,
      (⊤ : B I) ≤ P.event ⟨Prod.snd ⁻¹' S,hS.preimage measurable_snd⟩ ∈ᴮ σ)
    (E : DecoderImageSectionData I X) :
    (⊤ : B I) ≤ P.event E ∈ᴮ σ := by
  have he := sectionGenerators_eq (I := I) basis hgen
  have hLift (U : Set (Sample I × X))
      (hU : MeasurableSet[MeasurableSpace.generateFrom (sectionGenerators basis)] U) :
      MeasurableSet U := (congrArg (fun m => @MeasurableSet _ m U) he).mp hU
  have hAll (U : Set (Sample I × X)) (hU : MeasurableSpace.GenerateMeasurable (sectionGenerators basis) U) :
      (⊤ : B I) ≤ P.event ⟨U,hLift U hU⟩ ∈ᴮ σ := by
    induction hU with
    | basic U h =>
      rcases h with (⟨A,rfl⟩ | ⟨S,hS,rfl⟩)
      · exact event_gate P σ hσ A.val A.property
      · exact htest S hS ((congrArg (fun m => @MeasurableSet _ m S) hgen).mp
          (MeasurableSpace.measurableSet_generateFrom hS))
    | empty =>
      exact bSet.mem_congr (bSet.bv_symm (P.event_empty)) bSet.bv_refl
        (hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    | compl U h hU =>
      exact bSet.mem_congr (bSet.bv_symm (P.event_compl ⟨U,hLift U h⟩)) bSet.bv_refl
        (namedRelativeComplement_sigma hσ hU)
    | iUnion F h hF =>
      let E' (n : ℕ) : DecoderImageSectionData I X := ⟨F n,hLift _ (h n)⟩
      exact bSet.mem_congr (bSet.bv_symm (P.event_union E')) bSet.bv_refl
        (namedIndexedUnion_sigma (fun n => P.event (E' n)) hσ hF)
  exact hAll E.val ((congrArg (fun m => @MeasurableSet _ m E.val) he).mpr E.property)

#print axioms event_mem_of_nativeBasis

end NamedNativePoints
end A4Probability

