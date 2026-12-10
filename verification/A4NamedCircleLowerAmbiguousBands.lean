import A4NamedCircleLowerAdmissibleBand

/-! One pair of admissible bands covers every possible position of the
ambiguous sample off the two targetwise null exceptions. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open A4RationalCovers A4SectionRisk MeasureTheory Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev zeroName (I : Type) : Name I := namedCircleParam (fun _ : Sample I => 0) measurable_const

/-- The actual admissible low-success bands for an ambiguous target pair
cover the one-circle observation at every site. The two completion
exceptions and the two bands are chosen before the ordinary site's index. -/
theorem markedCircleAdmissible_ambiguous_band_union {I : Type} (T rule : Name I) (n : ℕ)
    (f g : Sample I → G) (hf : Measurable f) (hg : Measurable g) {Γ : B I}
    (hSub : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (hSmall : Γ ≤ namedCircleParam f hf ∈ᴮ T)
    (hRule : Γ ≤ (markedCircleRiskNames T n).admissible rule) :
    let d := markedCircleRiskNames T n
    let t := tagged 0 (namedCircleParam f hf)
    let u := tagged 1 (namedCircleParam g hg)
    ∃ Nt Ut Nu Uu : Name I,
      (Γ ≤ Nt ∈ᴮ d.trainNull) ∧ (Γ ≤ Nu ∈ᴮ d.trainNull) ∧
      (Γ ≤ Ut ∈ᴮ d.trainComplete) ∧ (Γ ≤ Uu ∈ᴮ d.trainComplete) ∧
      (∀ s : Name I, Γ ⊓ (s ∈ᴮ Ut) = Γ ⊓ markedCircleSectionBelow T n rule t s (7/8)) ∧
      (∀ s : Name I, Γ ⊓ (s ∈ᴮ Uu) = Γ ⊓ markedCircleSectionBelow T n rule u s (7/8)) ∧
      ∀ j : Fin n,
        let s := circleTupleName n (oneOrdinarySample j (namedCircleParam (fun ω => f ω-g ω) (hf.sub hg)))
        Γ ⊓ (s ∈ᴮ Nt)ᶜ ⊓ (s ∈ᴮ Nu)ᶜ ≤ (s ∈ᴮ Ut) ⊔ (s ∈ᴮ Uu) := by
  let d := markedCircleRiskNames T n
  let t := tagged 0 (namedCircleParam f hf)
  let u := tagged 1 (namedCircleParam g hg)
  have ht : Γ ≤ t ∈ᴮ d.targets := constantTarget_mem T _ hSmall
  have hu : Γ ≤ u ∈ᴮ d.targets :=
    translationTarget_mem T _ (le_top.trans (namedCircleParam_mem g hg))
  obtain ⟨Nt,Ut,hNt,hUt,hBT,hT⟩ :=
    markedCircleAdmissible_marker_failure_in_sublevel T n rule t hRule ht
  obtain ⟨Nu,Uu,hNu,hUu,hBU,hU⟩ :=
    markedCircleAdmissible_marker_failure_in_sublevel T n rule u hRule hu
  refine ⟨Nt,Ut,Nu,Uu,hNt,hNu,hUt,hUu,hBT,hBU,fun j => ?_⟩
  let p := namedCircleParam (fun ω => f ω-g ω) (hf.sub hg)
  let xs := oneOrdinarySample j p
  let s := circleTupleName n xs
  let marker := tagged 1 (zeroName I)
  let success (target : Name I) := successAtValue rule d.obsGraph d.labelGraph d.obsCarrier
    d.labelCarrier target s marker
  let Δ := Γ ⊓ (s ∈ᴮ Nt)ᶜ ⊓ (s ∈ᴮ Nu)ᶜ
  have hs : Γ ≤ s ∈ᴮ d.training := by
    apply circleTupleName_mem
    intro i
    by_cases h : i = j
    · simp only [xs,oneOrdinarySample,if_pos h]
      exact bSet.prod_mem (le_top.trans (bSet.mem_mk' (markTags I) (2 : Fin 3)))
        (le_top.trans (namedCircleParam_mem _ (hf.sub hg)))
    · simp only [xs,oneOrdinarySample,if_neg h]
      exact bSet.prod_mem (le_top.trans (bSet.mem_mk' (markTags I) (0 : Fin 3)))
        (le_top.trans (namedCircleParam_mem _ measurable_const))
  have hConflict : Γ ⊓ success t ⊓ success u ≤ ⊥ :=
    markedCircle_ambiguousMarker_disjoint T rule j f g hf hg hSub hSmall
      (hRule.trans (inf_le_left.trans inf_le_left))
  have hBad : Γ ≤ (success t)ᶜ ⊔ (success u)ᶜ := by
    rw [← compl_inf]
    exact le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr (by simpa only [inf_assoc] using hConflict))
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  change Δ ≤ _
  refine (le_inf le_rfl (hΓ.trans hBad)).trans ?_
  rw [inf_sup_left]
  apply sup_le
  · apply le_sup_of_le_left
    exact (le_inf (le_inf (le_inf (inf_le_left.trans hΓ) (inf_le_left.trans (hΓ.trans hs)))
      (inf_le_left.trans (inf_le_left.trans inf_le_right))) inf_le_right).trans (hT s)
  · apply le_sup_of_le_right
    exact (le_inf (le_inf (le_inf (inf_le_left.trans hΓ) (inf_le_left.trans (hΓ.trans hs)))
      (inf_le_left.trans inf_le_right)) inf_le_right).trans (hU s)

#print axioms markedCircleAdmissible_ambiguous_band_union

end A4MarkedCircle
