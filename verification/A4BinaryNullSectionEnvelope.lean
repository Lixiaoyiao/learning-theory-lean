import A4NamedCircleCompletionMatching

/-! Coded binary null names have genuine jointly measurable null
envelopes on their original forcing condition. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4CodedNull A4RationalCovers A4CH A4MarkedCircle
open Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical ENNReal

noncomputable section
namespace A4Probability

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

set_option maxHeartbeats 1100000 in
/-- The name of a coded null subset is contained in a genuinely jointly
measurable envelope whose native sections have measure zero a.e. on
the original forcing condition. -/
theorem exists_codedNull_section_envelope {I : Type} (A : Set (Sample I)) (hA : MeasurableSet A)
    (N : Name I) (hN : (ofSet A hA : B I) ≤ N ∈ᴮ binaryCodedNullFamily I) :
    ∃ E : SectionData I, ((ofSet A hA : B I) ≤ N ⊆ᴮ namedBinarySection E.val E.property) ∧
      ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → fairBinaryRealMeasure (Prod.mk ω ⁻¹' E.val) = 0 := by
  let Γ := (ofSet A hA : B I)
  have ht := hN.trans_eq (binaryCodedNullFamily_mem N)
  let good (c : Name I) := randomNullCodeValid c ⊓ ⨅ z : Name I, (z ∈ᴮ N) ⟹ randomNullCodeCovers c z
  have hExt : bSet.B_ext good := bSet.B_ext_inf randomNullCodeValid_congr (bSet.B_ext_iInf (h := fun z =>
    bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := randomNullCodeCovers_congr z)))
  obtain ⟨c,hc⟩ := bSet.exists_convert (ϕ := good) (ht.trans inf_le_right) hExt
  obtain ⟨r,hr,hBits⟩ := exists_reading_of_name c
  let E : SectionData I := ⟨{p | p.2 ∈ binaryCoveredSet (r p.1)},
    measurableSet_binaryCoveredSet_joint.preimage ((hr.comp measurable_fst).prodMk measurable_snd)⟩
  refine ⟨E,?_,?_⟩
  · apply namedEvent_subset_of_mem
    intro z
    let D := Γ ⊓ (z ∈ᴮ N)
    have hz : D ≤ z ∈ᴮ binaryCarrier I := bSet.mem_of_mem_subset
      (inf_le_left.trans (ht.trans inf_le_left)) inf_le_right
    obtain ⟨f,hf,he⟩ := binaryName_measurable_representation z hz
    let y := measurableBinaryName f hf
    have hY : D ≤ y ∈ᴮ N := bSet.mem_congr he bSet.bv_refl inf_le_right
    have hCov : D ≤ randomNullCodeCovers c y :=
      (le_inf (inf_le_left.trans ((hc.trans inf_le_right).trans (iInf_le _ y))) hY).trans bv_imp_elim
    have hRead := ofSet_binaryCoveredValue r f hr hf hBits (measurableBinaryName_reads f hf)
    have hy : (y ∈ᴮ namedBinarySection E.val E.property) = randomNullCodeCovers c y := by
      change (measurableBinaryName f hf ∈ᴮ namedBinarySection E.val E.property) = _
      rw [namedBinarySection_mem_measuredPoint]
      exact hRead
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (hCov.trans_eq hy.symm)
  · have hValid : Γ ≤ ofSet {ω | BinaryCoverValid (r ω)} (measurableSet_binaryCoverValid.preimage hr) :=
      (hc.trans inf_le_left).trans_eq (ofSet_binaryCoverValidValue r hr hBits).symm
    filter_upwards [(ofSet_le_iff hA _).mp hValid] with ω hω hA
    exact measure_binaryCoveredSet_eq_zero_of_valid (hω hA)

#print axioms exists_codedNull_section_envelope

end A4Probability

