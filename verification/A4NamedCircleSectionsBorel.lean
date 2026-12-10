import A4NamedCircleSections
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Every jointly measurable circle section defines a member of the
actual countably generated internal Borel algebra. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers A4CH A4Borel
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

def nativeTaggedCircleTest (k : ℕ) : ℕ ⊕ ℚ → Set (Fin k × G)
  | .inl n => {x | x.1.val = n}
  | .inr q => {x | (q : ℝ) < realRepresentative x.2}

theorem nativeTaggedCircleTest_measurable (k : ℕ) (a : ℕ ⊕ ℚ) :
    MeasurableSet (nativeTaggedCircleTest k a) := by
  cases a with
  | inl n => exact ((measurable_of_countable Fin.val).comp measurable_fst) (measurableSet_singleton n)
  | inr q => exact measurableSet_Ioi.preimage (realRepresentative_embedding.measurable.comp measurable_snd)

theorem nativeTaggedCircleTests_generate (k : ℕ) :
    MeasurableSpace.generateFrom (range (nativeTaggedCircleTest k)) = (inferInstance : MeasurableSpace (Fin k × G)) := by
  let M := MeasurableSpace.generateFrom (range (nativeTaggedCircleTest k))
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨a, rfl⟩
    exact nativeTaggedCircleTest_measurable k a
  · change (inferInstance : MeasurableSpace (Fin k)).comap Prod.fst ⊔
      (inferInstance : MeasurableSpace G).comap Prod.snd ≤ M
    apply sup_le
    · have h : @Measurable (Fin k × G) (Fin k) M _ Prod.fst := by
        apply measurable_to_countable'
        intro i
        have hs : MeasurableSet[M] (nativeTaggedCircleTest k (.inl i.val)) :=
          MeasurableSpace.measurableSet_generateFrom
            (show nativeTaggedCircleTest k (.inl i.val) ∈ range (nativeTaggedCircleTest k) from ⟨.inl i.val,rfl⟩)
        convert hs using 1
        ext x
        exact Fin.val_injective.eq_iff.symm
      exact measurable_iff_comap_le.mp h
    · have h : @Measurable (Fin k × G) ℝ M _ (realRepresentative ∘ Prod.snd) := by
        apply measurable_iff_comap_le.mpr
        change (borel ℝ).comap (realRepresentative ∘ Prod.snd) ≤ M
        rw [Real.borel_eq_generateFrom_Ioi_rat,MeasurableSpace.comap_generateFrom]
        apply MeasurableSpace.generateFrom_le
        rintro _ ⟨U,hU,rfl⟩
        rw [iUnion_singleton_eq_range] at hU
        obtain ⟨q,rfl⟩ := hU
        exact MeasurableSpace.measurableSet_generateFrom
          (show nativeTaggedCircleTest k (.inr q) ∈ range (nativeTaggedCircleTest k) from ⟨.inr q,rfl⟩)
      exact measurable_iff_comap_le.mp (realRepresentative_embedding.measurable_comp_iff.mp h)

theorem namedCircleDatum_test {I : Type} {k : ℕ} (f : Sample I → Fin k × G) (hf : Measurable f)
    (a : ℕ ⊕ ℚ) :
    (namedCircleDatum f hf ∈ᴮ circleTaggedTest I k a) =
      (ofSet (f ⁻¹' nativeTaggedCircleTest k a) ((nativeTaggedCircleTest_measurable k a).preimage hf) : B I) := by
  let t := tagName (fun ω => (f ω).1.val) ((measurable_of_countable Fin.val).comp (measurable_fst.comp hf))
  let p := namedCircleParam (fun ω => (f ω).2) (measurable_snd.comp hf)
  have ht : (⊤ : B I) ≤ t ∈ᴮ finiteTagCarrier I k := tagName_mem_of_range _ _ (fun ω => (f ω).1.isLt)
  have hp : (⊤ : B I) ≤ p ∈ᴮ circleParamSpace I := namedCircleParam_mem _ _
  change (bSet.pair t p ∈ᴮ circleTaggedTest I k a) = _
  cases a with
  | inl n =>
    let E := namedRelativeInter (finiteTagCarrier I k) (finiteTagCarrier I k) ({bSet.of_nat n} : Name I)
    change (bSet.pair t p ∈ᴮ bSet.prod E (circleParamSpace I)) = _
    have he : (t ∈ᴮ E) = (t =ᴮ bSet.of_nat n) := by
      rw [namedRelativeInter_mem,top_le_iff.mp ht,top_inf_eq,top_inf_eq]
      exact le_antisymm (bSet.eq_mem_singleton le_rfl) (bSet.mem_singleton_of_eq (bSet.bv_symm le_rfl))
    rw [show (bSet.pair t p ∈ᴮ bSet.prod E (circleParamSpace I)) = (t ∈ᴮ E) from
      le_antisymm (bSet.mem_left_of_prod_mem le_rfl) (bSet.prod_mem le_rfl (le_top.trans hp)),he]
    unfold t
    rw [tagName_eq_checked_nat]
    rfl
  | inr q =>
    change (bSet.pair t p ∈ᴮ bSet.prod (finiteTagCarrier I k) (circleRationalSlice I q)) = _
    rw [show (bSet.pair t p ∈ᴮ bSet.prod (finiteTagCarrier I k) (circleRationalSlice I q)) =
      (p ∈ᴮ circleRationalSlice I q) from
      le_antisymm (bSet.mem_right_of_prod_mem le_rfl) (bSet.prod_mem (le_top.trans ht) le_rfl),
      circleRationalSlice_mem,top_le_iff.mp hp,top_inf_eq]
    unfold p namedCircleParam
    rw [measurableRationalCutName_mem_tag]
    rfl

private def circleSectionGenerators (I : Type) (k : ℕ) : Set (Set (Sample I × (Fin k × G))) :=
  range (fun A : {A : Set (Sample I) // MeasurableSet A} => Prod.fst ⁻¹' A.val) ∪
    range (fun a : ℕ ⊕ ℚ => Prod.snd ⁻¹' nativeTaggedCircleTest k a)

private theorem circleSectionGenerators_eq (I : Type) (k : ℕ) :
    MeasurableSpace.generateFrom (circleSectionGenerators I k) =
      (inferInstance : MeasurableSpace (Sample I × (Fin k × G))) := by
  let M := MeasurableSpace.generateFrom (circleSectionGenerators I k)
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ (⟨A,rfl⟩ | ⟨a,rfl⟩)
    · exact A.property.preimage measurable_fst
    · exact (nativeTaggedCircleTest_measurable k a).preimage measurable_snd
  · change (inferInstance : MeasurableSpace (Sample I)).comap Prod.fst ⊔
      (inferInstance : MeasurableSpace (Fin k × G)).comap Prod.snd ≤ M
    apply sup_le
    · have hf : @Measurable (Sample I × (Fin k × G)) (Sample I) M _ Prod.fst := by
        intro A hA
        exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨⟨A,hA⟩,rfl⟩)
      exact measurable_iff_comap_le.mp hf
    · rw [← nativeTaggedCircleTests_generate,MeasurableSpace.comap_generateFrom]
      apply MeasurableSpace.generateFrom_le
      rintro _ ⟨A,hA,rfl⟩
      obtain ⟨a,rfl⟩ := hA
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a,rfl⟩)

private theorem circleBorel_sigma (I : Type) (k : ℕ) :
    (⊤ : B I) ≤ sigmaFamilyValue (circleTaggedCarrier I k) (circleTaggedBorel I k) :=
  generatedBorelName_sigmaFamily _ _

set_option maxHeartbeats 1000000 in
private theorem circleBorel_mem_gate {I : Type} (k : ℕ) (A : Set (Sample I)) (hA : MeasurableSet A) :
    (⊤ : B I) ≤ namedCircleSection (k := k) ⟨Prod.fst ⁻¹' A,hA.preimage measurable_fst⟩ ∈ᴮ circleTaggedBorel I k := by
  let E : CircleSectionData I k := ⟨Prod.fst ⁻¹' A,hA.preimage measurable_fst⟩
  let N := namedCircleSection E
  let Γ := (ofSet A hA : B I)
  have hFull : Γ ≤ N =ᴮ circleTaggedCarrier I k := by
    apply namedCircleEvent_eq_of_readings k N (circleTaggedCarrier I k)
      (le_top.trans (namedCircleSection_subset E)) bSet.subset_self
    intro f hf
    have hM : (namedCircleDatum f hf ∈ᴮ circleTaggedCarrier I k) = (⊤ : B I) :=
      top_le_iff.mp (namedCircleDatum_mem f hf)
    rw [namedCircleSection_mem_reading,hM,inf_top_eq]
    change Γ ⊓ Γ = Γ
    exact le_antisymm inf_le_left (le_inf le_rfl le_rfl)
  have hEmpty : Γᶜ ≤ N =ᴮ (∅ : Name I) := by
    apply namedCircleEvent_eq_of_readings k N ∅ (le_top.trans (namedCircleSection_subset E)) bSet.empty_subset
    intro f hf
    rw [namedCircleSection_mem_reading,show (namedCircleDatum f hf ∈ᴮ (∅ : Name I)) = (⊥ : B I) from
      le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le]
    change Γᶜ ⊓ Γ = Γᶜ ⊓ ⊥
    rw [compl_inf_eq_bot,inf_bot_eq]
  refine (sup_compl_eq_top (x := Γ)).ge.trans (sup_le ?_ ?_)
  · exact bSet.mem_congr (bSet.bv_symm hFull) bSet.bv_refl (le_top.trans (sigmaFamilyValue_ambient (circleBorel_sigma I k)))
  · exact bSet.mem_congr (bSet.bv_symm hEmpty) bSet.bv_refl
      (le_top.trans ((circleBorel_sigma I k).trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))

private theorem circleBorel_mem_test {I : Type} (k : ℕ) (a : ℕ ⊕ ℚ) :
    (⊤ : B I) ≤ namedCircleSection (k := k)
      ⟨Prod.snd ⁻¹' nativeTaggedCircleTest k a,(nativeTaggedCircleTest_measurable k a).preimage measurable_snd⟩
      ∈ᴮ circleTaggedBorel I k := by
  let E : CircleSectionData I k :=
    ⟨Prod.snd ⁻¹' nativeTaggedCircleTest k a,(nativeTaggedCircleTest_measurable k a).preimage measurable_snd⟩
  have hU : (⊤ : B I) ≤ circleTaggedTest I k a ⊆ᴮ circleTaggedCarrier I k :=
    (circleTaggedTest_borel k a).trans ((generatedBorelName_mem _ _ _).le.trans inf_le_left)
  have he : (⊤ : B I) ≤ namedCircleSection E =ᴮ circleTaggedTest I k a := by
    apply namedCircleEvent_eq_of_readings k _ _ (namedCircleSection_subset E) hU
    intro f hf
    rw [top_inf_eq,top_inf_eq,namedCircleSection_mem_reading,namedCircleDatum_test]
    rfl
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (circleTaggedTest_borel k a)

private theorem circleSection_compl {I : Type} {k : ℕ} (E : CircleSectionData I k) :
    (⊤ : B I) ≤ namedCircleSection (⟨E.valᶜ,E.property.compl⟩ : CircleSectionData I k) =ᴮ
      namedRelativeComplement (circleTaggedCarrier I k) (namedCircleSection E) := by
  apply namedCircleEvent_eq_of_readings k _ _ (namedCircleSection_subset _) ?_
  · intro f hf
    have hM : (namedCircleDatum f hf ∈ᴮ circleTaggedCarrier I k) = (⊤ : B I) :=
      top_le_iff.mp (namedCircleDatum_mem f hf)
    rw [top_inf_eq,top_inf_eq,namedCircleSection_mem_reading,namedRelativeComplement_mem,
      hM,top_inf_eq,namedCircleSection_mem_reading]
    unfold readCircleSection
    rw [← ofSet_compl]
    rfl
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    exact inf_le_right.trans inf_le_left

private theorem circleSection_union {I : Type} {k : ℕ} (E : ℕ → CircleSectionData I k) :
    (⊤ : B I) ≤ namedCircleSection (⟨⋃ n, (E n).val,MeasurableSet.iUnion fun n => (E n).property⟩ : CircleSectionData I k) =ᴮ
      namedIndexedUnion (fun n => namedCircleSection (E n)) := by
  apply namedCircleEvent_eq_of_readings k _ _ (namedCircleSection_subset _) ?_
  · intro f hf
    rw [top_inf_eq,top_inf_eq,namedCircleSection_mem_reading,namedIndexedUnion_mem]
    simp only [namedCircleSection_mem_reading]
    unfold readCircleSection
    rw [← ofSet_iUnion]
    exact ofSet_congr (preimage_iUnion) _ _
  · apply namedEvent_subset_of_mem
    intro z
    rw [top_inf_eq,namedIndexedUnion_mem]
    exact iSup_le (fun n => bSet.mem_of_mem_subset (le_top.trans (namedCircleSection_subset (E n))) le_rfl)

/-- The actual internally countably generated circle Borel family
contains every jointly measurable native section. -/
theorem namedCircleSection_mem_borel {I : Type} {k : ℕ} (E : CircleSectionData I k) :
    (⊤ : B I) ≤ namedCircleSection E ∈ᴮ circleTaggedBorel I k := by
  have he := circleSectionGenerators_eq I k
  have hLift (U : Set (Sample I × (Fin k × G)))
      (hU : MeasurableSet[MeasurableSpace.generateFrom (circleSectionGenerators I k)] U) :
      MeasurableSet U := (congrArg (fun m => @MeasurableSet _ m U) he).mp hU
  have hAll (U : Set (Sample I × (Fin k × G)))
      (hU : MeasurableSpace.GenerateMeasurable (circleSectionGenerators I k) U) :
      (⊤ : B I) ≤ namedCircleSection ⟨U,hLift U hU⟩ ∈ᴮ circleTaggedBorel I k := by
    induction hU with
    | basic U h =>
      rcases h with (⟨A,rfl⟩ | ⟨a,rfl⟩)
      · exact circleBorel_mem_gate k A.val A.property
      · exact circleBorel_mem_test k a
    | empty =>
      let E₀ : CircleSectionData I k := ⟨∅,MeasurableSet.empty⟩
      have hEq : (⊤ : B I) ≤ namedCircleSection E₀ =ᴮ (∅ : Name I) := by
        apply namedCircleEvent_eq_of_readings k _ _ (namedCircleSection_subset _) bSet.empty_subset
        intro f hf
        rw [top_inf_eq,top_inf_eq,namedCircleSection_mem_reading]
        exact (ofSet_congr (preimage_empty) _ MeasurableSet.empty).trans
          (ofSet_empty.trans (le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le).symm)
      exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl
        ((circleBorel_sigma I k).trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    | compl U h hU =>
      exact bSet.mem_congr (bSet.bv_symm (circleSection_compl ⟨U,hLift U h⟩)) bSet.bv_refl
        (namedRelativeComplement_sigma (circleBorel_sigma I k) hU)
    | iUnion F h hF =>
      let E' (n : ℕ) : CircleSectionData I k := ⟨F n,hLift _ (h n)⟩
      exact bSet.mem_congr (bSet.bv_symm (circleSection_union E')) bSet.bv_refl
        (namedIndexedUnion_sigma (fun n => namedCircleSection (E' n)) (circleBorel_sigma I k) hF)
  exact hAll E.val ((congrArg (fun m => @MeasurableSet _ m E.val) he).mpr E.property)

#print axioms nativeTaggedCircleTests_generate
#print axioms namedCircleSection_mem_borel

end A4MarkedCircle

