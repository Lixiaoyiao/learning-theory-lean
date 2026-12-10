import A4MeasuredCutArithmetic
import A4CHNamedHahnCountableSlack

/-! The native fair section probability gives actual named additivity
and continuity from below in the random Boolean model. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4BooleanReal A4CH Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4Probability

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (B I)

open private namedBinarySection_pair_ae_disjoint from A4NamedProbabilitySections

def nativeBinarySectionMass {I : Type} (E : SectionData I) (ω : Sample I) : ℝ :=
  fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E.val)

theorem nativeBinarySectionMass_measurable {I : Type} (E : SectionData I) :
    Measurable (nativeBinarySectionMass E) :=
  (measurable_measure_prodMk_left E.property).ennreal_toReal

def namedSectionDataProbability {I : Type} (E : SectionData I) : Name I :=
  namedBinarySectionProbability E.val E.property

def nativeBinarySectionUnion {I : Type} (E : ℕ → SectionData I) : SectionData I :=
  ⟨⋃ n, (E n).val, MeasurableSet.iUnion fun n => (E n).property⟩

def nativeBinarySectionPrefix {I : Type} (E : ℕ → SectionData I) (n : ℕ) : SectionData I :=
  ⟨⋃ i : Fin n, (E i.val).val, MeasurableSet.iUnion fun i => (E i.val).property⟩

theorem nativeBinarySectionPrefix_mono {I : Type} (E : ℕ → SectionData I) :
    Monotone (fun n => (nativeBinarySectionPrefix E n).val) := by
  intro n m hnm x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt hnm⟩,hi⟩

theorem nativeBinarySectionPrefix_union {I : Type} (E : ℕ → SectionData I) :
    (⋃ n, (nativeBinarySectionPrefix E n).val) = (nativeBinarySectionUnion E).val := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    exact mem_iUnion.mpr ⟨i.val,hi⟩
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1,mem_iUnion.mpr ⟨Fin.last n,hn⟩⟩

/-- Finite additivity holds on a condition certifying disjoint named
events, even if the native representatives were chosen separately. -/
theorem namedBinarySectionProbability_addCut_union {I : Type} {Γ : B I} (E F : SectionData I)
    (hD : Γ ≤ namedDisjointValue (namedBinarySection E.val E.property) (namedBinarySection F.val F.property)) :
    Γ ≤ addCut (namedBinarySectionProbability E.val E.property) (namedBinarySectionProbability F.val F.property) =ᴮ
      namedBinarySectionProbability (E.val ∪ F.val) (E.property.union F.property) := by
  let f := nativeBinarySectionMass E
  let g := nativeBinarySectionMass F
  let J : SectionData I := ⟨E.val ∪ F.val, E.property.union F.property⟩
  let hf := nativeBinarySectionMass_measurable E
  let hg := nativeBinarySectionMass_measurable F
  let hJ := nativeBinarySectionMass_measurable J
  change Γ ≤ addCut (measurableRationalCutName f hf) (measurableRationalCutName g hg) =ᴮ
    measurableRationalCutName (nativeBinarySectionMass J) hJ
  refine bSet.bv_trans (le_top.trans (measurableRationalCut_addCut f g hf hg)) ?_
  obtain ⟨A,hA,hRep⟩ := Γ.property
  have he : (ofSet A hA : B I) = Γ := Subtype.ext hRep
  have hD' : Γ ≤ ⨅ z : Name I,
      ((z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection F.val F.property))ᶜ := by
    simpa only [namedDisjointValue,imp,sup_bot_eq] using hD
  rw [← he]
  apply measuredCut_eq_of_ae_on _ _ _ _ hA
  filter_upwards [namedBinarySection_pair_ae_disjoint E F A hA he hD'] with ω hω hωA
  change fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E.val) + fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' F.val) =
    fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' (E.val ∪ F.val))
  rw [preimage_union]
  exact (measureReal_union₀ ((F.property.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet)
    (hω hωA)).symm

private theorem nativeBinarySectionMass_lt_union_iff {I : Type} (E : ℕ → SectionData I)
    (hMono : Monotone (fun n => (E n).val)) (ω : Sample I) (a : ℚ) :
    (a : ℝ) < nativeBinarySectionMass (nativeBinarySectionUnion E) ω ↔
      ∃ n, (a : ℝ) < nativeBinarySectionMass (E n) ω := by
  by_cases ha : (a : ℝ) < 0
  · refine ⟨fun _ => ⟨0,ha.trans_le measureReal_nonneg⟩,fun _ => ha.trans_le measureReal_nonneg⟩
  · have ha₀ : (0 : ℝ) ≤ a := le_of_not_gt ha
    change (a : ℝ) < (fairBinaryRealMeasure (Prod.mk ω ⁻¹' ⋃ n, (E n).val)).toReal ↔
      ∃ n, (a : ℝ) < (fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E n).val)).toReal
    rw [← ENNReal.ofReal_lt_iff_lt_toReal ha₀ (measure_ne_top _ _)]
    have hh (n : ℕ) : ((a : ℝ) < (fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E n).val)).toReal) ↔
        ENNReal.ofReal (a : ℝ) < fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E n).val) :=
      (ENNReal.ofReal_lt_iff_lt_toReal ha₀ (measure_ne_top _ _)).symm
    simp only [hh,preimage_iUnion]
    have hm : Monotone (fun n => Prod.mk ω ⁻¹' (E n).val) :=
      fun i j hij _ hx => hMono hij hx
    rw [hm.measure_iUnion]
    exact lt_iSup_iff

/-- For an increasing native sequence of measurable sections, the
actual cut of the union is the supremum of the individual cuts. -/
theorem namedBinarySectionProbability_iUnion_of_monotone {I : Type} (E : ℕ → SectionData I)
    (hMono : Monotone (fun n => (E n).val)) :
    (⊤ : B I) ≤ namedSectionDataProbability (nativeBinarySectionUnion E) =ᴮ
      countableCutSup (fun n => namedSectionDataProbability (E n)) := by
  exact bSet.bv_symm (measurableRationalCut_countableSup (fun n => nativeBinarySectionMass (E n))
    (nativeBinarySectionMass (nativeBinarySectionUnion E)) (fun n => nativeBinarySectionMass_measurable (E n))
    (nativeBinarySectionMass_measurable _) (nativeBinarySectionMass_lt_union_iff E hMono))

/-- The cut of any countable union is the supremum of its measurable
finite-prefix masses, without disjointness or a pointwise order assumption. -/
theorem namedBinarySectionProbability_countablePrefix {I : Type} (E : ℕ → SectionData I) :
    (⊤ : B I) ≤ namedSectionDataProbability (nativeBinarySectionUnion E) =ᴮ
      countableCutSup (fun n => namedSectionDataProbability (nativeBinarySectionPrefix E n)) := by
  have he : nativeBinarySectionUnion (nativeBinarySectionPrefix E) = nativeBinarySectionUnion E :=
    Subtype.ext (nativeBinarySectionPrefix_union E)
  simpa only [he] using namedBinarySectionProbability_iUnion_of_monotone (nativeBinarySectionPrefix E)
    (nativeBinarySectionPrefix_mono E)

theorem nativeBinarySectionUnion_name {I : Type} (E : ℕ → SectionData I) :
    (⊤ : B I) ≤ namedBinarySection (nativeBinarySectionUnion E).val (nativeBinarySectionUnion E).property =ᴮ
      namedIndexedUnion (fun n => namedBinarySection (E n).val (E n).property) := by
  apply namedEvent_eq_of_mem
  intro z
  rw [top_inf_eq,top_inf_eq,namedIndexedUnion_mem]
  exact namedBinarySection_union_mem E z

theorem nativeBinarySectionPrefix_name {I : Type} (E : ℕ → SectionData I) (n : ℕ) :
    (⊤ : B I) ≤ namedBinarySection (nativeBinarySectionPrefix E n).val (nativeBinarySectionPrefix E n).property =ᴮ
      namedChargePrefix (fun j => namedBinarySection (E j).val (E j).property) n := by
  apply namedEvent_eq_of_mem
  intro z
  rw [top_inf_eq,top_inf_eq,namedChargePrefix_mem]
  exact namedBinarySection_union_mem (fun j : Fin n => E j.val) z

#print axioms namedBinarySectionProbability_addCut_union
#print axioms namedBinarySectionProbability_countablePrefix
#print axioms nativeBinarySectionPrefix_name
end A4Probability
