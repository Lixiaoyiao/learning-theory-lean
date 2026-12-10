import A4DedekindReadings
import A4CutComparison
import A4CircleRationalSections
import A4NamedProbabilitySections

/-! The actual circle parameter carrier of the marked learning experiment. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch Classical Cardinal

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def cutConstant {I : Type} (r : ℝ) : Name I :=
  measurableRationalCutName (fun _ : Sample I => r) measurable_const

private def unitCutValue {I : Type} (r : Name I) : B I :=
  ((r ⊆ᴮ cutConstant 0)ᶜ) ⊓ (r ⊆ᴮ cutConstant 1)

private theorem unitCutValue_ext {I : Type} : bSet.B_ext (@unitCutValue I) :=
  bSet.B_ext_inf (bSet.B_ext_neg (h := bSet.B_ext_subset_left)) bSet.B_ext_subset_left

/-- The set of all internal circle representatives in the real interval `(0,1]`. -/
def circleParamSpace (I : Type) : Name I :=
  bSet.subset.mk (u := dedekindCutSpace I) (fun i => unitCutValue ((dedekindCutSpace I).func i))

/-- Checked finite natural tags used for the marked input and output. -/
def finiteTagCarrier (I : Type) (n : ℕ) : Name I := bSet.check'' (fun k : Fin n => bSet.of_nat k.val)

abbrev markTags (I : Type) : Name I := finiteTagCarrier I 3

def markedCircleInputCarrier (I : Type) : Name I := bSet.prod (markTags I) (circleParamSpace I)

def markedCircleLabelCarrier (I : Type) : Name I := bSet.prod (finiteTagCarrier I 4) (circleParamSpace I)

/-- Internal finite tuples use nested pairs and the empty tuple `∅`. -/
def circleTupleCarrier {I : Type} (X : Name I) : ℕ → Name I
  | 0 => {(∅ : Name I)}
  | n + 1 => bSet.prod X (circleTupleCarrier X n)

def circleTupleName {I : Type} : (n : ℕ) → (Fin n → Name I) → Name I
  | 0, _ => ∅
  | n + 1, f => bSet.pair (f 0) (circleTupleName n (f ∘ Fin.succ))

theorem circleTupleName_mem {I : Type} (X : Name I) (n : ℕ) (f : Fin n → Name I) {Γ : B I}
    (hf : ∀ i, Γ ≤ f i ∈ᴮ X) : Γ ≤ circleTupleName n f ∈ᴮ circleTupleCarrier X n := by
  induction n with
  | zero => exact bSet.mem_singleton_of_eq bSet.bv_refl
  | succ n ih => exact bSet.prod_mem (hf 0) (ih (f ∘ Fin.succ) (fun i => hf i.succ))

theorem circleParamSpace_mem {I : Type} (C : Name I) :
    (C ∈ᴮ circleParamSpace I) = (C ∈ᴮ dedekindCutSpace I) ⊓ unitCutValue C :=
  A4Borel.comprehension_mem_value _ _ unitCutValue_ext C

theorem measurableCut_mem_circleParamSpace {I : Type} (f : Sample I → ℝ) (hf : Measurable f) :
    (measurableRationalCutName f hf ∈ᴮ circleParamSpace I) =
      (ofSet (f ⁻¹' Ioc 0 1) (measurableSet_Ioc.preimage hf) : B I) := by
  rw [circleParamSpace_mem, dedekindCutSpace_mem, measurableRationalCut_isDedekind,top_inf_eq]
  unfold unitCutValue cutConstant
  rw [measurableRationalCutName_lt_eq _ f measurable_const hf,
    measurableRationalCutName_subset_eq f _ hf measurable_const,← ofSet_inter]
  rfl

/-- Encode circle-valued readings by their canonical `(0,1]` representatives. -/
def namedCircleParam {I : Type} (f : Sample I → G) (hf : Measurable f) : Name I :=
  measurableRationalCutName (realRepresentative ∘ f) (realRepresentative_embedding.measurable.comp hf)

theorem namedCircleParam_mem {I : Type} (f : Sample I → G) (hf : Measurable f) :
    (⊤ : B I) ≤ namedCircleParam f hf ∈ᴮ circleParamSpace I := by
  rw [namedCircleParam,measurableCut_mem_circleParamSpace]
  have h : (realRepresentative ∘ f) ⁻¹' Ioc (0:ℝ) 1 = univ := by
    refine eq_univ_of_forall (fun ω => ?_)
    simpa only [preimage,mem_setOf_eq,Function.comp_apply,realRepresentative,zero_add] using
      (circleLebesgueUnitEquiv (f ω)).property
  exact (ofSet_congr h _ MeasurableSet.univ).trans ofSet_univ |>.ge

private def normalizeUnit (x : ℝ) : ℝ := (Ioc 0 1).piecewise id (fun _ => 1) x

private theorem normalizeUnit_mem (x : ℝ) : normalizeUnit x ∈ Ioc (0:ℝ) (0+1) := by
  by_cases h : x ∈ Ioc (0:ℝ) 1
  · simpa only [normalizeUnit,piecewise_eq_of_mem _ _ _ h,id_eq,zero_add] using h
  · rw [normalizeUnit,piecewise_eq_of_notMem _ _ _ h]
    norm_num

private def decodeReal (x : ℝ) : G := circleLebesgueUnitEquiv.symm ⟨normalizeUnit x,normalizeUnit_mem x⟩

private theorem measurable_decodeReal : Measurable decodeReal := by
  have hNormal : Measurable normalizeUnit := measurable_id.piecewise measurableSet_Ioc measurable_const
  exact circleLebesgueUnitEquiv.symm.measurable.comp (hNormal.subtype_mk (h := normalizeUnit_mem))

private theorem decodeReal_rep {x : ℝ} (h : x ∈ Ioc (0:ℝ) 1) : realRepresentative (decodeReal x) = x := by
  simp [decodeReal,realRepresentative,normalizeUnit,piecewise_eq_of_mem _ _ _ h]

/-- Every actual circle parameter name admits a measurable circle-valued
reading on its Boolean condition. -/
theorem exists_circleParamReading {I : Type} {Γ : B I} {C : Name I}
    (hC : Γ ≤ C ∈ᴮ circleParamSpace I) :
    ∃ f : Sample I → G, ∃ hf : Measurable f, Γ ≤ C =ᴮ namedCircleParam f hf := by
  have hReal : Γ ≤ C ∈ᴮ dedekindCutSpace I :=
    (hC.trans_eq (circleParamSpace_mem C)).trans inf_le_left
  obtain ⟨f,hf,hName⟩ := exists_dedekindSpaceReading hReal
  have hUnit : Γ ≤ (ofSet (f ⁻¹' Ioc 0 1) (measurableSet_Ioc.preimage hf) : B I) :=
    (bSet.mem_congr hName bSet.bv_refl hC).trans_eq (measurableCut_mem_circleParamSpace f hf)
  let g := decodeReal ∘ f
  let hg := measurable_decodeReal.comp hf
  refine ⟨g,hg,bSet.bv_trans hName ?_⟩
  obtain ⟨A,hA,hEq⟩ := Γ.property
  have he : (ofSet A hA : B I) = Γ := Subtype.ext hEq
  have hAUnit := (ofSet_le_iff hA (measurableSet_Ioc.preimage hf)).mp (he.le.trans hUnit)
  rw [← he]
  apply A4Probability.measuredCut_eq_of_ae_on
  filter_upwards [hAUnit] with ω hω hmem
  exact (decodeReal_rep (hω hmem)).symm

theorem namedCircleParam_congr {I : Type} (f g : Sample I → G) (hf : Measurable f) (hg : Measurable g)
    {A : Set (Sample I)} (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → f ω = g ω) :
    (ofSet A hA : B I) ≤ namedCircleParam f hf =ᴮ namedCircleParam g hg :=
  A4Probability.measuredCut_eq_of_ae_on _ _ _ _ hA (h.mono fun _ hω hmem => congrArg _ (hω hmem))

theorem namedCircleParam_eq_ae {I : Type} (f g : Sample I → G) (hf : Measurable f) (hg : Measurable g)
    {A : Set (Sample I)} (hA : MeasurableSet A)
    (h : (ofSet A hA : B I) ≤ namedCircleParam f hf =ᴮ namedCircleParam g hg) :
    ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → f ω = g ω := by
  have he := h.trans (measurableRationalCutName_eq_le _ _
    (realRepresentative_embedding.measurable.comp hf) (realRepresentative_embedding.measurable.comp hg))
  exact ((ofSet_le_iff _ _).mp he).mono (fun _ hω hmem => realRepresentative_embedding.injective (hω hmem))

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type

private theorem randomLebesgueCut_mem_circleParamSpace {I : Type} (j : I) :
    (⊤ : B I) ≤ randomLebesgueCutName j ∈ᴮ circleParamSpace I := by
  unfold randomLebesgueCutName
  rw [measurableCut_mem_circleParamSpace]
  apply (ofSet_le_iff MeasurableSet.univ _).mpr
  have h := coordinateRationalPoint_measurePreserving j
  rw [← restrict_Ioc_eq_restrict_Icc] at h
  exact (h.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioc)).mono (fun _ hω _ => hω)

/-- The small random family that witnesses the null-cover gap really lies
in the internal circle of the marked experiment. -/
theorem smallLebesgueCutFamily_subset_circleParamSpace :
    (⊤ : B Coordinates) ≤ smallLebesgueCutFamily ⊆ᴮ circleParamSpace Coordinates := by
  rw [bSet.subset_unfold]
  apply le_iInf
  intro i
  rw [← deduction,top_inf_eq]
  change (⊤ : B Coordinates) ≤ _
  unfold smallLebesgueCutFamily
  change (⊤ : B Coordinates) ≤ randomLebesgueCutName _ ∈ᴮ circleParamSpace Coordinates
  exact randomLebesgueCut_mem_circleParamSpace _

#print axioms exists_circleParamReading
#print axioms smallLebesgueCutFamily_subset_circleParamSpace

end A4MarkedCircle
