import A4GeneratedBorel
import A4LebesgueCutDistinct

/-! Conditional fair probability of actual sets of binary-real names. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch symmDiff

noncomputable section

namespace A4Probability

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (Algebra I)
private abbrev μ (I : Type) := randomRealProductMeasure I

/-- The internal carrier of binary sequences. -/
def binaryCarrier (I : Type) : Name I := bSet.bv_powerset bSet.omega

private def readName {I : Type} (z : Name I) : Sample I → Stream := (exists_reading_of_name z).choose

private theorem readName_measurable {I : Type} (z : Name I) : Measurable (readName z) :=
  (exists_reading_of_name z).choose_spec.choose

private theorem readName_spec {I : Type} (z : Name I) :
    ReadsBinaryValues (readName z) (readName_measurable z) (fun n => bSet.of_nat n ∈ᴮ z) :=
  (exists_reading_of_name z).choose_spec.choose_spec

theorem readings_agree_on {I : Type} (z w : Name I) {f g : Sample I → Stream}
    {hf : Measurable f} {hg : Measurable g}
    (hF : ReadsBinaryValues f hf (fun n => bSet.of_nat n ∈ᴮ z))
    (hG : ReadsBinaryValues g hg (fun n => bSet.of_nat n ∈ᴮ w))
    {A : Set (Sample I)} (hA : MeasurableSet A)
    (he : (ofSet A hA : Algebra I) ≤ z =ᴮ w) : ∀ᵐ x ∂μ I, x ∈ A → f x = g x := by
  have hBit (n : ℕ) : ∀ᵐ x ∂μ I, x ∈ A → f x n = g x n := by
    let F := {x | f x n = true}
    let G := {x | g x n = true}
    have hFM : MeasurableSet F := (measurableSet_singleton true).preimage ((measurable_pi_apply n).comp hf)
    have hGM : MeasurableSet G := (measurableSet_singleton true).preimage ((measurable_pi_apply n).comp hg)
    have hFG : (ofSet (A ∩ F) (hA.inter hFM) : Algebra I) ≤ ofSet G hGM := by
      rw [ofSet_inter hA hFM,show (ofSet F hFM : Algebra I) = _ from hF n,show (ofSet G hGM : Algebra I) = _ from hG n]
      exact (le_inf (inf_le_left.trans he) inf_le_right).trans (bSet.B_ext_mem_right z w)
    have hGF : (ofSet (A ∩ G) (hA.inter hGM) : Algebra I) ≤ ofSet F hFM := by
      rw [ofSet_inter hA hGM,show (ofSet F hFM : Algebra I) = _ from hF n,show (ofSet G hGM : Algebra I) = _ from hG n]
      exact (le_inf (inf_le_left.trans (bSet.bv_symm he)) inf_le_right).trans (bSet.B_ext_mem_right w z)
    filter_upwards [(ofSet_le_iff _ _).mp hFG,(ofSet_le_iff _ _).mp hGF] with x h₁ h₂ hx
    exact Bool.eq_iff_iff.mpr ⟨fun h => h₁ ⟨hx,h⟩,fun h => h₂ ⟨hx,h⟩⟩
  filter_upwards [ae_all_iff.mpr hBit] with x h hx
  exact funext (fun n => h n hx)

private def sectionEvalValue {I : Type} (E : Set (Sample I × Stream)) (hE : MeasurableSet E) (z : Name I) : Algebra I :=
  ofSet ((fun x => (x,readName z x)) ⁻¹' E) (hE.preimage (measurable_id.prodMk (readName_measurable z)))

private theorem sectionEvalValue_ext {I : Type} (E : Set (Sample I × Stream)) (hE : MeasurableSet E) :
    bSet.B_ext (sectionEvalValue E hE) := by
  intro z w
  let a := z =ᴮ w
  obtain ⟨A,hA,he⟩ := a.property
  have hEq : (ofSet A hA : Algebra I) = a := Subtype.ext he
  have he' : (ofSet A hA : Algebra I) ≤ z =ᴮ w := hEq.le
  have hAgree := readings_agree_on z w (readName_spec z) (readName_spec w) hA he'
  change a ⊓ sectionEvalValue E hE z ≤ sectionEvalValue E hE w
  rw [← hEq]
  unfold sectionEvalValue
  rw [← ofSet_inter]
  apply (ofSet_le_iff _ _).mpr
  filter_upwards [hAgree] with x hx hm
  change (x,readName w x) ∈ E
  rw [← hx hm.1]
  exact hm.2

/-- The actual set of binary-real names defined by a measurable relation
between the forcing sample and a binary sequence. -/
def namedBinarySection {I : Type} (E : Set (Sample I × Stream)) (hE : MeasurableSet E) : Name I :=
  let u := binaryCarrier I
  bSet.subset.mk (u := u) (fun i => sectionEvalValue E hE (u.func i))

theorem namedBinarySection_mem {I : Type} (E : Set (Sample I × Stream)) (hE : MeasurableSet E) (z : Name I) :
    (z ∈ᴮ namedBinarySection E hE) = (z ∈ᴮ binaryCarrier I) ⊓ sectionEvalValue E hE z :=
  A4Borel.comprehension_mem_value _ _ (sectionEvalValue_ext E hE) z

theorem measuredBinaryPoint_mem_carrier {I : Type} (f : Sample I → Stream) (hf : Measurable f) :
    (⊤ : Algebra I) ≤ measurableBinaryName f hf ∈ᴮ binaryCarrier I :=
  bSet.bv_powerset_spec.mp bSet.check_set_of_indicator_subset

theorem namedBinarySection_mem_measuredPoint {I : Type} (E : Set (Sample I × Stream)) (hE : MeasurableSet E)
    (f : Sample I → Stream) (hf : Measurable f) :
    (measurableBinaryName f hf ∈ᴮ namedBinarySection E hE) =
      ofSet ((fun x => (x,f x)) ⁻¹' E) (hE.preimage (measurable_id.prodMk hf)) := by
  let z := measurableBinaryName f hf
  have hz : (z ∈ᴮ binaryCarrier I) = ⊤ := le_antisymm le_top (measuredBinaryPoint_mem_carrier f hf)
  rw [namedBinarySection_mem,hz,top_inf_eq]
  have he : ∀ᵐ x ∂μ I, readName z x = f x := by
    have h := readings_agree_on z z (readName_spec z) (measurableBinaryName_reads f hf) MeasurableSet.univ bSet.bv_refl
    exact h.mono (fun _ h => h (mem_univ _))
  unfold sectionEvalValue
  apply le_antisymm <;> apply (ofSet_le_iff _ _).mpr
  · filter_upwards [he] with x hx
    change (x,readName z x) ∈ E → (x,f x) ∈ E
    rw [hx]
    exact id
  · filter_upwards [he] with x hx
    change (x,f x) ∈ E → (x,readName z x) ∈ E
    rw [hx]
    exact id

private def sectionProbability {I : Type} (E : Set (Sample I × Stream)) (x : Sample I) : ℝ :=
  fairBinaryRealMeasure.real (Prod.mk x ⁻¹' E)

private theorem sectionProbability_measurable {I : Type} {E : Set (Sample I × Stream)}
    (hE : MeasurableSet E) : Measurable (sectionProbability E) :=
  (measurable_measure_prodMk_left hE).ennreal_toReal

/-- The value of the fair probability of a section, as an actual named
rational Dedekind cut. -/
def namedBinarySectionProbability {I : Type} (E : Set (Sample I × Stream)) (hE : MeasurableSet E) : Name I :=
  measurableRationalCutName (sectionProbability E) (sectionProbability_measurable hE)

theorem namedBinarySectionProbability_isDedekind {I : Type} (E : Set (Sample I × Stream)) (hE : MeasurableSet E) :
    rationalDedekindCutValue (namedBinarySectionProbability E hE) = ⊤ :=
  measurableRationalCut_isDedekind _ _

private theorem namedSection_ae_eq_on {I : Type} {A : Set (Sample I)} (hA : MeasurableSet A)
    {E F : Set (Sample I × Stream)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (he : (ofSet A hA : Algebra I) ≤ namedBinarySection E hE =ᴮ namedBinarySection F hF) :
    ∀ᵐ ω ∂μ I, ω ∈ A → Prod.mk ω ⁻¹' E =ᵐ[fairBinaryRealMeasure] Prod.mk ω ⁻¹' F := by
  have hY (y : Stream) : ∀ᵐ ω ∂μ I, ω ∈ A → ((ω,y) ∈ E ↔ (ω,y) ∈ F) := by
    let e : Sample I → Sample I × Stream := fun ω => (ω,y)
    have hPair : Measurable e := measurable_id.prodMk measurable_const
    have hEy := hE.preimage hPair
    have hFy := hF.preimage hPair
    have hEm : (measurableBinaryName (fun _ => y) measurable_const ∈ᴮ namedBinarySection E hE) = ofSet (e ⁻¹' E) hEy :=
      namedBinarySection_mem_measuredPoint E hE (fun _ => y) measurable_const
    have hFm : (measurableBinaryName (fun _ => y) measurable_const ∈ᴮ namedBinarySection F hF) = ofSet (e ⁻¹' F) hFy :=
      namedBinarySection_mem_measuredPoint F hF (fun _ => y) measurable_const
    have hEF : (ofSet (A ∩ e ⁻¹' E) (hA.inter hEy) : Algebra I) ≤ ofSet (e ⁻¹' F) hFy := by
      rw [ofSet_inter hA hEy,← hEm,← hFm]
      exact (le_inf (inf_le_left.trans he) inf_le_right).trans (bSet.B_ext_mem_right _ _)
    have hFE : (ofSet (A ∩ e ⁻¹' F) (hA.inter hFy) : Algebra I) ≤ ofSet (e ⁻¹' E) hEy := by
      rw [ofSet_inter hA hFy,← hEm,← hFm]
      exact (le_inf (inf_le_left.trans (bSet.bv_symm he)) inf_le_right).trans (bSet.B_ext_mem_right _ _)
    filter_upwards [(ofSet_le_iff _ _).mp hEF,(ofSet_le_iff _ _).mp hFE] with ω hForward hBackward hω
    exact ⟨fun h => hForward ⟨hω,h⟩,fun h => hBackward ⟨hω,h⟩⟩
  have hMeas : MeasurableSet {p : Sample I × Stream | p.1 ∈ A → (p ∈ E ↔ p ∈ F)} := by
    have heq : {p : Sample I × Stream | p.1 ∈ A → (p ∈ E ↔ p ∈ F)} =
        Prod.fst ⁻¹' Aᶜ ∪ ((E ∩ F) ∪ (Eᶜ ∩ Fᶜ)) := by
      ext p
      simp only [mem_setOf_eq,mem_union,mem_preimage,mem_compl_iff,mem_inter_iff]
      tauto
    rw [heq]
    exact (hA.compl.preimage measurable_fst).union ((hE.inter hF).union (hE.compl.inter hF.compl))
  have hX := (Measure.ae_ae_comm (μ := μ I) (ν := fairBinaryRealMeasure) hMeas).mpr (ae_of_all _ hY)
  filter_upwards [hX] with ω hω hm
  exact hω.mono (fun _ ht => propext (ht hm))

theorem measuredCut_eq_of_ae_on {I : Type} (f g : Sample I → ℝ)
    (hf : Measurable f) (hg : Measurable g) {A : Set (Sample I)} (hA : MeasurableSet A)
    (he : ∀ᵐ ω ∂μ I, ω ∈ A → f ω = g ω) :
    (ofSet A hA : Algebra I) ≤ measurableRationalCutName f hf =ᴮ measurableRationalCutName g hg := by
  let Γ : Algebra I := ofSet A hA
  let F := measurableRationalCutName f hf
  let G := measurableRationalCutName g hg
  have hF : Γ ≤ F ⊆ᴮ rationalNameCarrier I := le_top.trans (measurableRationalCutName_subset f hf)
  have hG : Γ ≤ G ⊆ᴮ rationalNameCarrier I := le_top.trans (measurableRationalCutName_subset g hg)
  have tagDir (u v : Sample I → ℝ) (hu : Measurable u) (hv : Measurable v)
      (huv : ∀ᵐ ω ∂μ I, ω ∈ A → u ω = v ω) (q : ℚ) :
      Γ ≤ (rationalNameTag q ∈ᴮ measurableRationalCutName u hu) ⟹ (rationalNameTag q ∈ᴮ measurableRationalCutName v hv) := by
    rw [← deduction,measurableRationalCutName_mem_tag,measurableRationalCutName_mem_tag]
    change (ofSet A hA : Algebra I) ⊓ _ ≤ _
    rw [← ofSet_inter]
    apply (ofSet_le_iff _ _).mpr
    filter_upwards [huv] with ω h hω
    change (q : ℝ) < v ω
    rw [← h hω.1]
    exact hω.2
  have ofTags {C D : Name I} (hC : Γ ≤ C ⊆ᴮ rationalNameCarrier I)
      (hP : ∀ q : ℚ, Γ ≤ (rationalNameTag q ∈ᴮ C) ⟹ (rationalNameTag q ∈ᴮ D)) : Γ ≤ C ⊆ᴮ D := by
    have hQ : Γ ≤ ⨅ q : Name I, (q ∈ᴮ rationalNameCarrier I) ⟹ ((q ∈ᴮ C) ⟹ (q ∈ᴮ D)) := by
      have hAll := rationalNameCarrier_all (I := I) (fun q : Name I => (q ∈ᴮ C) ⟹ (q ∈ᴮ D))
        (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_left) (h₂ := bSet.B_ext_mem_left))
      exact (le_iInf hP).trans_eq hAll.symm
    rw [bSet.subset_unfold']
    apply le_iInf
    intro q
    rw [← deduction]
    have hq : Γ ⊓ (q ∈ᴮ C) ≤ q ∈ᴮ rationalNameCarrier I := bSet.mem_of_mem_subset (inf_le_left.trans hC) inf_le_right
    have hh := (le_inf (inf_le_left.trans (hQ.trans (iInf_le _ q))) hq).trans bv_imp_elim
    exact (le_inf hh inf_le_right).trans bv_imp_elim
  exact bSet.subset_ext (ofTags hF (tagDir f g hf hg he))
    (ofTags hG (tagDir g f hg hf (he.mono (fun _ h hω => (h hω).symm))))

/-- Probability is well defined on named events: equality of the actual
sets of binary reals forces equality of their probability cuts on that
same condition. Both directions of Fubini are used on measurable sections. -/
theorem namedBinarySectionProbability_congr {I : Type} {E F : Set (Sample I × Stream)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) {Γ : Algebra I}
    (he : Γ ≤ namedBinarySection E hE =ᴮ namedBinarySection F hF) :
    Γ ≤ namedBinarySectionProbability E hE =ᴮ namedBinarySectionProbability F hF := by
  obtain ⟨A,hA,hRep⟩ := Γ.property
  have hG : (ofSet A hA : Algebra I) = Γ := Subtype.ext hRep
  rw [← hG]
  apply measuredCut_eq_of_ae_on (sectionProbability E) (sectionProbability F)
  filter_upwards [namedSection_ae_eq_on hA hE hF (hG.le.trans he)] with ω h hω
  exact congrArg ENNReal.toReal (measure_congr (h hω))

abbrev SectionData (I : Type) := {E : Set (Sample I × Stream) // MeasurableSet E}

/-- The actual internal family of sets admitting a measurable section
representation. -/
def measuredSectionFamily (I : Type) : Name I :=
  bSet.check'' (fun E : SectionData I => namedBinarySection E.val E.property)

/-- The functional graph from represented events to their fair probabilities. -/
def measuredSectionProbabilityGraph (I : Type) : Name I :=
  bSet.check'' (fun E : SectionData I =>
    bSet.pair (namedBinarySection E.val E.property) (namedBinarySectionProbability E.val E.property))

theorem measuredSectionProbabilityGraph_mem {I : Type} (E : SectionData I) :
    (⊤ : Algebra I) ≤ bSet.pair (namedBinarySection E.val E.property) (namedBinarySectionProbability E.val E.property) ∈ᴮ
      measuredSectionProbabilityGraph I := bSet.mem_mk' (measuredSectionProbabilityGraph I) E

private theorem measuredSectionProbabilityGraph_mem_iff {I : Type} (A p : Name I) :
    (bSet.pair A p ∈ᴮ measuredSectionProbabilityGraph I) = ⨆ E : SectionData I,
      bSet.pair A p =ᴮ bSet.pair (namedBinarySection E.val E.property) (namedBinarySectionProbability E.val E.property) := by
  rw [bSet.mem_unfold]
  change (⨆ E : SectionData I, (⊤ : Algebra I) ⊓ (bSet.pair A p =ᴮ
    bSet.pair (namedBinarySection E.val E.property) (namedBinarySectionProbability E.val E.property))) = _
  simp only [top_inf_eq]

theorem measuredSectionProbabilityGraph_is_func (I : Type) : (⊤ : Algebra I) ≤ bSet.is_func (measuredSectionProbabilityGraph I) := by
  apply le_iInf
  intro A
  apply le_iInf
  intro C
  apply le_iInf
  intro p
  apply le_iInf
  intro q
  rw [← deduction,top_inf_eq,← deduction]
  simp only [measuredSectionProbabilityGraph_mem_iff]
  rw [iSup_inf_eq',iSup_inf_eq']
  apply iSup_le
  intro E
  rw [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro F
  let Δ := (((bSet.pair A p =ᴮ bSet.pair (namedBinarySection E.val E.property) (namedBinarySectionProbability E.val E.property)) ⊓
    (bSet.pair C q =ᴮ bSet.pair (namedBinarySection F.val F.property) (namedBinarySectionProbability F.val F.property))) ⊓
    (A =ᴮ C))
  have hA : Δ ≤ A =ᴮ namedBinarySection E.val E.property := (inf_le_left.trans inf_le_left).trans bSet.eq_of_eq_pair_left
  have hC : Δ ≤ C =ᴮ namedBinarySection F.val F.property := (inf_le_left.trans inf_le_right).trans bSet.eq_of_eq_pair_left
  have hp : Δ ≤ p =ᴮ namedBinarySectionProbability E.val E.property := (inf_le_left.trans inf_le_left).trans bSet.eq_of_eq_pair_right
  have hq : Δ ≤ q =ᴮ namedBinarySectionProbability F.val F.property := (inf_le_left.trans inf_le_right).trans bSet.eq_of_eq_pair_right
  have hSets := bSet.bv_trans (bSet.bv_symm hA) (bSet.bv_trans inf_le_right hC)
  exact bSet.bv_trans hp (bSet.bv_trans (namedBinarySectionProbability_congr E.property F.property hSets) (bSet.bv_symm hq))

theorem namedBinarySection_subset {I : Type} (E : SectionData I) :
    (⊤ : Algebra I) ≤ namedBinarySection E.val E.property ⊆ᴮ binaryCarrier I := bSet.subset.mk_subset

theorem namedBinarySection_empty (I : Type) :
    (namedBinarySection (∅ : Set (Sample I × Stream)) MeasurableSet.empty =ᴮ (∅ : Name I)) = ⊤ := by
  apply le_antisymm le_top
  apply bSet.subset_ext _ bSet.empty_subset
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction,namedBinarySection_mem,sectionEvalValue]
  simp only [preimage_empty,ofSet_empty,inf_bot_eq,bot_le]

theorem namedBinarySection_compl_mem {I : Type} (E : SectionData I) (z : Name I) :
    (z ∈ᴮ namedBinarySection E.valᶜ E.property.compl) =
      (z ∈ᴮ binaryCarrier I) ⊓ (z ∈ᴮ namedBinarySection E.val E.property)ᶜ := by
  have hEval : sectionEvalValue E.valᶜ E.property.compl z = (sectionEvalValue E.val E.property z)ᶜ :=
    ofSet_compl (E.property.preimage (measurable_id.prodMk (readName_measurable z)))
  rw [namedBinarySection_mem,namedBinarySection_mem,hEval,compl_inf]
  simp [inf_sup_left]

/-- Measurable countable gluing of named sections. Each event gate can be
active on an arbitrary measurable set of forcing samples. -/
theorem namedBinarySection_gated_union_mem {I J : Type} [Countable J] (A : J → Set (Sample I))
    (hA : ∀ j, MeasurableSet (A j)) (E : J → SectionData I) (z : Name I) :
    (z ∈ᴮ namedBinarySection (⋃ j, (Prod.fst ⁻¹' A j) ∩ (E j).val)
      (MeasurableSet.iUnion fun j => ((hA j).preimage measurable_fst).inter (E j).property)) =
      ⨆ j, (ofSet (A j) (hA j) : Algebra I) ⊓ (z ∈ᴮ namedBinarySection (E j).val (E j).property) := by
  let read (ω : Sample I) := (ω,readName z ω)
  have hRead : Measurable read := measurable_id.prodMk (readName_measurable z)
  have hEvent (j : J) : MeasurableSet (A j ∩ read ⁻¹' (E j).val) := (hA j).inter ((E j).property.preimage hRead)
  have hRewrite : read ⁻¹' (⋃ j, (Prod.fst ⁻¹' A j) ∩ (E j).val) = ⋃ j, A j ∩ read ⁻¹' (E j).val := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,read]
  simp only [namedBinarySection_mem,sectionEvalValue]
  change (z ∈ᴮ binaryCarrier I) ⊓ ofSet (read ⁻¹' _) _ = _
  rw [ofSet_congr hRewrite _ (MeasurableSet.iUnion hEvent),ofSet_iUnion _ hEvent,inf_iSup_eq']
  refine iSup_congr fun j => ?_
  rw [ofSet_inter (hA j) ((E j).property.preimage hRead)]
  ac_rfl

theorem namedBinarySection_union_mem {I J : Type} [Countable J] (E : J → SectionData I) (z : Name I) :
    (z ∈ᴮ namedBinarySection (⋃ j, (E j).val) (MeasurableSet.iUnion fun j => (E j).property)) =
      ⨆ j, z ∈ᴮ namedBinarySection (E j).val (E j).property := by
  simpa only [preimage_univ,univ_inter,ofSet_univ,top_inf_eq] using
    namedBinarySection_gated_union_mem (I := I) (fun _ : J => Set.univ) (fun _ => MeasurableSet.univ) E z

theorem measuredSectionFamily_represents {I : Type} {Γ : Algebra I} {U : Name I}
    (hU : Γ ≤ U ∈ᴮ measuredSectionFamily I) : ∃ E : SectionData I, Γ ≤ U =ᴮ namedBinarySection E.val E.property := by
  have hAct (E : SectionData I) : ∃ A : Set (Sample I), ∃ hA : MeasurableSet A,
      (ofSet A hA : Algebra I) = (U =ᴮ namedBinarySection E.val E.property) := by
    obtain ⟨A,hA,hEq⟩ := (U =ᴮ namedBinarySection E.val E.property).property
    exact ⟨A,hA,Subtype.ext hEq⟩
  choose box hBox hMatch using hAct
  have hC (A : Set (Sample I)) (hA : A ∈ Set.range box) : MeasurableSet A := by
    obtain ⟨E,rfl⟩ := hA
    exact hBox E
  obtain ⟨D,hDC,hD,hCovered⟩ := (μ I).exists_ae_subset_biUnion_countable hC
  letI : Countable D := hD.to_subtype
  choose e he using fun d : D => hDC d.property
  let E : SectionData I := ⟨⋃ d : D, (Prod.fst ⁻¹' box (e d)) ∩ (e d).val,
    MeasurableSet.iUnion fun d => ((hBox (e d)).preimage measurable_fst).inter (e d).property⟩
  have hUnion : (⋃ d : D, box (e d)) = ⋃₀ D := by
    ext ω
    constructor
    · intro h
      obtain ⟨d,hd⟩ := mem_iUnion.mp h
      exact mem_sUnion.mpr ⟨d.val,d.property,he d ▸ hd⟩
    · intro h
      obtain ⟨d,hd,hω⟩ := mem_sUnion.mp h
      exact mem_iUnion.mpr ⟨⟨d,hd⟩,(he ⟨d,hd⟩).symm ▸ hω⟩
  have hΓ : Γ ≤ ⨆ d : D, (ofSet (box (e d)) (hBox (e d)) : Algebra I) := by
    rw [bSet.mem_unfold] at hU
    change Γ ≤ ⨆ A : SectionData I, (⊤ : Algebra I) ⊓ (U =ᴮ namedBinarySection A.val A.property) at hU
    simp only [top_inf_eq] at hU
    refine hU.trans (iSup_le fun A => ?_)
    rw [← hMatch A,← ofSet_iUnion]
    apply (ofSet_le_iff _ _).mpr
    rw [hUnion]
    exact hCovered (box A) ⟨A,rfl⟩
  have hMembers (z : Name I) : (z ∈ᴮ namedBinarySection E.val E.property) =
      ⨆ d : D, (ofSet (box (e d)) (hBox (e d)) : Algebra I) ⊓ (z ∈ᴮ namedBinarySection (e d).val (e d).property) :=
    namedBinarySection_gated_union_mem (fun d : D => box (e d)) (fun d => hBox (e d)) e z
  refine ⟨E,bSet.subset_ext ?_ ?_⟩
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,hMembers]
    refine (le_inf le_rfl (inf_le_left.trans hΓ)).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro d
    apply le_iSup_of_le d
    refine le_inf inf_le_right ?_
    have hEq : (Γ ⊓ (z ∈ᴮ U)) ⊓ (ofSet (box (e d)) (hBox (e d)) : Algebra I) ≤
        U =ᴮ namedBinarySection (e d).val (e d).property := inf_le_right.trans (hMatch (e d)).le
    exact bSet.mem_congr bSet.bv_refl hEq (inf_le_left.trans inf_le_right)
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,hMembers,inf_iSup_eq']
    apply iSup_le
    intro d
    have heq : Γ ⊓ ((ofSet (box (e d)) (hBox (e d)) : Algebra I) ⊓
        (z ∈ᴮ namedBinarySection (e d).val (e d).property)) ≤ U =ᴮ namedBinarySection (e d).val (e d).property :=
      inf_le_right.trans (inf_le_left.trans (hMatch (e d)).le)
    exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm heq) (inf_le_right.trans inf_le_right)

theorem namedBinarySection_inter_mem {I : Type} (E F : SectionData I) (z : Name I) :
    (z ∈ᴮ namedBinarySection (E.val ∩ F.val) (E.property.inter F.property)) =
      (z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection F.val F.property) := by
  simp only [namedBinarySection_mem]
  have hEval : sectionEvalValue (E.val ∩ F.val) (E.property.inter F.property) z =
      sectionEvalValue E.val E.property z ⊓ sectionEvalValue F.val F.property z :=
    ofSet_inter (E.property.preimage (measurable_id.prodMk (readName_measurable z)))
      (F.property.preimage (measurable_id.prodMk (readName_measurable z)))
  rw [hEval]
  ac_rfl

/-- The empty and full events have probability zero and one respectively. -/
theorem namedBinarySectionProbability_unit (I : Type) :
    let zero : Sample I → ℝ := fun _ => 0
    let one : Sample I → ℝ := fun _ => 1
    namedBinarySectionProbability (∅ : Set (Sample I × Stream)) MeasurableSet.empty =
        measurableRationalCutName zero measurable_const ∧
      namedBinarySectionProbability (univ : Set (Sample I × Stream)) MeasurableSet.univ =
        measurableRationalCutName one measurable_const := by
  have h0 : sectionProbability (∅ : Set (Sample I × Stream)) = (fun _ => (0:ℝ)) := by
    funext ω
    simp [sectionProbability,measureReal_def]
  have h1 : sectionProbability (univ : Set (Sample I × Stream)) = (fun _ => (1:ℝ)) := by
    funext ω
    simp [sectionProbability,measureReal_def]
  constructor
  · unfold namedBinarySectionProbability
    congr 1
  · unfold namedBinarySectionProbability
    congr 1

private theorem namedBinarySection_pair_ae_disjoint {I : Type} {Γ : Algebra I}
    (E F : SectionData I) (a : Set (Sample I)) (ha : MeasurableSet a) (hRep : (ofSet a ha : Algebra I) = Γ)
    (hd : Γ ≤ ⨅ z : Name I,
      ((z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection F.val F.property))ᶜ) :
    ∀ᵐ ω ∂μ I, ω ∈ a → AEDisjoint fairBinaryRealMeasure (Prod.mk ω ⁻¹' E.val) (Prod.mk ω ⁻¹' F.val) := by
  have hEq : Γ ≤ namedBinarySection (E.val ∩ F.val) (E.property.inter F.property) =ᴮ (∅ : Name I) := by
    apply bSet.subset_ext _ bSet.empty_subset
    rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,namedBinarySection_inter_mem]
    have h : Γ ⊓ ((z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection F.val F.property)) ≤ ⊥ :=
      bv_absurd _ inf_le_right (inf_le_left.trans (hd.trans (iInf_le _ z)))
    exact h.trans bot_le
  have h := namedSection_ae_eq_on ha (E.property.inter F.property) MeasurableSet.empty
    (bSet.bv_trans (hRep.le.trans hEq) (le_top.trans (bSet.bv_symm (namedBinarySection_empty I).ge)))
  filter_upwards [h] with ω hω hm
  change fairBinaryRealMeasure ((Prod.mk ω ⁻¹' E.val) ∩ (Prod.mk ω ⁻¹' F.val)) = 0
  exact (measure_congr (hω hm)).trans (by rw [preimage_empty,measure_empty])

/-- On any Boolean condition certifying pairwise disjointness, the internal
probability cut of a union is the cut of the sum of the section probabilities.
The events and their probabilities are named here; no pointwise disjointness
of their external representatives is assumed. -/
theorem namedBinarySectionProbability_countable_additive {I : Type} {Γ : Algebra I} (E : ℕ → SectionData I)
    (hd : ∀ i j, i ≠ j → Γ ≤ ⨅ z : Name I,
      ((z ∈ᴮ namedBinarySection (E i).val (E i).property) ⊓ (z ∈ᴮ namedBinarySection (E j).val (E j).property))ᶜ) :
    let sum := fun ω : Sample I => (∑' n, fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E n).val)).toReal
    ∃ hs : Measurable sum,
      Γ ≤ namedBinarySectionProbability (⋃ n, (E n).val) (MeasurableSet.iUnion fun n => (E n).property) =ᴮ
        measurableRationalCutName sum hs := by
  let sum := fun ω : Sample I => (∑' n, fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E n).val)).toReal
  have hs : Measurable sum := (Measurable.ennreal_tsum fun n => measurable_measure_prodMk_left (E n).property).ennreal_toReal
  refine ⟨hs,?_⟩
  obtain ⟨a,ha,he⟩ := Γ.property
  have hRep : (ofSet a ha : Algebra I) = Γ := Subtype.ext he
  rw [← hRep]
  apply measuredCut_eq_of_ae_on (sectionProbability _ ) sum _ hs
  have h (i j : ℕ) : ∀ᵐ ω ∂μ I, ω ∈ a → i ≠ j →
      AEDisjoint fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E i).val) (Prod.mk ω ⁻¹' (E j).val) := by
    by_cases hij : i = j
    · exact ae_of_all _ (fun _ _ h => (h hij).elim)
    · exact (namedBinarySection_pair_ae_disjoint (E i) (E j) a ha hRep (hd i j hij)).mono (fun _ h ha _ => h ha)
  have hAll := ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))
  filter_upwards [hAll] with ω hω haω
  have hp : Pairwise (fun i j : ℕ => AEDisjoint fairBinaryRealMeasure
      (Prod.mk ω ⁻¹' (E i).val) (Prod.mk ω ⁻¹' (E j).val)) :=
    fun i j hij => hω i j haω hij
  change (fairBinaryRealMeasure (Prod.mk ω ⁻¹' ⋃ n, (E n).val)).toReal = _
  rw [preimage_iUnion,measure_iUnion₀ hp (fun i => ((E i).property.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet)]

/-- A valid internal cylinder null witness gives probability zero in the
named fair probability graph. This applies on the entire Boolean condition
certifying nullity, with no requirement of pointwise null sections. -/
theorem namedBinarySectionProbability_zero_of_codedNull {I : Type} {Γ : Algebra I} (E : SectionData I)
    (hNull : Γ ≤ randomCodedNull (namedBinarySection E.val E.property)) :
    Γ ≤ namedBinarySectionProbability E.val E.property =ᴮ
      measurableRationalCutName (fun _ : Sample I => (0:ℝ)) measurable_const := by
  let N := namedBinarySection E.val E.property
  let good (c : Name I) := randomNullCodeValid c ⊓ ⨅ z : Name I, (z ∈ᴮ N) ⟹ randomNullCodeCovers c z
  have hExt : bSet.B_ext good := bSet.B_ext_inf randomNullCodeValid_congr (bSet.B_ext_iInf (h := fun z =>
    bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := randomNullCodeCovers_congr z)))
  obtain ⟨c,hc⟩ := bSet.exists_convert (ϕ := good) hNull hExt
  obtain ⟨read,hRead,hBits⟩ := exists_reading_of_name c
  obtain ⟨A,hA,hRep⟩ := Γ.property
  have hState : (ofSet A hA : Algebra I) = Γ := Subtype.ext hRep
  have hAEValid : ∀ᵐ ω ∂μ I, ω ∈ A → BinaryCoverValid (read ω) := by
    have he := ofSet_binaryCoverValidValue read hRead hBits
    have hValid : (ofSet A hA : Algebra I) ≤ ofSet _ (measurableSet_binaryCoverValid.preimage hRead) :=
      hState.le.trans ((hc.trans inf_le_left).trans_eq he.symm)
    exact (ofSet_le_iff _ _).mp hValid
  have hCov (y : Stream) : ∀ᵐ ω ∂μ I, ω ∈ A → (ω,y) ∈ E.val → y ∈ binaryCoveredSet (read ω) := by
    let z := measurableBinaryName (fun _ : Sample I => y) measurable_const
    let point : Sample I → Sample I × Stream := fun ω => (ω,y)
    have hp : Measurable point := measurable_id.prodMk measurable_const
    let W := point ⁻¹' E.val
    have hW : MeasurableSet W := E.property.preimage hp
    have hMem : (z ∈ᴮ N) = ofSet W hW :=
      namedBinarySection_mem_measuredPoint E.val E.property (fun _ => y) measurable_const
    have hReadZ := measurableBinaryName_reads (fun _ : Sample I => y) measurable_const
    have hOut := ofSet_binaryCoveredValue read (fun _ : Sample I => y) hRead measurable_const hBits hReadZ
    have hCover : Γ ⊓ (z ∈ᴮ N) ≤ randomNullCodeCovers c z :=
      (le_inf (inf_le_left.trans ((hc.trans inf_le_right).trans (iInf_le _ z))) inf_le_right).trans bv_imp_elim
    let covered := {ω : Sample I | y ∈ binaryCoveredSet (read ω)}
    have hCovered : MeasurableSet covered :=
      measurableSet_binaryCoveredSet_joint.preimage (hRead.prodMk measurable_const)
    have hIncl : (ofSet (A ∩ W) (hA.inter hW) : Algebra I) ≤ ofSet covered hCovered := by
      rw [ofSet_inter hA hW,hState,← hMem,hOut]
      exact hCover
    exact ((ofSet_le_iff _ _).mp hIncl).mono (fun _ h ha he => h ⟨ha,he⟩)
  have hSet : MeasurableSet {p : Sample I × Stream | p.1 ∈ A → p ∈ E.val → p.2 ∈ binaryCoveredSet (read p.1)} := by
    have hNamed : MeasurableSet {p : Sample I × Stream | p.2 ∈ binaryCoveredSet (read p.1)} :=
      measurableSet_binaryCoveredSet_joint.preimage ((hRead.comp measurable_fst).prodMk measurable_snd)
    have he : {p : Sample I × Stream | p.1 ∈ A → p ∈ E.val → p.2 ∈ binaryCoveredSet (read p.1)} =
        (Prod.fst ⁻¹' A ∩ E.val)ᶜ ∪ {p | p.2 ∈ binaryCoveredSet (read p.1)} := by
      ext p
      simp only [mem_setOf_eq,mem_union,mem_compl_iff,mem_inter_iff,mem_preimage]
      tauto
    rw [he]
    exact ((hA.preimage measurable_fst).inter E.property).compl.union hNamed
  have hFubini := (Measure.ae_ae_comm (μ := μ I) (ν := fairBinaryRealMeasure) hSet).mpr (ae_of_all _ hCov)
  rw [← hState]
  apply measuredCut_eq_of_ae_on (sectionProbability E.val) (fun _ => 0) _ measurable_const
  filter_upwards [hAEValid,hFubini] with ω hGood hω ha
  have hsub : Prod.mk ω ⁻¹' E.val ≤ᵐ[fairBinaryRealMeasure] binaryCoveredSet (read ω) :=
    hω.mono (fun _ h => h ha)
  have hZero : fairBinaryRealMeasure (Prod.mk ω ⁻¹' E.val) = 0 :=
    le_antisymm ((measure_mono_ae hsub).trans_eq (measure_binaryCoveredSet_eq_zero_of_valid (hGood ha))) bot_le
  simp [sectionProbability,measureReal_def,hZero]

/-- The probability is unambiguous modulo an internally coded null symmetric
difference between two measurable section representatives. -/
theorem namedBinarySectionProbability_congr_codedNull {I : Type} {Γ : Algebra I} (E F : SectionData I)
    (hNull : Γ ≤ randomCodedNull (namedBinarySection (E.val ∆ F.val) (E.property.symmDiff F.property))) :
    Γ ≤ namedBinarySectionProbability E.val E.property =ᴮ namedBinarySectionProbability F.val F.property := by
  let diff := E.val ∆ F.val
  have hDiff : MeasurableSet diff := E.property.symmDiff F.property
  have hZero := namedBinarySectionProbability_zero_of_codedNull ⟨diff,hDiff⟩ hNull
  let p := sectionProbability diff
  have hp := sectionProbability_measurable hDiff
  have hReal : Γ ≤ ofSet {ω : Sample I | p ω = 0} (measurableSet_eq_fun hp measurable_const) :=
    hZero.trans (measurableRationalCutName_eq_le p (fun _ => 0) hp measurable_const)
  obtain ⟨A,hA,hRep⟩ := Γ.property
  have he : (ofSet A hA : Algebra I) = Γ := Subtype.ext hRep
  have hAE : ∀ᵐ ω ∂μ I, ω ∈ A → p ω = 0 := (ofSet_le_iff _ _).mp (he.le.trans hReal)
  rw [← he]
  apply measuredCut_eq_of_ae_on (sectionProbability E.val) (sectionProbability F.val) _ _
  filter_upwards [hAE] with ω h aω
  have hzero : fairBinaryRealMeasure (Prod.mk ω ⁻¹' diff) = 0 := by
    have hfin := (measure_ne_top fairBinaryRealMeasure (Prod.mk ω ⁻¹' diff))
    exact ((ENNReal.toReal_eq_zero_iff _).mp (h aω)).resolve_right hfin
  have hs : Prod.mk ω ⁻¹' E.val =ᵐ[fairBinaryRealMeasure] Prod.mk ω ⁻¹' F.val :=
    measure_symmDiff_eq_zero_iff.mp hzero
  exact congrArg ENNReal.toReal (measure_congr hs)

#print axioms namedBinarySection_mem_measuredPoint
#print axioms namedBinarySectionProbability_isDedekind
#print axioms namedBinarySectionProbability_congr
#print axioms measuredSectionProbabilityGraph_is_func
#print axioms measuredSectionFamily_represents
#print axioms namedBinarySectionProbability_countable_additive
#print axioms namedBinarySectionProbability_zero_of_codedNull
#print axioms namedBinarySectionProbability_congr_codedNull

end A4Probability
