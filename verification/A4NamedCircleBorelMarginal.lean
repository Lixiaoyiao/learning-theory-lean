import A4NamedCircleBorelPresentation
import A4NamedCircleProductProbabilityBorel
import A4NamedBinaryNullUnions

/-! The named marked-circle Borel algebra is seen by the genuine
binary decoder and the existing shared marginal. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4Probability A4RationalCovers A4Borel A4CH
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def nativeCircleTest : ℕ ⊕ ℚ → Set Input
  | .inl n => {x | x.1.val = n}
  | .inr q => {x | (q : ℝ) < realRepresentative x.2}

private theorem nativeCircleTest_measurable (a : ℕ ⊕ ℚ) : MeasurableSet (nativeCircleTest a) := by
  cases a with
  | inl n => exact ((measurable_of_countable Fin.val).comp measurable_fst) (measurableSet_singleton n)
  | inr q => exact measurableSet_Ioi.preimage (realRepresentative_embedding.measurable.comp measurable_snd)

private theorem namedMarkedCircleInput_test {I : Type} (f : Sample I → Input) (hf : Measurable f)
    (a : ℕ ⊕ ℚ) :
    (namedMarkedCircleInput f hf ∈ᴮ circleTaggedTest I 3 a) =
      (ofSet (f ⁻¹' nativeCircleTest a) ((nativeCircleTest_measurable a).preimage hf) : B I) := by
  let t := tagName (fun ω => (f ω).1.val) ((measurable_of_countable Fin.val).comp (measurable_fst.comp hf))
  let p := namedCircleParam (fun ω => (f ω).2) (measurable_snd.comp hf)
  have ht : (⊤ : B I) ≤ t ∈ᴮ finiteTagCarrier I 3 := tagName_mem_of_range _ _ (fun ω => (f ω).1.isLt)
  have hp : (⊤ : B I) ≤ p ∈ᴮ circleParamSpace I := namedCircleParam_mem _ _
  change (bSet.pair t p ∈ᴮ circleTaggedTest I 3 a) = _
  cases a with
  | inl n =>
    let E := namedRelativeInter (finiteTagCarrier I 3) (finiteTagCarrier I 3) ({bSet.of_nat n} : Name I)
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
    change (bSet.pair t p ∈ᴮ bSet.prod (finiteTagCarrier I 3) (circleRationalSlice I q)) = _
    rw [show (bSet.pair t p ∈ᴮ bSet.prod (finiteTagCarrier I 3) (circleRationalSlice I q)) =
      (p ∈ᴮ circleRationalSlice I q) from
      le_antisymm (bSet.mem_right_of_prod_mem le_rfl) (bSet.prod_mem (le_top.trans ht) le_rfl),
      circleRationalSlice_mem,top_le_iff.mp hp,top_inf_eq]
    unfold p namedCircleParam
    rw [measurableRationalCutName_mem_tag]
    rfl

/-- Each explicit marked-circle generator pulls back to the genuine
internal binary Borel algebra. -/
theorem markedCircleTestPreimage_borel {I : Type} (a : ℕ ⊕ ℚ) :
    (⊤ : B I) ≤ markedCirclePreimage (circleTaggedTest I 3 a) ∈ᴮ binaryBorel I := by
  let C := circleTaggedTest I 3 a
  let E : SectionData I := ⟨Prod.snd ⁻¹' (fairMarkedCircle ⁻¹' nativeCircleTest a),
    ((nativeCircleTest_measurable a).preimage fairMarkedCircle_measurePreserving.measurable).preimage measurable_snd⟩
  have he : (⊤ : B I) ≤ markedCirclePreimage C =ᴮ namedBinarySection E.val E.property := by
    apply namedBinarySection_eq_of_measuredPoint_membership _ E bSet.preimage_subset
    intro f hf
    rw [top_inf_eq,top_inf_eq]
    change (measurableBinaryName f hf ∈ᴮ markedCirclePreimage C) = _
    rw [show (measurableBinaryName f hf ∈ᴮ markedCirclePreimage C) =
      (namedMarkedCircleInput (fairMarkedCircle ∘ f) (fairMarkedCircle_measurePreserving.measurable.comp hf) ∈ᴮ C) from
      markedCirclePreimage_mem_reading C ⟨f,hf⟩,namedMarkedCircleInput_test,namedBinarySection_mem_measuredPoint]
    rfl
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (namedBinarySection_mem_binaryBorel E)

private theorem circleMarkedPreimage_empty (I : Type) :
    (⊤ : B I) ≤ markedCirclePreimage (∅ : Name I) =ᴮ (∅ : Name I) := by
  apply namedEvent_eq_of_mem
  intro z
  rw [markedCirclePreimage_mem]
  have h (x : Name I) : (x ∈ᴮ (∅ : Name I)) = (⊥ : B I) := le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
  simp only [h,bot_inf_eq,inf_bot_eq,iSup_const]

private theorem circleMarkedPreimage_relComp (I : Type) (U : Name I) :
    (⊤ : B I) ≤ markedCirclePreimage (namedRelativeComplement (markedCircleInputCarrier I) U) =ᴮ
      namedRelativeComplement (binaryCarrier I) (markedCirclePreimage U) := by
  apply namedEvent_eq_of_mem
  intro z
  let decoder := markedCircleDecodeGraph I
  let D := z ∈ᴮ binaryCarrier I
  obtain ⟨y,hy,hGraph⟩ := namedFunction_value_exists
    (le_top.trans (markedCircleDecodeGraph_is_function I)) (show D ≤ z ∈ᴮ binaryCarrier I from le_rfl)
  have eval (S : Name I) : (z ∈ᴮ markedCirclePreimage S) = D ⊓ (y ∈ᴮ S) := by
    rw [markedCirclePreimage_mem]
    apply le_antisymm
    · refine le_inf inf_le_left ?_
      change D ⊓ (⨆ a : Name I, (a ∈ᴮ S) ⊓ (bSet.pair z a ∈ᴮ decoder)) ≤ _
      rw [inf_iSup_eq']
      apply iSup_le
      intro a
      have hEq : D ⊓ ((a ∈ᴮ S) ⊓ (bSet.pair z a ∈ᴮ decoder)) ≤ a =ᴮ y := bSet.eq_of_is_func_of_eq
        (le_top.trans ((markedCircleDecodeGraph_is_function I).trans (inf_le_left.trans inf_le_left)))
        bSet.bv_refl (inf_le_right.trans inf_le_right) (inf_le_left.trans hGraph)
      exact bSet.mem_congr hEq bSet.bv_refl (inf_le_right.trans inf_le_left)
    · exact le_inf inf_le_left (le_iSup_of_le y (le_inf inf_le_right (inf_le_left.trans hGraph)))
  simp only [top_inf_eq,eval,namedRelativeComplement_mem]
  rw [← inf_assoc,inf_eq_left.mpr hy,compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]

private theorem circleMarkedPreimage_union (I : Type) (E : ℕ → Name I) :
    (⊤ : B I) ≤ markedCirclePreimage (namedIndexedUnion E) =ᴮ
      namedIndexedUnion (fun i => markedCirclePreimage (E i)) := by
  have h : (⊤ : B I) ≤ namedIndexedUnion E =ᴮ namedFamilyUnion E := by
    apply namedEvent_eq_of_mem
    intro z
    rw [namedIndexedUnion_mem,namedFamilyUnion_mem]
  apply bSet.bv_trans (markedCirclePreimage_congr h)
  apply namedEvent_eq_of_mem
  intro z
  rw [namedIndexedUnion_mem]
  exact congrArg (fun x => (⊤ : B I) ⊓ x) (binaryDecoderPreimage_namedFamilyUnion_mem (markedCircleDecodeGraph I) E z)

private def circleBorelPullbackFamily (I : Type) : Name I :=
  let A := bSet.bv_powerset (markedCircleInputCarrier I)
  bSet.subset.mk (u := A) (fun i => markedCirclePreimage (A.func i) ∈ᴮ binaryBorel I)

private theorem circleBorelPullbackFamily_mem {I : Type} (U : Name I) :
    (U ∈ᴮ circleBorelPullbackFamily I) = (U ∈ᴮ bSet.bv_powerset (markedCircleInputCarrier I)) ⊓
      (markedCirclePreimage U ∈ᴮ binaryBorel I) :=
  comprehension_mem_value _ _ (bSet.B_ext_term _ _ bSet.B_ext_mem_left (fun h => markedCirclePreimage_congr h)) U

private theorem namedRelativeCompl_eq {B : Type} [NontrivialCompleteBooleanAlgebra B] {D : B} {S U V : bSet B}
    (hV : D ≤ relativeComplementValue S U V) : D ≤ V =ᴮ namedRelativeComplement S U := by
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    have hS : D ⊓ (z ∈ᴮ V) ≤ z ∈ᴮ S :=
      bSet.mem_of_mem_subset (inf_le_left.trans (hV.trans inf_le_left)) inf_le_right
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hS).trans bv_imp_elim
    exact le_inf hS ((le_inf (h.trans biimp_mp) inf_le_right).trans bv_imp_elim)
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    have hS : D ⊓ ((z ∈ᴮ S) ⊓ (z ∈ᴮ U)ᶜ) ≤ z ∈ᴮ S := inf_le_right.trans inf_le_left
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hS).trans bv_imp_elim
    exact (le_inf (h.trans biimp_mpr) (inf_le_right.trans inf_le_right)).trans bv_imp_elim

private theorem circleBorelPullbackFamily_sigma (I : Type) :
    (⊤ : B I) ≤ sigmaFamilyValue (markedCircleInputCarrier I) (circleBorelPullbackFamily I) := by
  let X := markedCircleInputCarrier I
  let V := circleBorelPullbackFamily I
  let Z := binaryCarrier I
  let σ := binaryBorel I
  let P := markedCirclePreimage (I := I)
  have hσ : (⊤ : B I) ≤ sigmaFamilyValue Z σ := generatedBorelName_sigmaFamily _ _
  refine le_inf (le_inf (le_inf bSet.subset.mk_subset ?_) ?_) ?_
  · rw [circleBorelPullbackFamily_mem ∅]
    exact le_inf (bSet.bv_powerset_spec.mp bSet.empty_subset)
      (bSet.mem_congr (bSet.bv_symm (circleMarkedPreimage_empty I)) bSet.bv_refl
        (hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
  · apply le_iInf
    intro U
    apply le_iInf
    intro W
    rw [← _root_.deduction]
    let D := (⊤ : B I) ⊓ ((U ∈ᴮ V) ⊓ relativeComplementValue X U W)
    have hW : D ≤ relativeComplementValue X U W := inf_le_right.trans inf_le_right
    have hU : D ≤ P U ∈ᴮ σ :=
      ((inf_le_right.trans inf_le_left : D ≤ U ∈ᴮ V).trans_eq (circleBorelPullbackFamily_mem U)).trans inf_le_right
    have hEq : D ≤ P W =ᴮ namedRelativeComplement Z (P U) :=
      bSet.bv_trans (markedCirclePreimage_congr (namedRelativeCompl_eq hW)) (le_top.trans (circleMarkedPreimage_relComp I U))
    rw [circleBorelPullbackFamily_mem W]
    exact le_inf (bSet.bv_powerset_spec.mp (hW.trans inf_le_left))
      (bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl (namedRelativeComplement_sigma (le_top.trans hσ) hU))
  · apply le_iInf
    intro f
    apply le_iInf
    intro W
    rw [← _root_.deduction]
    let D := (⊤ : B I) ⊓ (bSet.is_func' bSet.omega V f ⊓ seqUnionValue V f W)
    have hF : D ≤ bSet.is_func' bSet.omega V f := inf_le_right.trans inf_le_left
    have hU : D ≤ seqUnionValue V f W := inf_le_right.trans inf_le_right
    obtain ⟨E,hE⟩ := read_named_sequence hF
    have hE' (i : ℕ) : D ≤ (E i ∈ᴮ bSet.bv_powerset X) ⊓ (P (E i) ∈ᴮ σ) :=
      ((hE i).trans inf_le_left).trans_eq (circleBorelPullbackFamily_mem _)
    have hUe := namedSeqUnion_lookup E hE hF hU
    have hUS : D ≤ W ⊆ᴮ X := by
      apply namedEvent_subset_of_mem
      intro z
      have hz := bSet.mem_congr bSet.bv_refl (inf_le_left.trans hUe)
        (inf_le_right : D ⊓ (z ∈ᴮ W) ≤ z ∈ᴮ W)
      rw [namedIndexedUnion_mem] at hz
      refine (le_inf inf_le_left hz).trans ?_
      rw [inf_iSup_eq']
      exact iSup_le fun i => bSet.mem_of_mem_subset (inf_le_left.trans (bSet.bv_powerset_spec.mpr
        ((hE' i).trans inf_le_left))) inf_le_right
    have hePU : D ≤ P W =ᴮ namedIndexedUnion (fun i => P (E i)) :=
      bSet.bv_trans (markedCirclePreimage_congr hUe) (le_top.trans (circleMarkedPreimage_union I E))
    rw [circleBorelPullbackFamily_mem W]
    exact le_inf (bSet.bv_powerset_spec.mp hUS)
      (bSet.mem_congr (bSet.bv_symm hePU) bSet.bv_refl
        (namedIndexedUnion_sigma (fun i => P (E i)) (le_top.trans hσ) (fun i => (hE' i).trans inf_le_right)))

set_option maxHeartbeats 1700000 in
/-- On the actual internal Borel family, the shared marginal's preimage
is a genuine internal binary Borel event. -/
theorem markedCircleBorel_preimage {I : Type} {Γ : B I} {U : Name I}
    (hU : Γ ≤ U ∈ᴮ circleTaggedBorel I 3) : Γ ≤ markedCirclePreimage U ∈ᴮ binaryBorel I := by
  let C := circleTaggedGenerators I 3
  let R := circleBorelPullbackFamily I
  have hGen : Γ ≤ C ⊆ᴮ R := by
    apply namedEvent_subset_of_mem
    intro C'
    let D := Γ ⊓ (C' ∈ᴮ C)
    have hImg := bSet.mem_image_iff.mp (inf_le_right : D ≤ C' ∈ᴮ C)
    have hNat := hImg.2
    rw [omega_indexed_exists _ bSet.B_ext_pair_mem_left] at hNat
    rw [circleBorelPullbackFamily_mem C']
    refine le_inf hImg.1 ((le_inf le_rfl hNat).trans ?_)
    rw [inf_iSup_eq']
    apply iSup_le
    intro n
    let events : ℕ → Name I := fun j => circleTaggedTest I 3 ((Encodable.decode j).getD (.inl 0))
    let A := events n
    have hA : (⊤ : B I) ≤ bSet.pair (bSet.of_nat n) A ∈ᴮ circleTaggedEnumeration I 3 :=
      namedNaturalSequence_pair events n
    have hFunc : (⊤ : B I) ≤ bSet.is_func (circleTaggedEnumeration I 3) :=
      namedNaturalSequence_functional events
    have he : D ⊓ (bSet.pair (bSet.of_nat n) C' ∈ᴮ circleTaggedEnumeration I 3) ≤ C' =ᴮ A :=
      bSet.eq_of_is_func_of_eq (le_top.trans hFunc) bSet.bv_refl inf_le_right (le_top.trans hA)
    exact bSet.mem_congr (bSet.bv_symm (markedCirclePreimage_congr he)) bSet.bv_refl
      (le_top.trans (markedCircleTestPreimage_borel _))
  exact ((bSet.mem_of_mem_subset (generatedBorelName_minimal hGen
     (le_top.trans (circleBorelPullbackFamily_sigma I))) hU).trans_eq (circleBorelPullbackFamily_mem U)).trans inf_le_right

/-- Restriction of the actual completed marginal to the Borel family. -/
def markedCircleBorelProbabilityGraph (I : Type) : Name I :=
  namedGraphOfValues (circleTaggedBorel I 3) (dedekindCutSpace I)
    (fun U p => bSet.pair U p ∈ᴮ markedCircleCompletedProbabilityGraph I)

set_option maxHeartbeats 1600000 in
theorem markedCircleBorelProbabilityGraph_is_function (I : Type) :
    (⊤ : B I) ≤ bSet.is_function (circleTaggedBorel I 3) (dedekindCutSpace I) (markedCircleBorelProbabilityGraph I) := by
  apply namedGraphOfValues_is_function _ _ _ (fun _ => bSet.B_ext_pair_mem_left) (fun _ => bSet.B_ext_pair_mem_right)
  · intro U
    let D := (⊤ : B I) ⊓ (U ∈ᴮ circleTaggedBorel I 3)
    have hSub : D ≤ U ⊆ᴮ markedCircleInputCarrier I :=
      ((inf_le_right : D ≤ U ∈ᴮ circleTaggedBorel I 3).trans_eq
        (generatedBorelName_mem _ _ _)).trans inf_le_left
    have hU : D ≤ U ∈ᴮ markedCircleCompletedFamily I := (le_inf hSub
      (bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_completed I))
        (markedCircleBorel_preimage (inf_le_right : D ≤ U ∈ᴮ circleTaggedBorel I 3)))).trans_eq
          (markedCircleCompletedFamily_mem U).symm
    obtain ⟨p,hp,h⟩ := namedFunction_value_exists (le_top.trans (markedCircleCompletedProbabilityGraph_is_function I)) hU
    exact le_iSup_of_le p (le_inf hp h)
  · intro D x y z hD _ hy hz
    exact bSet.eq_of_is_func_of_eq
      (hD.trans ((markedCircleCompletedProbabilityGraph_is_function I).trans (inf_le_left.trans inf_le_left)))
      bSet.bv_refl hy hz

#print axioms markedCircleBorel_preimage
#print axioms markedCircleBorelProbabilityGraph_is_function

end A4MarkedCircle

