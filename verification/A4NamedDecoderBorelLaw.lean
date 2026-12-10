import A4NamedCircleBorelLaw

/-! Restricting a typed binary pushforward to a Borel family with
Borel pullbacks gives a normalized countably additive named law. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4RationalCovers A4Probability A4BooleanReal A4Borel A4CH
open Set MeasureTheory Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4MarkedCircle

open private nativeSectionMass_bounds from A4NamedCircleBorelLaw

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- The existing pushforward graph restricted to a specified Borel
family, using the canonical named real-cut carrier. -/
def decoderBorelProbabilityGraph {I : Type} (X σ decoder : Name I) : Name I :=
  namedGraphOfValues σ (roundedCutCarrier (B I))
    (fun U p => bSet.pair U p ∈ᴮ binaryPushforwardCompletedProbabilityGraph X decoder)

theorem decoderBorelProbabilityGraph_lookup {I : Type} (X σ decoder U p : Name I) :
    (bSet.pair U p ∈ᴮ decoderBorelProbabilityGraph X σ decoder) =
      ((U ∈ᴮ σ) ⊓ (p ∈ᴮ roundedCutCarrier (B I))) ⊓
        (bSet.pair U p ∈ᴮ binaryPushforwardCompletedProbabilityGraph X decoder) :=
  namedGraphOfValues_mem _ _ _ (fun _ => bSet.B_ext_pair_mem_left) (fun _ => bSet.B_ext_pair_mem_right) U p

private theorem decoderBorelProbabilityGraph_of_section {I : Type} {Γ : B I}
    (X σ decoder U : Name I) (E : SectionData I) (hσ : (⊤ : B I) ≤ sigmaFamilyValue X σ)
    (hU : Γ ≤ U ∈ᴮ σ)
    (hE : Γ ≤ binaryDecoderPreimage decoder U =ᴮ namedBinarySection E.val E.property) :
    Γ ≤ bSet.pair U (namedBinarySectionProbability E.val E.property) ∈ᴮ decoderBorelProbabilityGraph X σ decoder := by
  let p := namedBinarySectionProbability E.val E.property
  have hSub : Γ ≤ U ⊆ᴮ X :=
    bSet.bv_powerset_spec.mpr (bSet.mem_of_mem_subset
      (le_top.trans (hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))) hU)
  have hG := binaryPushforwardProbabilityGraph_of_represented_section X decoder U E hSub hE
  have hp : (⊤ : B I) ≤ p ∈ᴮ roundedCutCarrier (B I) := measurableRationalCut_typed_rounded _ _
  exact (le_inf (le_inf hU (le_top.trans hp)) hG).trans_eq (decoderBorelProbabilityGraph_lookup _ _ _ _ _).symm

private theorem decoderBorelProbabilityGraph_functional {I : Type} (X σ decoder : Name I)
    (hσ : (⊤ : B I) ≤ sigmaFamilyValue X σ)
    (hPre : ∀ {Γ : B I} {U : Name I}, Γ ≤ U ∈ᴮ σ → Γ ≤ binaryDecoderPreimage decoder U ∈ᴮ binaryBorel I) :
    (⊤ : B I) ≤ bSet.is_function σ (roundedCutCarrier (B I)) (decoderBorelProbabilityGraph X σ decoder) := by
  apply namedGraphOfValues_is_function _ _ _ (fun _ => bSet.B_ext_pair_mem_left) (fun _ => bSet.B_ext_pair_mem_right)
  · intro U
    let D := (⊤ : B I) ⊓ (U ∈ᴮ σ)
    have hU : D ≤ U ∈ᴮ σ := inf_le_right
    have he := bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_sections I)) (hPre hU)
    obtain ⟨E,hE⟩ := measuredSectionFamily_represents he
    have hG := decoderBorelProbabilityGraph_of_section X σ decoder U E hσ hU hE
    rw [decoderBorelProbabilityGraph_lookup] at hG
    exact le_iSup_of_le _ (le_inf (hG.trans (inf_le_left.trans inf_le_right)) (hG.trans inf_le_right))
  · intro D x y z hD _ hy hz
    exact bSet.eq_of_is_func_of_eq
      (hD.trans ((binaryPushforwardCompletedProbabilityGraph_is_function X decoder).trans
        (inf_le_left.trans inf_le_left))) bSet.bv_refl hy hz

private theorem decoderSections_disjoint {I : Type} {Γ : B I} {X decoder U V : Name I} {E F : SectionData I}
    (hFunc : (⊤ : B I) ≤ bSet.is_function (binaryCarrier I) X decoder)
    (h : Γ ≤ namedDisjointValue U V)
    (hE : Γ ≤ binaryDecoderPreimage decoder U =ᴮ namedBinarySection E.val E.property)
    (hF : Γ ≤ binaryDecoderPreimage decoder V =ᴮ namedBinarySection F.val F.property) :
    Γ ≤ namedDisjointValue (namedBinarySection E.val E.property) (namedBinarySection F.val F.property) := by
  apply le_iInf
  intro z
  rw [← _root_.deduction]
  let D := Γ ⊓ ((z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection F.val F.property))
  have hU : D ≤ z ∈ᴮ binaryDecoderPreimage decoder U :=
    bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hE)) (inf_le_right.trans inf_le_left)
  have hV : D ≤ z ∈ᴮ binaryDecoderPreimage decoder V :=
    bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hF)) (inf_le_right.trans inf_le_right)
  have point {W : Name I} (hW : D ≤ z ∈ᴮ binaryDecoderPreimage decoder W) :
      ∃ y : Name I, D ≤ (y ∈ᴮ W) ⊓ (bSet.pair z y ∈ᴮ decoder) :=
    bSet.exists_convert ((hW.trans_eq (binaryDecoderPreimage_mem decoder W z)).trans inf_le_right)
      (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  obtain ⟨u,hu⟩ := point hU
  obtain ⟨v,hv⟩ := point hV
  have he : D ≤ u =ᴮ v := bSet.eq_of_is_func_of_eq
    (le_top.trans (hFunc.trans (inf_le_left.trans inf_le_left)))
    bSet.bv_refl (hu.trans inf_le_right) (hv.trans inf_le_right)
  have hUV : D ≤ (u ∈ᴮ U) ⊓ (u ∈ᴮ V) :=
    le_inf (hu.trans inf_le_left) (bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (hv.trans inf_le_left))
  exact (le_inf (inf_le_left.trans (h.trans (iInf_le _ u))) hUV).trans bv_imp_elim

private theorem decoderSection_union {I J : Type} [Countable J] {Γ : B I} (decoder : Name I)
    (U : J → Name I) (E : J → SectionData I)
    (h : ∀ j, Γ ≤ binaryDecoderPreimage decoder (U j) =ᴮ namedBinarySection (E j).val (E j).property) :
    Γ ≤ binaryDecoderPreimage decoder (namedIndexedUnion U) =ᴮ
      namedBinarySection (⋃ j, (E j).val) (MeasurableSet.iUnion fun j => (E j).property) := by
  have he : Γ ≤ namedIndexedUnion U =ᴮ namedFamilyUnion U := by
    apply namedEvent_eq_of_mem
    intro z
    rw [namedIndexedUnion_mem,namedFamilyUnion_mem]
  apply bSet.bv_trans (binaryDecoderPreimage_congr decoder he)
  apply namedEvent_eq_of_mem
  intro z
  rw [binaryDecoderPreimage_namedFamilyUnion_mem,namedBinarySection_union_mem E,inf_iSup_eq',inf_iSup_eq']
  apply iSup_congr
  intro j
  exact le_antisymm
    (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (h j)) inf_le_right))
    (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (h j))) inf_le_right))

private theorem decoderSection_union₂ {I : Type} {Γ : B I} (decoder : Name I) {U V : Name I} {E F : SectionData I}
    (hE : Γ ≤ binaryDecoderPreimage decoder U =ᴮ namedBinarySection E.val E.property)
    (hF : Γ ≤ binaryDecoderPreimage decoder V =ᴮ namedBinarySection F.val F.property) :
    Γ ≤ binaryDecoderPreimage decoder (namedUnion₂ U V) =ᴮ
      namedBinarySection (E.val ∪ F.val) (E.property.union F.property) := by
  let U' : Bool → Name I := fun i => if i then U else V
  let E' : Bool → SectionData I := fun i => if i then E else F
  have hRep (i : Bool) : Γ ≤ binaryDecoderPreimage decoder (U' i) =ᴮ namedBinarySection (E' i).val (E' i).property := by
    cases i
    · exact hF
    · exact hE
  have hUnion : Γ ≤ namedUnion₂ U V =ᴮ namedIndexedUnion U' := by
    apply namedEvent_eq_of_mem
    intro z
    rw [namedUnion₂_mem,namedIndexedUnion_mem,iSup_bool_eq]
    simp [U']
  let U₀ : SectionData I := ⟨⋃ j, (E' j).val,MeasurableSet.iUnion fun j => (E' j).property⟩
  let V₀ : SectionData I := ⟨E.val ∪ F.val,E.property.union F.property⟩
  have hEV : U₀ = V₀ := by
    apply Subtype.ext
    change (⋃ j, (E' j).val) = E.val ∪ F.val
    rw [show (⋃ j, (E' j).val) = ⨆ j : Bool, (E' j).val from rfl,iSup_bool_eq]
    simp [E']
  have hPre : Γ ≤ binaryDecoderPreimage decoder (namedIndexedUnion U') =ᴮ
    namedBinarySection U₀.val U₀.property := decoderSection_union decoder U' E' hRep
  rw [hEV] at hPre
  exact bSet.bv_trans (binaryDecoderPreimage_congr decoder hUnion) hPre

private theorem decoderEmptyPreimage {I : Type} (decoder : Name I) :
    (⊤ : B I) ≤ binaryDecoderPreimage decoder (∅ : Name I) =ᴮ (∅ : Name I) := by
  apply namedEvent_eq_of_mem
  intro z
  rw [binaryDecoderPreimage_mem]
  have hm (y : Name I) : (y ∈ᴮ (∅ : Name I)) = (⊥ : B I) := le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
  simp only [hm,bot_inf_eq,inf_bot_eq,iSup_const]

private theorem decoderFullPreimage {I : Type} {X decoder : Name I}
    (hFn : (⊤ : B I) ≤ bSet.is_function (binaryCarrier I) X decoder) :
    (⊤ : B I) ≤ binaryDecoderPreimage decoder X =ᴮ
      namedBinarySection (univ : Set (Sample I × Stream)) MeasurableSet.univ := by
  let E : SectionData I := ⟨univ,MeasurableSet.univ⟩
  apply namedBinarySection_eq_of_measuredPoint_membership _ E bSet.preimage_subset
  intro f hf
  let z := measurableBinaryName f hf
  have hz := measuredBinaryPoint_mem_carrier f hf
  have hPre : (⊤ : B I) ≤ z ∈ᴮ binaryDecoderPreimage decoder X := by
    obtain ⟨y,hy,hyp⟩ := namedFunction_value_exists hFn hz
    rw [binaryDecoderPreimage_mem]
    exact le_inf hz (le_iSup_of_le y (le_inf hy hyp))
  rw [top_inf_eq,top_inf_eq]
  change (z ∈ᴮ binaryDecoderPreimage decoder X) = (z ∈ᴮ namedBinarySection E.val E.property)
  rw [top_unique hPre,namedBinarySection_mem_measuredPoint]
  exact ((ofSet_congr (preimage_univ : (fun ω => (ω,f ω)) ⁻¹' (univ : Set (Sample I × Stream)) = univ)
    _ MeasurableSet.univ).trans ofSet_univ).symm

set_option maxHeartbeats 2100000 in
/-- The old completed pushforward graph, restricted to the supplied
Borel sigma algebra, satisfies the exact internal probability laws. -/
theorem decoderBorelProbabilityGraph_law {I : Type} (X σ decoder : Name I)
    (hσ : (⊤ : B I) ≤ sigmaFamilyValue X σ)
    (hFn : (⊤ : B I) ≤ bSet.is_function (binaryCarrier I) X decoder)
    (hPre : ∀ {Γ : B I} {U : Name I}, Γ ≤ U ∈ᴮ σ → Γ ≤ binaryDecoderPreimage decoder U ∈ᴮ binaryBorel I) :
    NamedProbabilityCutGraph (⊤ : B I) X σ (decoderBorelProbabilityGraph X σ decoder)
      (binaryPushforwardNullFamily X decoder) := by
  let g := decoderBorelProbabilityGraph X σ decoder
  have hFunc := decoderBorelProbabilityGraph_functional X σ decoder hσ hPre
  have hRead {D : B I} {U : Name I} (hU : D ≤ U ∈ᴮ σ) :
      ∃ E : SectionData I, D ≤ binaryDecoderPreimage decoder U =ᴮ namedBinarySection E.val E.property :=
    measuredSectionFamily_represents (bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_sections I)) (hPre hU))
  have hRow {D : B I} {U p : Name I} (h : D ≤ bSet.pair U p ∈ᴮ g) : D ≤ U ∈ᴮ σ :=
    (h.trans_eq (decoderBorelProbabilityGraph_lookup _ _ _ _ _)).trans (inf_le_left.trans inf_le_left)
  have hData {D : B I} {U p : Name I} (h : D ≤ bSet.pair U p ∈ᴮ g) :
      ∃ E : SectionData I, (D ≤ binaryDecoderPreimage decoder U =ᴮ namedBinarySection E.val E.property) ∧
      D ≤ p =ᴮ namedSectionDataProbability E := by
    obtain ⟨E,hE⟩ := hRead (hRow h)
    exact ⟨E,hE,bSet.eq_of_is_func_of_eq
      (le_top.trans (hFunc.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl h
      (decoderBorelProbabilityGraph_of_section _ _ _ _ E hσ (hRow h) hE)⟩
  have hZero : (⊤ : B I) ≤ bSet.pair (∅ : Name I) (checkedCut 0) ∈ᴮ g := by
    let E : SectionData I := ⟨∅,MeasurableSet.empty⟩
    have hE : (⊤ : B I) ≤ binaryDecoderPreimage decoder ∅ =ᴮ namedBinarySection E.val E.property :=
      bSet.bv_trans (decoderEmptyPreimage decoder) (bSet.bv_symm (namedBinarySection_empty I).ge)
    have hp : (⊤ : B I) ≤ namedSectionDataProbability E =ᴮ checkedCut 0 := by
      change (⊤ : B I) ≤ namedBinarySectionProbability (∅ : Set (Sample I × Stream)) MeasurableSet.empty =ᴮ checkedCut 0
      rw [(namedBinarySectionProbability_unit I).1]
      simpa only [Rat.cast_zero] using (measurableRationalCut_const_rat (I := I) 0)
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl hp) bSet.bv_refl
      (decoderBorelProbabilityGraph_of_section _ _ _ _ E hσ (hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))) hE)
  have hOne : (⊤ : B I) ≤ bSet.pair X (checkedCut 1) ∈ᴮ g := by
    let E : SectionData I := ⟨univ,MeasurableSet.univ⟩
    have hp : (⊤ : B I) ≤ namedSectionDataProbability E =ᴮ checkedCut 1 := by
      change (⊤ : B I) ≤ namedBinarySectionProbability (univ : Set (Sample I × Stream)) MeasurableSet.univ =ᴮ checkedCut 1
      rw [(namedBinarySectionProbability_unit I).2]
      simpa only [Rat.cast_one] using (measurableRationalCut_const_rat (I := I) 1)
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl hp) bSet.bv_refl
      (decoderBorelProbabilityGraph_of_section _ _ _ X E hσ (sigmaFamilyValue_ambient hσ) (decoderFullPreimage hFn))
  refine ⟨hσ,hFunc,sigmaFamilyValue_ambient hσ,hZero,hOne,?_,?_,?_,?_⟩
  · intro U p
    let D := (⊤ : B I) ⊓ (bSet.pair U p ∈ᴮ g)
    obtain ⟨E,_,he⟩ := hData (show D ≤ bSet.pair U p ∈ᴮ g from inf_le_right)
    let w := namedSectionDataProbability E
    have hw : D ≤ w =ᴮ p := bSet.bv_symm he
    have h0 : D ≤ checkedCut 0 ⊆ᴮ w := le_top.trans ((nativeSectionMass_bounds E).trans inf_le_left)
    have h1 : D ≤ w ⊆ᴮ checkedCut 1 := le_top.trans ((nativeSectionMass_bounds E).trans inf_le_right)
    exact le_inf (bSet.bv_rw'' hw h0 bSet.B_ext_subset_right) (bSet.bv_rw'' hw h1 bSet.B_ext_subset_left)
  · intro D U V p q r _ hDis hP hQ hR
    obtain ⟨E,hE,he⟩ := hData hP
    obtain ⟨F,hF,hf⟩ := hData hQ
    let W : SectionData I := ⟨E.val ∪ F.val,E.property.union F.property⟩
    have hW := decoderBorelProbabilityGraph_of_section X σ decoder (namedUnion₂ U V) W hσ (hRow hR)
      (decoderSection_union₂ decoder hE hF)
    have heq := bSet.eq_of_is_func_of_eq (le_top.trans (hFunc.trans (inf_le_left.trans inf_le_left)))
      bSet.bv_refl hW hR
    exact bSet.bv_trans (addCut_congr he hf)
      (bSet.bv_trans (namedBinarySectionProbability_addCut_union E F (decoderSections_disjoint hFn hDis hE hF)) heq)
  · intro D U r p _ hd hp hr
    have hPrefix (n : ℕ) := hRow (hp n)
    have hMember (n : ℕ) := namedEvent_mem_of_disjoint_prefixes U (le_top.trans hσ) hPrefix hd n
    choose E hE using fun n => hRead (hMember n)
    have hValue (n : ℕ) : D ≤ namedSectionDataProbability (nativeBinarySectionPrefix E n) =ᴮ p n := by
      have hRep := decoderBorelProbabilityGraph_of_section X σ decoder (namedChargePrefix U n)
        (nativeBinarySectionPrefix E n) hσ (hPrefix n)
        (decoderSection_union decoder (fun i : Fin n => U i.val) (fun i => E i.val) (fun i => hE i.val))
      exact bSet.eq_of_is_func_of_eq (le_top.trans (hFunc.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl hRep (hp n)
    have hRep := decoderBorelProbabilityGraph_of_section X σ decoder (namedIndexedUnion U) (nativeBinarySectionUnion E)
      hσ (hRow hr) (decoderSection_union decoder U E hE)
    exact bSet.bv_trans (bSet.eq_of_is_func_of_eq (le_top.trans (hFunc.trans (inf_le_left.trans inf_le_left)))
      bSet.bv_refl hr hRep)
      (bSet.bv_trans (le_top.trans (namedBinarySectionProbability_countablePrefix E)) (countableCutSup_congr_on hValue))
  · intro U p
    let D := (⊤ : B I) ⊓ (bSet.pair U p ∈ᴮ g)
    have hB : D ≤ U ∈ᴮ σ := hRow (show D ≤ bSet.pair U p ∈ᴮ g from inf_le_right)
    have hSub : D ≤ U ⊆ᴮ X := bSet.bv_powerset_spec.mpr (bSet.mem_of_mem_subset
      (le_top.trans (hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))) hB)
    obtain ⟨E,hE,hP⟩ := hData (show D ≤ bSet.pair U p ∈ᴮ g from inf_le_right)
    let c : Name I := measurableRationalCutName (fun _ : Sample I => (0 : ℝ)) measurable_const
    have hz : (⊤ : B I) ≤ c =ᴮ checkedCut 0 := by
      simpa only [c,Rat.cast_zero] using (measurableRationalCut_const_rat (I := I) 0)
    apply le_bihimp_iff.mpr
    constructor
    · have hNull : D ⊓ (U ∈ᴮ binaryPushforwardNullFamily X decoder) ≤ randomCodedNull (binaryDecoderPreimage decoder U) :=
        inf_le_right.trans ((binaryPushforwardNullFamily_mem X decoder U).le.trans inf_le_right)
      have hN := (le_inf (inf_le_left.trans hE) hNull).trans (randomCodedNull_ext _ _)
      exact bSet.bv_trans (inf_le_left.trans hP)
        (bSet.bv_trans (namedBinarySectionProbability_zero_of_codedNull E hN) (le_top.trans hz))
    · have hP' : D ⊓ (p =ᴮ checkedCut 0) ≤ p =ᴮ c :=
        bSet.bv_trans inf_le_right (bSet.bv_symm (le_top.trans hz))
      have hC : D ≤ bSet.pair U p ∈ᴮ binaryPushforwardCompletedProbabilityGraph X decoder :=
        (inf_le_right : D ≤ bSet.pair U p ∈ᴮ g).trans ((decoderBorelProbabilityGraph_lookup _ _ _ _ _).le.trans inf_le_right)
      have hN := completedBinaryProbabilityGraph_codedNull_of_zero (binaryDecoderPreimage decoder U)
        (bSet.mem_congr (bSet.pair_congr bSet.bv_refl hP') bSet.bv_refl
          (inf_le_left.trans (hC.trans ((binaryPushforwardCompletedProbabilityGraph_pair X decoder U p).le.trans inf_le_right))))
      exact (le_inf (inf_le_left.trans hSub) hN).trans_eq (binaryPushforwardNullFamily_mem X decoder U).symm

#print axioms decoderBorelProbabilityGraph_law

end A4MarkedCircle
