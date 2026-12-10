import A4NamedCircleProductProbabilityData

/-! Measurable binary sections belong to the internal Borel family. The
proof uses the model's countable union operation and the native generators. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4Probability

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem binaryBorel_sigma (I : Type) :
    (⊤ : B I) ≤ A4Borel.sigmaFamilyValue (binaryCarrier I) (binaryBorel I) :=
  A4Borel.generatedBorelName_sigmaFamily _ _

private theorem empty_mem_binaryBorel (I : Type) : (⊤ : B I) ≤ (∅ : Name I) ∈ᴮ binaryBorel I :=
  (binaryBorel_sigma I).trans (inf_le_left.trans (inf_le_left.trans inf_le_right))

private theorem binaryBorel_relativeCompl {I : Type} {Γ : B I} {S T : Name I}
    (hS : Γ ≤ S ∈ᴮ binaryBorel I) (hT : Γ ≤ A4Borel.relativeComplementValue (binaryCarrier I) S T) :
    Γ ≤ T ∈ᴮ binaryBorel I := by
  have hClosure := (binaryBorel_sigma I).trans (inf_le_left.trans inf_le_right)
  have hs := (hClosure.trans (iInf_le _ S)).trans (iInf_le _ T)
  exact (le_inf (le_top.trans hs) (le_inf hS hT)).trans bv_imp_elim

private theorem empty_name_mem_bot {I : Type} (z : Name I) : (z ∈ᴮ (∅ : Name I)) = (⊥ : B I) :=
  le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le

private theorem carrier_mem_binaryBorel (I : Type) : (⊤ : B I) ≤ binaryCarrier I ∈ᴮ binaryBorel I := by
  apply binaryBorel_relativeCompl (empty_mem_binaryBorel I)
  refine le_inf bSet.subset_self (le_iInf fun z => ?_)
  rw [empty_name_mem_bot,compl_bot,← deduction,top_inf_eq]
  simp [biimp,_root_.imp]

private theorem represented_compl_mem_binaryBorel {I : Type} (E : SectionData I)
    (hE : (⊤ : B I) ≤ namedBinarySection E.val E.property ∈ᴮ binaryBorel I) :
    (⊤ : B I) ≤ namedBinarySection E.valᶜ E.property.compl ∈ᴮ binaryBorel I := by
  apply binaryBorel_relativeCompl hE
  refine le_inf (namedBinarySection_subset ⟨E.valᶜ,E.property.compl⟩) (le_iInf fun z => ?_)
  rw [namedBinarySection_compl_mem E,← deduction,top_inf_eq]
  refine le_inf ?_ ?_
  · rw [← deduction]
    exact inf_le_right.trans inf_le_right
  · rw [← deduction]

private theorem represented_iUnion_mem_binaryBorel {I : Type} (E : ℕ → SectionData I)
    (hE : ∀ n, (⊤ : B I) ≤ namedBinarySection (E n).val (E n).property ∈ᴮ binaryBorel I) :
    (⊤ : B I) ≤ namedBinarySection (⋃ n, (E n).val)
      (MeasurableSet.iUnion (fun n => (E n).property)) ∈ᴮ binaryBorel I := by
  let N := binaryBorel I
  let Ω := (bSet.omega : Name I)
  let F (i : Ω.type) := namedBinarySection (E i.down).val (E i.down).property
  have hCong (i j : Ω.type) : (Ω.func i =ᴮ Ω.func j) ≤ F i =ᴮ F j := by
    by_cases h : i.down = j.down
    · change _ ≤ namedBinarySection (E i.down).val (E i.down).property =ᴮ
        namedBinarySection (E j.down).val (E j.down).property
      rw [h]
      exact le_top.trans bSet.bv_refl
    · have he : (Ω.func i =ᴮ Ω.func j) = ⊥ := bSet.of_nat_inj' h
      rw [he]
      exact bot_le
  let f := bSet.functionMk F hCong
  have hF : (⊤ : B I) ≤ bSet.is_func f := bSet.functionMk_is_func F hCong
  have hEntry (i : Ω.type) : (⊤ : B I) ≤ bSet.pair (bSet.of_nat i.down) (F i) ∈ᴮ f :=
    bSet.functionMk_self (F := F) (h_congr := hCong) (i := i)
  have hTotalExt : bSet.B_ext (fun n : Name I => ⨆ U : Name I, (U ∈ᴮ N) ⊓ (bSet.pair n U ∈ᴮ f)) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left)
  have hTotal : (⊤ : B I) ≤ bSet.is_func' Ω N f := by
    refine le_inf hF ?_
    refine LE.le.trans_eq ?_ (bSet.bounded_forall (v := Ω) (h_congr := hTotalExt))
    apply le_iInf
    intro i
    change (⊤ : B I) ≤ (⊤ : B I) ⟹ ⨆ U : Name I, (U ∈ᴮ N) ⊓ (bSet.pair (bSet.of_nat i.down) U ∈ᴮ f)
    rw [top_imp]
    exact le_iSup_of_le (F i) (le_inf (hE i.down) (hEntry i))
  let U := namedBinarySection (⋃ n, (E n).val) (MeasurableSet.iUnion (fun n => (E n).property))
  have hIndices (A : Name I) : (⨆ i : Name I, (i ∈ᴮ Ω) ⊓ (bSet.pair i A ∈ᴮ f)) =
      ⨆ i : Ω.type, bSet.pair (bSet.of_nat i.down) A ∈ᴮ f := by
    refine (bSet.bounded_exists (v := Ω) (ϕ := fun i => bSet.pair i A ∈ᴮ f)
      (h_congr := bSet.B_ext_pair_mem_left)).symm.trans ?_
    change (⨆ i : Ω.type, (⊤ : B I) ⊓ (bSet.pair (bSet.of_nat i.down) A ∈ᴮ f)) = _
    simp only [top_inf_eq]
  have hMembers (z : Name I) : A4CodedNull.seqUnionMemberValue f N z = (z ∈ᴮ U) := by
    unfold A4CodedNull.seqUnionMemberValue
    calc
      _ = ⨆ A : Name I, ((A ∈ᴮ N) ⊓ (z ∈ᴮ A)) ⊓
          ⨆ i : Ω.type, (bSet.pair (bSet.of_nat i.down) A ∈ᴮ f) :=
        iSup_congr (fun A => congrArg (fun q => ((A ∈ᴮ N) ⊓ (z ∈ᴮ A)) ⊓ q) (hIndices A))
      _ = _ := ?_
    rw [show (z ∈ᴮ U) = ⨆ n : ℕ, (z ∈ᴮ namedBinarySection (E n).val (E n).property)
      from namedBinarySection_union_mem E z]
    apply le_antisymm
    · apply iSup_le
      intro A
      rw [inf_iSup_eq']
      apply iSup_le
      intro i
      apply le_iSup_of_le i.down
      let Δ := ((A ∈ᴮ N) ⊓ (z ∈ᴮ A)) ⊓ (bSet.pair (bSet.of_nat i.down) A ∈ᴮ f)
      have he : Δ ≤ A =ᴮ F i :=
        bSet.eq_of_is_func_of_eq (le_top.trans hF) bSet.bv_refl inf_le_right (le_top.trans (hEntry i))
      exact bSet.mem_congr bSet.bv_refl he (inf_le_left.trans inf_le_right)
    · apply iSup_le
      intro n
      let i : Ω.type := ULift.up n
      apply le_iSup_of_le (F i)
      exact le_inf (le_inf (le_top.trans (hE n)) le_rfl)
        (le_iSup_of_le i (le_top.trans (hEntry i)))
  have hU : (⊤ : B I) ≤ A4Borel.seqUnionValue N f U := by
    unfold A4Borel.seqUnionValue
    apply le_iInf
    intro z
    rw [hMembers]
    simp [biimp,_root_.imp]
  have hi := ((binaryBorel_sigma I).trans inf_le_right).trans (iInf_le _ f)
  exact (le_inf (hi.trans (iInf_le _ U)) (le_inf hTotal hU)).trans bv_imp_elim

private theorem eq_name_of_guarded_mem {I : Type} (Γ : B I) (S T : Name I)
    (h : ∀ z, Γ ⊓ (z ∈ᴮ S) = Γ ⊓ (z ∈ᴮ T)) : Γ ≤ S =ᴮ T := by
  apply bSet.mem_ext
  · exact le_iInf fun z => deduction.mp ((h z).le.trans inf_le_right)
  · exact le_iInf fun z => deduction.mp ((h z).ge.trans inf_le_right)

private theorem baseGate_mem_binaryBorel {I : Type} (A : Set (Sample I)) (hA : MeasurableSet A) :
    (⊤ : B I) ≤ namedBinarySection (Prod.fst ⁻¹' A) (hA.preimage measurable_fst) ∈ᴮ binaryBorel I := by
  let N := namedBinarySection (Prod.fst ⁻¹' A) (hA.preimage measurable_fst)
  let Γ : B I := ofSet A hA
  have hMem (z : Name I) : (z ∈ᴮ N) = (z ∈ᴮ binaryCarrier I) ⊓ Γ := by
    unfold N
    rw [namedBinarySection_mem]
    rfl
  have hFull : Γ ≤ N =ᴮ binaryCarrier I := by
    apply eq_name_of_guarded_mem
    intro z
    rw [hMem,inf_left_comm,inf_idem,inf_comm]
  have hEmpty : Γᶜ ≤ N =ᴮ (∅ : Name I) := by
    apply eq_name_of_guarded_mem
    intro z
    rw [hMem,empty_name_mem_bot,inf_left_comm,compl_inf_eq_bot,inf_bot_eq,inf_bot_eq]
  refine (sup_compl_eq_top (x := Γ)).ge.trans (sup_le ?_ ?_)
  · exact bSet.bv_rw' (H := hFull) (ϕ := fun U => U ∈ᴮ binaryBorel I)
      (h_congr := bSet.B_ext_mem_left) (H_new := le_top.trans (carrier_mem_binaryBorel I))
  · exact bSet.bv_rw' (H := hEmpty) (ϕ := fun U => U ∈ᴮ binaryBorel I)
      (h_congr := bSet.B_ext_mem_left) (H_new := le_top.trans (empty_mem_binaryBorel I))

def bitTest {I : Type} (n : ℕ) : Set (Sample I × Stream) := {p | p.2 n = true}

private theorem measurableSet_bitTest {I : Type} (n : ℕ) : MeasurableSet (bitTest (I := I) n) :=
  (measurableSet_singleton true).preimage ((measurable_pi_apply n).comp measurable_snd)

private theorem bitTest_mem_binaryBorel (I : Type) (n : ℕ) : (⊤ : B I) ≤
    namedBinarySection (bitTest n) (measurableSet_bitTest n) ∈ᴮ binaryBorel I := by
  have hSub : (⊤ : B I) ≤ binaryBorelGenerators I ⊆ᴮ bSet.bv_powerset (binaryCarrier I) := by
    rw [bSet.subset_unfold]
    apply le_iInf
    intro j
    rw [← deduction,top_inf_eq]
    apply bSet.bv_powerset_spec.mp
    exact le_top.trans (namedBinarySection_subset ⟨bitTest j,measurableSet_bitTest j⟩)
  exact bSet.mem_of_mem_subset (A4Borel.generatedBorelName_contains hSub)
    (bSet.mem_mk' (binaryBorelGenerators I) n)

def sectionGenerators (I : Type) : Set (Set (Sample I × Stream)) :=
  range (fun A : {A : Set (Sample I) // MeasurableSet A} => Prod.fst ⁻¹' A.val) ∪ range (bitTest (I := I))

theorem sectionGenerators_eq (I : Type) :
    MeasurableSpace.generateFrom (sectionGenerators I) = (inferInstance : MeasurableSpace (Sample I × Stream)) := by
  let M := MeasurableSpace.generateFrom (sectionGenerators I)
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ (⟨A,rfl⟩ | ⟨n,rfl⟩)
    · exact A.property.preimage measurable_fst
    · exact measurableSet_bitTest n
  · change (inferInstance : MeasurableSpace (Sample I)).comap Prod.fst ⊔
        (inferInstance : MeasurableSpace Stream).comap Prod.snd ≤ M
    apply sup_le
    · have hf : @Measurable (Sample I × Stream) (Sample I) M _ Prod.fst := by
        intro A hA
        exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨⟨A,hA⟩,rfl⟩)
      exact measurable_iff_comap_le.mp hf
    · have hbit (n : ℕ) : MeasurableSet[M] (bitTest (I := I) n) :=
        MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨n,rfl⟩)
      have hs : @Measurable (Sample I × Stream) Stream M _ Prod.snd := by
        refine measurable_pi_iff.mpr (fun n => ?_)
        intro S _
        let test (p : Sample I × Stream) := p.2 n
        change MeasurableSet[M] (test ⁻¹' S)
        by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
        · have he : test ⁻¹' S = univ := by
            ext p
            change test p ∈ S ↔ p ∈ univ
            cases test p <;> simp only [hf,ht,mem_univ]
          rw [he]
          exact MeasurableSet.univ
        · have he : test ⁻¹' S = bitTest n := by
            ext p
            change test p ∈ S ↔ test p = true
            cases test p <;> simp only [hf,ht,Bool.false_eq_true]
          exact he.symm ▸ hbit n
        · have he : test ⁻¹' S = (bitTest n)ᶜ := by
            ext p
            change test p ∈ S ↔ ¬ test p = true
            cases test p <;> simp only [hf,ht,Bool.false_eq_true,not_false_eq_true,not_true_eq_false]
          exact he.symm ▸ (hbit n).compl
        · have he : test ⁻¹' S = ∅ := by
            ext p
            change test p ∈ S ↔ p ∈ ∅
            cases test p <;> simp only [hf,ht,mem_empty_iff_false]
          rw [he]
          exact MeasurableSet.empty
      exact measurable_iff_comap_le.mp hs

/-- Every native measurable binary section lies in the model's actual Borel
family, including sections which depend on the entire forcing sample. -/
theorem namedBinarySection_mem_binaryBorel {I : Type} (E : SectionData I) :
    (⊤ : B I) ≤ namedBinarySection E.val E.property ∈ᴮ binaryBorel I := by
  have he := sectionGenerators_eq I
  have hLift (U : Set (Sample I × Stream)) (hU : MeasurableSet[MeasurableSpace.generateFrom (sectionGenerators I)] U) :
      MeasurableSet U := (congrArg (fun m => @MeasurableSet _ m U) he).mp hU
  have hAll (U : Set (Sample I × Stream))
      (hU : MeasurableSpace.GenerateMeasurable (sectionGenerators I) U) :
      (⊤ : B I) ≤ namedBinarySection U (hLift U hU) ∈ᴮ binaryBorel I := by
    induction hU with
    | basic U h =>
      rcases h with (⟨A,rfl⟩ | ⟨n,rfl⟩)
      · exact baseGate_mem_binaryBorel A.val A.property
      · exact bitTest_mem_binaryBorel I n
    | empty =>
      exact bSet.mem_congr (bSet.bv_symm (namedBinarySection_empty I).ge) bSet.bv_refl (empty_mem_binaryBorel I)
    | compl U h hU => exact represented_compl_mem_binaryBorel ⟨U,hLift U h⟩ hU
    | iUnion F h hF => exact represented_iUnion_mem_binaryBorel (fun n => ⟨F n,hLift _ (h n)⟩) hF
  exact hAll E.val ((congrArg (fun m => @MeasurableSet _ m E.val) he).mpr E.property)

/-- The internal binary Borel family is exactly the family of representable
measurable sections in this random model. -/
theorem binaryBorel_eq_measuredSectionFamily (I : Type) :
    (⊤ : B I) ≤ binaryBorel I =ᴮ measuredSectionFamily I := by
  apply bSet.subset_ext (binaryBorel_subset_sections I)
  rw [bSet.subset_unfold]
  apply le_iInf
  intro E
  rw [← deduction,top_inf_eq]
  exact namedBinarySection_mem_binaryBorel E

/-- To identify a section with a native measurable representative, it
suffices to test all measurable binary readings on the given condition. -/
theorem namedBinarySection_eq_of_measuredPoint_membership {I : Type} {Γ : B I} (U : Name I) (E : SectionData I)
    (hSub : Γ ≤ U ⊆ᴮ binaryCarrier I)
    (h : ∀ (f : Sample I → Stream) (hf : Measurable f),
      Γ ⊓ (measurableBinaryName f hf ∈ᴮ U) =
        Γ ⊓ (measurableBinaryName f hf ∈ᴮ namedBinarySection E.val E.property)) :
    Γ ≤ U =ᴮ namedBinarySection E.val E.property := by
  let N := namedBinarySection E.val E.property
  have hN : Γ ≤ N ⊆ᴮ binaryCarrier I := le_top.trans (namedBinarySection_subset E)
  have inclusion {S T : Name I} (hS : Γ ≤ S ⊆ᴮ binaryCarrier I)
      (hST : ∀ (f : Sample I → Stream) (hf : Measurable f),
        Γ ⊓ (measurableBinaryName f hf ∈ᴮ S) ≤ Γ ⊓ (measurableBinaryName f hf ∈ᴮ T)) :
      Γ ≤ S ⊆ᴮ T := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction]
    let Δ := Γ ⊓ (z ∈ᴮ S)
    have hz : Δ ≤ z ∈ᴮ binaryCarrier I := bSet.mem_of_mem_subset (inf_le_left.trans hS) inf_le_right
    obtain ⟨f,hf,hName⟩ := A4MarkedCircle.binaryName_measurable_representation z hz
    have hF : Δ ≤ measurableBinaryName f hf ∈ᴮ S := bSet.mem_congr hName bSet.bv_refl inf_le_right
    have hT : Δ ≤ measurableBinaryName f hf ∈ᴮ T :=
      (le_inf inf_le_left hF).trans ((hST f hf).trans inf_le_right)
    exact bSet.mem_congr (bSet.bv_symm hName) bSet.bv_refl hT
  exact bSet.subset_ext (inclusion hSub (fun f hf => (h f hf).le))
    (inclusion hN (fun f hf => (h f hf).ge))

#print axioms baseGate_mem_binaryBorel
#print axioms bitTest_mem_binaryBorel
#print axioms represented_iUnion_mem_binaryBorel
#print axioms namedBinarySection_mem_binaryBorel
#print axioms binaryBorel_eq_measuredSectionFamily
#print axioms namedBinarySection_eq_of_measuredPoint_membership

end A4Probability

namespace A4MarkedCircle

open A4Probability

/-- A typed pushforward graph carries the exact probability of every
represented measurable preimage. Borel membership follows from the representation. -/
theorem binaryPushforwardProbabilityGraph_of_represented_section {I : Type} {Γ : B I}
    (target decoder S : Name I) (E : SectionData I)
    (hSub : Γ ≤ S ⊆ᴮ target)
    (hE : Γ ≤ binaryDecoderPreimage decoder S =ᴮ namedBinarySection E.val E.property) :
    Γ ≤ bSet.pair S (namedBinarySectionProbability E.val E.property) ∈ᴮ
      binaryPushforwardCompletedProbabilityGraph target decoder := by
  apply binaryPushforwardProbabilityGraph_of_borel_section target decoder S E hSub _ hE
  exact bSet.bv_rw' (H := hE) (ϕ := fun z => z ∈ᴮ binaryBorel I) (h_congr := bSet.B_ext_mem_left)
    (H_new := le_top.trans (namedBinarySection_mem_binaryBorel E))

/-- Exact native probability in the named graph, verified by membership
tests on measurable binary readings. This applies to the marginal, test
vector, and rectangular training laws. -/
theorem binaryPushforwardProbabilityGraph_of_native_section {I X : Type} [MeasurableSpace X]
    {Γ : B I} (target decoder S : Name I) (D : Measure X) [SFinite D]
    (d : Stream → X) (hd : MeasurePreserving d fairBinaryRealMeasure D)
    (E : Set (Sample I × X)) (hE : MeasurableSet E) (hSub : Γ ≤ S ⊆ᴮ target)
    (hRead : ∀ (f : Sample I → Stream) (hf : Measurable f),
      Γ ⊓ (measurableBinaryName f hf ∈ᴮ binaryDecoderPreimage decoder S) = Γ ⊓
        ofSet ((fun ω => (ω,d (f ω))) ⁻¹' E)
          (hE.preimage (measurable_id.prodMk (hd.measurable.comp hf)))) :
    Γ ≤ bSet.pair S (measurableRationalCutName (fun ω => D.real (Prod.mk ω ⁻¹' E))
      (measurable_measure_prodMk_left hE).ennreal_toReal) ∈ᴮ binaryPushforwardCompletedProbabilityGraph target decoder := by
  let Q := decoderSectionData d hd.measurable E hE
  have hPre : Γ ≤ binaryDecoderPreimage decoder S =ᴮ namedBinarySection Q.val Q.property := by
    apply namedBinarySection_eq_of_measuredPoint_membership _ Q bSet.preimage_subset
    intro f hf
    rw [namedBinarySection_mem_measuredPoint]
    exact hRead f hf
  have h := binaryPushforwardProbabilityGraph_of_represented_section target decoder S Q hSub hPre
  rw [show namedBinarySectionProbability Q.val Q.property = _ from
    decoderSectionProbability_eq_native D d hd E hE] at h
  exact h

#print axioms binaryPushforwardProbabilityGraph_of_represented_section
#print axioms binaryPushforwardProbabilityGraph_of_native_section

end A4MarkedCircle
