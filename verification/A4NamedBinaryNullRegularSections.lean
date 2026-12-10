import A4NamedBinaryNullOpenSections

/-! Joint measurable binary events admit uniform-error regular approximations
by measurable open and closed section families. The truncation index of a
countable union is allowed to depend measurably on the forcing sample. -/

open LeanPapers.DirectSums.Risk
open Set Filter MeasureTheory
open scoped ENNReal Topology Classical

noncomputable section

namespace A4Probability

private abbrev Coin := fairBinaryRealMeasure

namespace MeasurableOpenSections

theorem finiteInter {Ω ι : Type*} [MeasurableSpace Ω] (F : ι → Set (Ω × BinaryStream))
    (s : Finset ι) (hF : ∀ i ∈ s, MeasurableOpenSections (F i)) :
    MeasurableOpenSections (⋂ i ∈ s, F i) := by
  have hS : (⋂ i ∈ s, F i) = ⋂ i : (s : Set ι), F i.val := by
    ext x
    simp only [mem_iInter]
    exact ⟨fun h i => h i.val i.property,fun h i hi => h ⟨i,hi⟩⟩
  rw [hS]
  refine ⟨fun ω => ?_,fun w => ?_⟩
  · rw [show BinarySection (⋂ i : (s : Set ι), F i.val) ω =
      ⋂ i : (s : Set ι), BinarySection (F i.val) ω from preimage_iInter]
    exact isOpen_iInter_of_finite (fun i => (hF i.val i.property).open_section ω)
  · have he : {ω | binaryWordCylinder w ⊆ BinarySection (⋂ i : (s : Set ι), F i.val) ω} =
        ⋂ i : (s : Set ι), {ω | binaryWordCylinder w ⊆ BinarySection (F i.val) ω} := by
      ext ω
      simp only [mem_setOf_eq,mem_iInter,BinarySection,preimage_iInter,subset_iInter_iff]
    rw [he]
    exact MeasurableSet.iInter (fun i => (hF i.val i.property).measurable_cylinder w)

end MeasurableOpenSections

/-- In both directions the regular approximation has uniformly bounded
section error. Only the measurable selection of open-cylinder inclusions
is kept as part of the certificate. -/
def RegularBinarySections {Ω : Type*} [MeasurableSpace Ω] (E : Set (Ω × BinaryStream)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ O K : Set (Ω × BinaryStream),
    MeasurableOpenSections O ∧ MeasurableOpenSections Kᶜ ∧ K ⊆ E ∧ E ⊆ O ∧
      ∀ ω, Coin (BinarySection O ω \ BinarySection E ω) ≤ ε ∧
        Coin (BinarySection E ω \ BinarySection K ω) ≤ ε

namespace RegularBinarySections

variable {Ω : Type*} [MeasurableSpace Ω] {E : Set (Ω × BinaryStream)}

theorem exact_approximation (hE : MeasurableOpenSections E) (hc : MeasurableOpenSections Eᶜ) :
    RegularBinarySections E :=
  fun _ _ => ⟨E,E,hE,hc,le_rfl,le_rfl,fun ω => by simp⟩

theorem compl (hE : RegularBinarySections E) : RegularBinarySections Eᶜ := by
  intro ε hε
  obtain ⟨O,K,hO,hK,hSub,hSup,hErr⟩ := hE ε hε
  refine ⟨Kᶜ,Oᶜ,hK, by simpa only [compl_compl] using hO, compl_subset_compl.mpr hSup,compl_subset_compl.mpr hSub,fun ω => ?_⟩
  have he (U V : Set (Ω × BinaryStream)) : BinarySection Uᶜ ω \ BinarySection Vᶜ ω =
      BinarySection V ω \ BinarySection U ω := by
    ext x
    simp only [BinarySection,preimage_compl,mem_diff,mem_compl_iff,not_not,and_comm]
  rw [he,he]
  exact (hErr ω).symm

private def finitePart {X : Type*} (F : ℕ → Set X) (m : ℕ) : Set X := ⋃ i ∈ Finset.range m, F i

private theorem measurableSet_finitePart (F : ℕ → Set (Ω × BinaryStream)) (hF : ∀ i, MeasurableSet (F i)) (m : ℕ) :
    MeasurableSet (finitePart F m) :=
  MeasurableSet.biUnion (Finset.range m).countable_toSet (fun i _ => hF i)

private theorem finitePart_mono {X : Type*} (F : ℕ → Set X) : Monotone (finitePart F) := by
  intro m n h x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le h),hx⟩

private theorem union_tail_small (F : ℕ → Set (Ω × BinaryStream)) (hF : ∀ i, MeasurableSet (F i))
    (ω : Ω) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ m, Coin (BinarySection ((⋃ i, F i) \ finitePart F m) ω) < ε := by
  let A (m : ℕ) := BinarySection ((⋃ i, F i) \ finitePart F m) ω
  have hAM (m : ℕ) : MeasurableSet (A m) :=
    ((MeasurableSet.iUnion hF).diff (measurableSet_finitePart F hF m)).preimage
      (measurable_const.prodMk measurable_id)
  have hAnti : Antitone A := fun _ _ h => preimage_mono (diff_subset_diff_right (finitePart_mono F h))
  have hEmpty : (⋂ m, A m) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := mem_iInter.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h 0).1
    exact (h (i+1)).2 (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr i.lt_succ_self,hi⟩)
  have hLim := tendsto_measure_iInter_atTop (μ := Coin) (fun m => (hAM m).nullMeasurableSet)
    hAnti ⟨0,measure_ne_top Coin (A 0)⟩
  rw [hEmpty,measure_empty] at hLim
  exact (hLim.eventually (Iio_mem_nhds hε)).exists

private def firstGate (G : ℕ → Set Ω) (hAll : ∀ ω : Ω, ∃ i, ω ∈ G i) (ω : Ω) : ℕ :=
  Nat.find (hAll ω)

omit [MeasurableSpace Ω] in
private theorem firstGate_spec (G : ℕ → Set Ω) (hAll : ∀ ω : Ω, ∃ i, ω ∈ G i) (ω : Ω) :
    ω ∈ G (firstGate G hAll ω) := Nat.find_spec (hAll ω)

private theorem measurable_minimal_gate (G : ℕ → Set Ω) (hG : ∀ i, MeasurableSet (G i))
    (hAll : ∀ ω : Ω, ∃ i, ω ∈ G i) (m : ℕ) :
    MeasurableSet {ω | firstGate G hAll ω = m} := by
  unfold firstGate
  have he : {ω | Nat.find (hAll ω) = m} = G m ∩ ⋂ i : Fin m, (G i.val)ᶜ := by
    ext ω
    constructor
    · intro h
      change Nat.find (hAll ω) = m at h
      refine ⟨h ▸ Nat.find_spec (hAll ω),mem_iInter.mpr fun i => ?_⟩
      exact Nat.find_min (hAll ω) (by simpa only [h] using i.isLt)
    · rintro ⟨hm,hsmall⟩
      apply le_antisymm (Nat.find_min' (hAll ω) hm)
      by_contra! hf
      exact (mem_iInter.mp hsmall ⟨_,hf⟩) (Nat.find_spec (hAll ω))
  exact he.symm ▸ (hG m).inter (MeasurableSet.iInter fun i => (hG i.val).compl)

theorem iUnion (F : ℕ → Set (Ω × BinaryStream)) (hM : ∀ i, MeasurableSet (F i))
    (hF : ∀ i, RegularBinarySections (F i)) : RegularBinarySections (⋃ i, F i) := by
  intro ε hε
  have hhalf : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ,hδ,hSum⟩ := ENNReal.exists_pos_sum_of_countable' hhalf.ne' ℕ
  choose O K hO hK hKSub hOSup hErr using fun i => hF i (δ i) (hδ i)
  let Oall := ⋃ i, O i
  let Eall := ⋃ i, F i
  let Good (m : ℕ) := {ω | Coin (BinarySection (Eall \ finitePart F m) ω) < ε/2}
  have hGood (m : ℕ) : MeasurableSet (Good m) :=
    measurableSet_lt (measurable_measure_prodMk_left ((MeasurableSet.iUnion hM).diff
      (measurableSet_finitePart F hM m))) measurable_const
  have hExists (ω : Ω) : ∃ m, ω ∈ Good m := union_tail_small F hM ω hhalf
  let N := firstGate Good hExists
  let Gate (m : ℕ) := {ω | N ω = m}
  have hGate (m : ℕ) : MeasurableSet (Gate m) := measurable_minimal_gate Good hGood hExists m
  let Closed (m : ℕ) := finitePart K m
  have hOpenComp (m : ℕ) : MeasurableOpenSections (Closed m)ᶜ := by
    have he : (Closed m)ᶜ = ⋂ i ∈ Finset.range m, (K i)ᶜ := by simp only [Closed,finitePart,compl_iUnion]
    rw [he]
    exact MeasurableOpenSections.finiteInter _ _ (fun i _ => hK i)
  let V (m : ℕ) := (Gate m ×ˢ (univ : Set BinaryStream)) ∩ (Closed m)ᶜ
  have hV (m : ℕ) : MeasurableOpenSections (V m) :=
    (MeasurableOpenSections.rectangle (hGate m) isOpen_univ).inter (hOpenComp m)
  let Kall := (⋃ m, V m)ᶜ
  have hKall : MeasurableOpenSections Kallᶜ := by
    simpa only [Kall,compl_compl] using MeasurableOpenSections.union V hV
  have hFibre (ω : Ω) : BinarySection Kall ω = BinarySection (Closed (N ω)) ω := by
    have he : BinarySection (⋃ m, V m) ω = BinarySection (Closed (N ω))ᶜ ω := by
      ext x
      constructor
      · intro hx
        obtain ⟨m,hm⟩ := mem_iUnion.mp hx
        have he : N ω = m := hm.1.1
        exact he.symm ▸ hm.2
      · intro hx
        exact mem_iUnion.mpr ⟨N ω,⟨rfl,mem_univ _⟩,hx⟩
    change (BinarySection (⋃ m, V m) ω)ᶜ = _
    rw [he]
    exact compl_compl _
  have hKallSub : Kall ⊆ Eall := by
    intro p hp
    have hh : p.2 ∈ BinarySection Kall p.1 := hp
    rw [hFibre] at hh
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hh
    exact mem_iUnion.mpr ⟨i,hKSub i hi⟩
  refine ⟨Oall,Kall,MeasurableOpenSections.union O hO,hKall,hKallSub,iUnion_mono hOSup,fun ω => ?_⟩
  have hSum' : (∑' i, δ i) ≤ ε/2 := hSum.le
  constructor
  · have hh : BinarySection Oall ω \ BinarySection Eall ω ⊆
        ⋃ i, BinarySection (O i) ω \ BinarySection (F i) ω := by
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
      exact mem_iUnion.mpr ⟨i,hi,fun hh => hx.2 (mem_iUnion.mpr ⟨i,hh⟩)⟩
    calc
      _ ≤ ∑' i, Coin (BinarySection (O i) ω \ BinarySection (F i) ω) :=
        (measure_mono hh).trans (measure_iUnion_le _)
      _ ≤ _ := ENNReal.tsum_le_tsum (fun i => (hErr i ω).1)
      _ ≤ _ := hSum'.trans ((le_self_add : ε/2 ≤ ε/2 + ε/2).trans_eq (ENNReal.add_halves ε))
  · let Tail := BinarySection (Eall \ finitePart F (N ω)) ω
    let Err (i : ℕ) := BinarySection (F i) ω \ BinarySection (K i) ω
    have hTailLt : Coin Tail < ε/2 := firstGate_spec Good hExists ω
    have hTail := hTailLt.le
    have hh : BinarySection Eall ω \ BinarySection Kall ω ⊆ Tail ∪ ⋃ i, Err i := by
      intro x hx
      by_cases hP : x ∈ BinarySection (finitePart F (N ω)) ω
      · obtain ⟨i,hi,hHere⟩ := mem_iUnion₂.mp hP
        have hOut : x ∉ BinarySection (K i) ω := fun hKx => hx.2
          (by rw [hFibre]; exact mem_iUnion₂.mpr ⟨i,hi,hKx⟩)
        exact Or.inr (mem_iUnion.mpr ⟨i,hHere,hOut⟩)
      · exact Or.inl ⟨hx.1,hP⟩
    calc
      _ ≤ Coin Tail + Coin (⋃ i, Err i) := (measure_mono hh).trans (measure_union_le _ _)
      _ ≤ Coin Tail + ∑' i, Coin (Err i) := add_le_add le_rfl (measure_iUnion_le _)
      _ ≤ ε/2 + ∑' i, δ i := add_le_add hTail (ENNReal.tsum_le_tsum (fun i => (hErr i ω).2))
      _ ≤ ε/2 + ε/2 := add_le_add le_rfl hSum'
      _ = _ := ENNReal.add_halves ε

end RegularBinarySections

private theorem regular_base_gate {Ω : Type*} [MeasurableSpace Ω] (A : Set Ω) (hA : MeasurableSet A) :
    RegularBinarySections ((Prod.fst : Ω × BinaryStream → Ω) ⁻¹' A) := by
  apply RegularBinarySections.exact_approximation
  · have he : (Prod.fst : Ω × BinaryStream → Ω) ⁻¹' A = A ×ˢ (univ : Set BinaryStream) := by
      ext p
      simp only [mem_preimage,mem_prod,mem_univ,and_true]
    rw [he]
    exact MeasurableOpenSections.rectangle hA isOpen_univ
  · have he : ((Prod.fst : Ω × BinaryStream → Ω) ⁻¹' A)ᶜ = Aᶜ ×ˢ (univ : Set BinaryStream) := by
      ext p
      simp only [mem_compl_iff,mem_preimage,mem_prod,mem_univ,and_true]
    rw [he]
    exact MeasurableOpenSections.rectangle hA.compl isOpen_univ

private theorem regular_bit_test (I : Type) (n : ℕ) : RegularBinarySections (bitTest (I := I) n) := by
  let U : Set BinaryStream := (fun x : BinaryStream => x n) ⁻¹' {true}
  have hO : IsOpen U := (isOpen_discrete _).preimage (continuous_apply n)
  have hC : IsOpen Uᶜ := (isClosed_singleton.preimage (continuous_apply n)).isOpen_compl
  have he : bitTest (I := I) n = univ ×ˢ U := by
    ext p
    simp only [bitTest,U,mem_setOf_eq,mem_prod,mem_univ,true_and,mem_preimage,mem_singleton_iff]
  apply RegularBinarySections.exact_approximation
  · rw [he]
    exact MeasurableOpenSections.rectangle MeasurableSet.univ hO
  · have hEq : (bitTest (I := I) n)ᶜ = univ ×ˢ Uᶜ := by
      rw [he]
      ext p
      simp only [mem_compl_iff,mem_prod,mem_univ,true_and]
    rw [hEq]
    exact MeasurableOpenSections.rectangle MeasurableSet.univ hC

/-- Every jointly measurable binary section has the regular envelope
needed to construct a measurable null-cover name. -/
theorem regularBinarySections_of_measurable {I : Type} (E : SectionData I) : RegularBinarySections E.val := by
  have he := sectionGenerators_eq I
  have hLift (U) (hU : MeasurableSet[MeasurableSpace.generateFrom (sectionGenerators I)] U) :
      MeasurableSet U := (congrArg (fun m => @MeasurableSet _ m U) he).mp hU
  have hAll U (hU : MeasurableSpace.GenerateMeasurable (sectionGenerators I) U) : RegularBinarySections U := by
    induction hU with
    | basic U h =>
      rcases h with (⟨A,rfl⟩ | ⟨n,rfl⟩)
      · exact regular_base_gate _ A.property
      · exact regular_bit_test I n
    | empty =>
      have h := regular_base_gate (Ω := I → ℕ → Bool) ∅ MeasurableSet.empty
      rwa [preimage_empty] at h
    | compl U _ hU => exact hU.compl
    | iUnion F h hF => exact RegularBinarySections.iUnion F (fun i => hLift _ (h i)) hF
  exact hAll E.val ((congrArg (fun m => @MeasurableSet _ m E.val) he).mpr E.property)

#print axioms RegularBinarySections.iUnion
#print axioms regularBinarySections_of_measurable

end A4Probability
