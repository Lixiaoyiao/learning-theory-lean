import A4GeneratedBorel
import A4DedekindCoverCardinals

/-! Measurable readings of all Dedekind reals in the random model. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4RationalCovers

set_option maxHeartbeats 1500000

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem dedekindCutSpace_mem {I : Type} (C : Name I) :
    (C ∈ᴮ dedekindCutSpace I) = rationalDedekindCutValue C := by
  unfold dedekindCutSpace
  rw [A4Borel.comprehension_mem_value _ _ cut_ext]
  apply inf_eq_right.mpr
  exact bSet.bv_powerset_spec.mp (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))

private theorem cut_eq_of_tags {I : Type} {Γ : B I} {C D : Name I}
    (hC : Γ ≤ C ⊆ᴮ rationalNameCarrier I) (hD : Γ ≤ D ⊆ᴮ rationalNameCarrier I)
    (hEq : ∀ q : ℚ, Γ ⊓ (rationalNameTag q ∈ᴮ C) = Γ ⊓ (rationalNameTag q ∈ᴮ D)) :
    Γ ≤ C =ᴮ D := by
  have leCut {U V : Name I} (hU : Γ ≤ U ⊆ᴮ rationalNameCarrier I)
      (hUV : ∀ q : ℚ, Γ ⊓ (rationalNameTag q ∈ᴮ U) ≤ rationalNameTag q ∈ᴮ V) : Γ ≤ U ⊆ᴮ V := by
    let P (q : Name I) := (q ∈ᴮ U) ⟹ (q ∈ᴮ V)
    have hAll : Γ ≤ ⨅ q : Name I, (q ∈ᴮ rationalNameCarrier I) ⟹ P q := by
      rw [rationalNameCarrier_all P (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_left) (h₂ := bSet.B_ext_mem_left))]
      exact le_iInf (fun q => deduction.mp (hUV q))
    rw [bSet.subset_unfold']
    refine le_iInf fun q => deduction.mp ?_
    have hq : Γ ⊓ (q ∈ᴮ U) ≤ q ∈ᴮ rationalNameCarrier I :=
      bSet.mem_of_mem_subset (inf_le_left.trans hU) inf_le_right
    have hh := (le_inf (inf_le_left.trans (hAll.trans (iInf_le _ q))) hq).trans bv_imp_elim
    exact (le_inf hh inf_le_right).trans bv_imp_elim
  exact bSet.subset_ext (leCut hC (fun q => (hEq q).le.trans inf_le_right))
    (leCut hD (fun q => (hEq q).ge.trans inf_le_right))

private theorem tag_mem_top {I : Type} (q : ℚ) :
    (rationalNameTag q ∈ᴮ rationalNameCarrier I) = ⊤ :=
  le_antisymm le_top (bSet.mem_mk' (rationalNameCarrier I) q)

private def laterUnion {Ω : Type*} (E : ℚ → Set Ω) (p : ℚ) : Set Ω :=
  ⋃ q : {q : ℚ // p < q}, E q.val

private theorem measurableSet_laterUnion {Ω : Type*} [MeasurableSpace Ω] {E : ℚ → Set Ω}
    (hE : ∀ q, MeasurableSet (E q)) (p : ℚ) : MeasurableSet (laterUnion E p) :=
  MeasurableSet.iUnion (fun q => hE q.val)

private theorem roundedExists_eq {I : Type} (C : Name I) (E : ℚ → Set (Sample I))
    (hE : ∀ q, MeasurableSet (E q))
    (hRep : ∀ q, (ofSet (E q) (hE q) : B I) = (rationalNameTag q ∈ᴮ C)) (p : ℚ) :
    (⨆ q : Name I, (q ∈ᴮ rationalNameCarrier I) ⊓
      (rationalNameLess (rationalNameTag p) q ⊓ (q ∈ᴮ C))) =
        (ofSet (laterUnion E p) (measurableSet_laterUnion hE p) : B I) := by
  rw [rationalNameCarrier_exists _ (bSet.B_ext_inf (rationalNameLess_congr_right _) bSet.B_ext_mem_left)]
  unfold laterUnion
  rw [ofSet_iUnion]
  apply le_antisymm
  · refine iSup_le (fun q => ?_)
    rw [rationalNameLess_tags,← hRep]
    by_cases h : p < q
    · rw [if_pos h,top_inf_eq]
      exact le_iSup (fun r : {q : ℚ // p < q} => (ofSet (E r.val) (hE r.val) : B I)) ⟨q,h⟩
    · rw [if_neg h,bot_inf_eq]
      exact bot_le
  · refine iSup_le fun q => le_iSup_of_le q.val ?_
    rw [rationalNameLess_tags,if_pos q.property,top_inf_eq,hRep]

private def cutDomain {Ω : Type*} (E : ℚ → Set Ω) : Set Ω :=
  ((⋃ q, E q) ∩ (⋃ q, (E q)ᶜ)) ∩
    (⋂ r : {r : ℚ × ℚ // r.1 < r.2}, (E r.val.2)ᶜ ∪ E r.val.1) ∩
    (⋂ p, (E p)ᶜ ∪ laterUnion E p)

private theorem measurableSet_cutDomain {Ω : Type*} [MeasurableSpace Ω] {E : ℚ → Set Ω}
    (hE : ∀ q, MeasurableSet (E q)) : MeasurableSet (cutDomain E) := by
  unfold cutDomain
  refine (((MeasurableSet.iUnion hE).inter (MeasurableSet.iUnion fun q => (hE q).compl)).inter
    (MeasurableSet.iInter fun r : {r : ℚ × ℚ // r.1 < r.2} => (hE r.val.2).compl.union (hE r.val.1))).inter
    (MeasurableSet.iInter fun p => (hE p).compl.union (measurableSet_laterUnion hE p))

private theorem guard_le_cutDomain {I : Type} {C : Name I} {Γ : B I}
    (hC : Γ ≤ rationalDedekindCutValue C) (E : ℚ → Set (Sample I)) (hE : ∀ q, MeasurableSet (E q))
    (hRep : ∀ q, (ofSet (E q) (hE q) : B I) = (rationalNameTag q ∈ᴮ C)) :
    Γ ≤ ofSet (cutDomain E) (measurableSet_cutDomain hE) := by
  have hn := hC.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  have hp := hC.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hDown := hC.trans (inf_le_left.trans inf_le_right)
  have hRounded := hC.trans inf_le_right
  unfold cutDomain
  have hnM := MeasurableSet.iUnion hE
  have hpM : MeasurableSet (⋃ q, (E q)ᶜ) := MeasurableSet.iUnion fun q => (hE q).compl
  let down : {r : ℚ × ℚ // r.1 < r.2} → Set (Sample I) := fun r => (E r.val.2)ᶜ ∪ E r.val.1
  have hdM : ∀ r, MeasurableSet (down r) := fun r => (hE r.val.2).compl.union (hE r.val.1)
  let rounded (p : ℚ) := (E p)ᶜ ∪ laterUnion E p
  have hrM : ∀ p, MeasurableSet (rounded p) := fun p => (hE p).compl.union (measurableSet_laterUnion hE p)
  rw [ofSet_inter ((hnM.inter hpM).inter (MeasurableSet.iInter hdM)) (MeasurableSet.iInter hrM),
    ofSet_inter (hnM.inter hpM) (MeasurableSet.iInter hdM), ofSet_inter hnM hpM,
    ofSet_iUnion E hE,ofSet_iUnion (fun q => (E q)ᶜ) (fun q => (hE q).compl),
    ofSet_iInter down hdM,ofSet_iInter rounded hrM]
  refine le_inf (le_inf (le_inf ?_ ?_) (le_iInf fun r => ?_)) (le_iInf fun p => ?_)
  · rw [rationalNameCarrier_exists _ bSet.B_ext_mem_left] at hn
    simpa only [hRep] using hn
  · rw [rationalNameCarrier_exists _ (bSet.B_ext_neg (h := bSet.B_ext_mem_left))] at hp
    simp_rw [ofSet_compl (hE _),hRep]
    exact hp
  · obtain ⟨⟨p,q⟩,hpq⟩ := r
    have h := hDown.trans (iInf_le _ (rationalNameTag p))
    rw [tag_mem_top,top_imp] at h
    have h := h.trans (iInf_le _ (rationalNameTag q))
    rw [tag_mem_top,top_imp,rationalNameLess_tags,if_pos hpq,top_inf_eq] at h
    change Γ ≤ (ofSet ((E q)ᶜ) (hE q).compl : B I) ⊔ ofSet (E p) (hE p)
    rw [ofSet_compl (hE q),hRep,hRep]
    exact h
  · have h := hRounded.trans (iInf_le _ (rationalNameTag p))
    rw [tag_mem_top,top_imp,roundedExists_eq C E hE hRep] at h
    change Γ ≤ (ofSet ((E p)ᶜ) (hE p).compl : B I) ⊔ ofSet (laterUnion E p) (measurableSet_laterUnion hE p)
    rw [ofSet_compl (hE p),hRep]
    exact h

private def realLowerSet {Ω : Type*} (E : ℚ → Set Ω) (ω : Ω) : Set ℝ :=
  {a | ∃ q : ℚ, ω ∈ E q ∧ a = (q : ℝ)}

private def cutReading {Ω : Type*} (E : ℚ → Set Ω) (ω : Ω) : ℝ :=
  if ω ∈ cutDomain E then sSup (realLowerSet E ω) else 0

private theorem cutReading_lt_iff {Ω : Type*} {E : ℚ → Set Ω} {ω : Ω}
    (h : ω ∈ cutDomain E) (a : ℝ) : a < cutReading E ω ↔ ∃ q : ℚ, ω ∈ E q ∧ a < (q : ℝ) := by
  rw [cutReading,if_pos h]
  rcases h with ⟨⟨⟨hn,hp⟩,hd⟩,_⟩
  obtain ⟨q,hq⟩ := mem_iUnion.mp hn
  obtain ⟨p,hp⟩ := mem_iUnion.mp hp
  have hne : (realLowerSet E ω).Nonempty := ⟨(q : ℝ),q,hq,rfl⟩
  have hbd : BddAbove (realLowerSet E ω) := by
    refine ⟨(p : ℝ),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    apply le_of_not_gt
    intro hlt
    have hpx : p < x := by exact_mod_cast hlt
    exact (mem_iInter.mp hd ⟨(p,x),hpx⟩).elim (fun h => h hx) (fun h => hp h)
  rw [lt_csSup_iff hbd hne]
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,ha⟩
    exact ⟨q,hq,ha⟩
  · rintro ⟨q,hq,ha⟩
    exact ⟨(q : ℝ),⟨q,hq,rfl⟩,ha⟩

private theorem cutReading_measurable {Ω : Type*} [MeasurableSpace Ω] {E : ℚ → Set Ω}
    (hE : ∀ q, MeasurableSet (E q)) : Measurable (cutReading E) := by
  refine measurable_of_Ioi fun a => ?_
  let S : Set Ω := (cutDomain E ∩ ⋃ q : {q : ℚ // a < (q : ℝ)}, E q.val) ∪
    (if a < 0 then (cutDomain E)ᶜ else ∅)
  have hS : MeasurableSet S := by
    unfold S
    apply MeasurableSet.union ((measurableSet_cutDomain hE).inter
      (MeasurableSet.iUnion fun q : {q : ℚ // a < (q : ℝ)} => hE q.val))
    split
    · exact (measurableSet_cutDomain hE).compl
    · exact MeasurableSet.empty
  convert hS using 1
  ext ω
  change a < cutReading E ω ↔ ω ∈ S
  by_cases h : ω ∈ cutDomain E
  · rw [cutReading_lt_iff h]
    simp only [S,mem_union,mem_inter_iff,h,true_and,mem_iUnion]
    have he : ω ∉ (if a < 0 then (cutDomain E)ᶜ else ∅) := by split <;> simp [h]
    rw [or_iff_left he]
    exact ⟨fun ⟨q,hq,ha⟩ => ⟨⟨q,ha⟩,hq⟩,fun ⟨q,hq⟩ => ⟨q.val,hq,q.property⟩⟩
  · by_cases ha : a < 0 <;> simp [cutReading,S,h,ha]

private theorem cutReading_tag {Ω : Type*} {E : ℚ → Set Ω} {ω : Ω}
    (h : ω ∈ cutDomain E) (p : ℚ) : ω ∈ E p ↔ (p : ℝ) < cutReading E ω := by
  rw [cutReading_lt_iff h]
  constructor
  · intro hp
    obtain hnp | hl := mem_iInter.mp h.2 p
    · exact (hnp hp).elim
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hl
      exact ⟨q.val,hq,by exact_mod_cast q.property⟩
  · rintro ⟨q,hq,hpq⟩
    have hpq' : p < q := by exact_mod_cast hpq
    exact (mem_iInter.mp h.1.2 ⟨(p,q),hpq'⟩).resolve_left (fun h => h hq)

/-- Every internally valid Dedekind real has a measurable physical reading
under the same Boolean condition, including reals that vary with the forcing. -/
theorem exists_dedekindReading {I : Type} {C : Name I} {Γ : B I}
    (hC : Γ ≤ rationalDedekindCutValue C) :
    ∃ f : Sample I → ℝ, ∃ hf : Measurable f, Γ ≤ C =ᴮ measurableRationalCutName f hf := by
  have hE (q : ℚ) : ∃ A : Set (Sample I), ∃ hA : MeasurableSet A,
      (ofSet A hA : B I) = (rationalNameTag q ∈ᴮ C) := by
    obtain ⟨A,hA,he⟩ := (rationalNameTag q ∈ᴮ C).property
    exact ⟨A,hA,Subtype.ext he⟩
  choose E hE hRep using hE
  let f := cutReading E
  let hf := cutReading_measurable hE
  refine ⟨f,hf,cut_eq_of_tags (hC.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))
    (le_top.trans (measurableRationalCutName_subset f hf)) (fun q => ?_)⟩
  let S := cutDomain E
  let hS := measurableSet_cutDomain hE
  have hΓ := guard_le_cutDomain hC E hE hRep
  have ha : (ofSet S hS : B I) ⊓ ofSet (E q) (hE q) =
      ofSet S hS ⊓ ofSet {ω | (q : ℝ) < f ω} (measurableSet_lt measurable_const hf) := by
    rw [← ofSet_inter,← ofSet_inter]
    apply ofSet_congr _ _ _
    ext ω
    exact ⟨fun h => ⟨h.1,(cutReading_tag h.1 q).mp h.2⟩,
      fun h => ⟨h.1,(cutReading_tag h.1 q).mpr h.2⟩⟩
  rw [← hRep,measurableRationalCutName_mem_tag f hf q]
  calc
    Γ ⊓ ofSet (E q) (hE q) = Γ ⊓ ((ofSet S hS : B I) ⊓ ofSet (E q) (hE q)) := by
      rw [← inf_assoc,inf_eq_left.mpr hΓ]
    _ = Γ ⊓ ((ofSet S hS : B I) ⊓ ofSet {ω | (q : ℝ) < f ω} (measurableSet_lt measurable_const hf)) := by rw [ha]
    _ = _ := by rw [← inf_assoc,inf_eq_left.mpr hΓ]; rfl

theorem exists_dedekindSpaceReading {I : Type} {C : Name I} {Γ : B I}
    (hC : Γ ≤ C ∈ᴮ dedekindCutSpace I) :
    ∃ f : Sample I → ℝ, ∃ hf : Measurable f, Γ ≤ C =ᴮ measurableRationalCutName f hf :=
  exists_dedekindReading (hC.trans_eq (dedekindCutSpace_mem C))

#print axioms dedekindCutSpace_mem
#print axioms exists_dedekindSpaceReading

end A4RationalCovers
