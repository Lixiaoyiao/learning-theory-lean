import A4NamedCircleTargets
import A4NamedSmallCutPrefixes

/-! For a fixed named row, the actual shared-prefix test has a jointly
measurable realization even when the row mixes different countable ranks. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers
open LeanPapers.DirectSums.Risk.MeasurableEventGerm MeasureTheory Set Filter Lattice
open scoped bSet Flypitch Cardinal Classical

noncomputable section

namespace A4MarkedCircle

private abbrev I := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev Sample := I → ℕ → Bool
private abbrev B := RandomRealProbabilityAlgebra I
private abbrev Name := RandomRationalName I
private abbrev Index := smallLebesgueCutFamily.type
private abbrev Earlier (i : Index) := {j : Index // smallLebesgueCutRank j ≤ smallLebesgueCutRank i}

private def possibleRows (C : Name) := {i : Index // (C =ᴮ smallLebesgueCutFamily.func i) ≠ ⊥}

private theorem possibleRows_countable (C : Name) : Countable (possibleRows C) := by
  apply MeasurableEventGerm.countable_antichain (fun i : possibleRows C => (C =ᴮ smallLebesgueCutFamily.func i.val))
    (fun i => i.property)
  intro i j hij
  apply disjoint_iff_inf_le.mpr
  have hEq := bSet.bv_trans (bSet.bv_symm inf_le_left) (inf_le_right :
    ((C =ᴮ smallLebesgueCutFamily.func i.val) ⊓ (C =ᴮ smallLebesgueCutFamily.func j.val)) ≤ _)
  exact hEq.trans_eq (smallLebesgueCutFamily_func_ne (fun he => hij (Subtype.ext he)))

private theorem prefixValue_rows (C z : Name) :
    (bSet.pair C z ∈ᴮ smallLebesgueCutPrefixRelation) =
      ⨆ i : possibleRows C, (C =ᴮ smallLebesgueCutFamily.func i.val) ⊓ (z ∈ᴮ smallLebesgueCutPrefix i.val) := by
  apply le_antisymm
  · rw [bSet.mem_unfold]
    apply iSup_le
    intro q
    change ((⊤ : B) ⊓ (bSet.pair C z =ᴮ bSet.pair (smallLebesgueCutFamily.func q.val.1) (smallLebesgueCutFamily.func q.val.2))) ≤ _
    rw [top_inf_eq]
    have h := bSet.pair_eq_pair_iff.mp (le_rfl :
      (bSet.pair C z =ᴮ bSet.pair (smallLebesgueCutFamily.func q.val.1) (smallLebesgueCutFamily.func q.val.2)) ≤ _)
    by_cases he : (C =ᴮ smallLebesgueCutFamily.func q.val.1) = ⊥
    · exact (h.1.trans_eq he).trans bot_le
    · apply le_iSup_of_le (⟨q.val.1,he⟩ : possibleRows C)
      refine le_inf h.1 ?_
      rw [smallLebesgueCutPrefix_mem_value]
      exact le_iSup_of_le (⟨q.val.2,q.property⟩ : Earlier q.val.1) h.2
  · apply iSup_le
    intro i
    have hp : ((C =ᴮ smallLebesgueCutFamily.func i.val) ⊓ (z ∈ᴮ smallLebesgueCutPrefix i.val)) ≤
        bSet.pair (smallLebesgueCutFamily.func i.val) z ∈ᴮ smallLebesgueCutPrefixRelation :=
      inf_le_right.trans_eq (smallLebesgueCutPrefixRelation_row i.val z).symm
    exact bSet.mem_congr (bSet.pair_congr (bSet.bv_symm inf_le_left) bSet.bv_refl) bSet.bv_refl hp

private theorem readCircleEq (f g : Sample → G) (hf : Measurable f) (hg : Measurable g) :
    (namedCircleParam f hf =ᴮ namedCircleParam g hg) = (ofSet {ω | f ω = g ω} (measurableSet_eq_fun hf hg) : B) := by
  apply le_antisymm
  · let Γ := (namedCircleParam f hf =ᴮ namedCircleParam g hg)
    obtain ⟨A,hA,he⟩ := Γ.property
    have hΓ : (ofSet A hA : B) = Γ := Subtype.ext he
    change Γ ≤ _
    rw [← hΓ]
    exact (ofSet_le_iff hA (measurableSet_eq_fun hf hg)).mpr (namedCircleParam_eq_ae f g hf hg hA hΓ.le)
  · exact namedCircleParam_congr f g hf hg _ (ae_of_all _ (fun _ h => h))

/-- The actual named order row has a jointly measurable reading on the
physical sample and the circle parameter. Possible row ranks are countable
by the chain condition, with countably many earlier points in each rank. -/
theorem smallCirclePrefix_measured (C : Name) :
    ∃ E : Set (Sample × G), ∃ hE : MeasurableSet E, ∀ (f : Sample → G) (hf : Measurable f),
      (bSet.pair C (namedCircleParam f hf) ∈ᴮ smallLebesgueCutPrefixRelation) =
        (ofSet ((fun ω => (ω,f ω)) ⁻¹' E) (hE.preimage (measurable_id.prodMk hf)) : B) := by
  haveI : Countable (possibleRows C) := possibleRows_countable C
  have weight (i : possibleRows C) : ∃ A : Set Sample, ∃ hA : MeasurableSet A,
      (ofSet A hA : B) = (C =ᴮ smallLebesgueCutFamily.func i.val) := by
    obtain ⟨A,hA,he⟩ := (C =ᴮ smallLebesgueCutFamily.func i.val).property
    exact ⟨A,hA,Subtype.ext he⟩
  choose A hA hWeight using weight
  have hName (i : Index) : (⊤ : B) ≤ smallLebesgueCutFamily.func i ∈ᴮ circleParamSpace I :=
    bSet.mem_of_mem_subset smallLebesgueCutFamily_subset_circleParamSpace (bSet.mem_mk' smallLebesgueCutFamily i)
  choose q hq hQ using fun i => exists_circleParamReading (hName i)
  let parts (i : possibleRows C) (j : Earlier i.val) : Set (Sample × G) :=
    {z | z.1 ∈ A i} ∩ {z | z.2 = q j.val z.1}
  have hPart (i : possibleRows C) (j : Earlier i.val) : MeasurableSet (parts i j) :=
    ((hA i).preimage measurable_fst).inter (measurableSet_eq_fun measurable_snd ((hq j.val).comp measurable_fst))
  let E := ⋃ i : possibleRows C, ⋃ j : Earlier i.val, parts i j
  have hE : MeasurableSet E := MeasurableSet.iUnion (fun i => by
    letI := smallLebesgueCutPrefixIndex_countable i.val
    exact MeasurableSet.iUnion (hPart i))
  refine ⟨E,hE,fun f hf => ?_⟩
  let eval : Sample → Sample × G := fun ω => (ω,f ω)
  have hm : Measurable eval := measurable_id.prodMk hf
  have perPoint (j : Index) : (namedCircleParam f hf =ᴮ smallLebesgueCutFamily.func j) =
      (ofSet {ω | f ω = q j ω} (measurableSet_eq_fun hf (hq j)) : B) := by
    have he : (namedCircleParam f hf =ᴮ smallLebesgueCutFamily.func j) =
        (namedCircleParam f hf =ᴮ namedCircleParam (q j) (hq j)) := by
      exact le_antisymm (bSet.bv_trans le_rfl (le_top.trans (hQ j))) (bSet.bv_trans le_rfl (le_top.trans (bSet.bv_symm (hQ j))))
    exact he.trans (readCircleEq f (q j) hf (hq j))
  change (bSet.pair C (namedCircleParam f hf) ∈ᴮ smallLebesgueCutPrefixRelation) = (ofSet (eval ⁻¹' E) (hE.preimage hm) : B)
  let EV (i : possibleRows C) : Set Sample := eval ⁻¹' ⋃ j : Earlier i.val, parts i j
  have hEV (i : possibleRows C) : MeasurableSet (EV i) := by
    letI := smallLebesgueCutPrefixIndex_countable i.val
    exact (MeasurableSet.iUnion (hPart i)).preimage hm
  have hOuter : (ofSet (eval ⁻¹' E) (hE.preimage hm) : B) = ⨆ i : possibleRows C, ofSet (EV i) (hEV i) :=
    (ofSet_congr (show eval ⁻¹' E = ⋃ i, EV i from preimage_iUnion) _ (MeasurableSet.iUnion hEV)).trans
      (ofSet_iUnion EV hEV)
  rw [prefixValue_rows,hOuter]
  apply iSup_congr
  intro i
  letI := smallLebesgueCutPrefixIndex_countable i.val
  let V (j : Earlier i.val) := eval ⁻¹' parts i j
  have hV (j : Earlier i.val) : MeasurableSet (V j) := (hPart i j).preimage hm
  have hInner : (ofSet (EV i) (hEV i) : B) = ⨆ j : Earlier i.val, ofSet (V j) (hV j) :=
    (ofSet_congr (show EV i = ⋃ j, V j from preimage_iUnion) _ (MeasurableSet.iUnion hV)).trans (ofSet_iUnion V hV)
  rw [smallLebesgueCutPrefix_mem_value,inf_iSup_eq',hInner]
  apply iSup_congr
  intro j
  rw [← hWeight i,perPoint j.val]
  exact (ofSet_inter (hA i) (measurableSet_eq_fun hf (hq j.val))).symm

#print axioms smallCirclePrefix_measured

end A4MarkedCircle
