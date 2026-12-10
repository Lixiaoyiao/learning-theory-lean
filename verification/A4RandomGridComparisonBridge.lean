import A4MeasuredCutArithmetic
import A4DedekindReadings
import A4GridNaturalGraphs
import A4CHRealRatLess
import A4CHNamedHahnEventOps

/-! The random-real representation tables and the canonical cut
comparison tables have the same Boolean membership on all names. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4RationalCovers A4BooleanReal A4GridNaturalGraphs
open MeasureTheory Set Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4Probability

open private gridBin gridBinPair floorGraph_mem_cut asCut readingCut from A4GridNaturalGraphs
open private floorWeight floorKey gridLessKey from A4BooleanGridArithmetic

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev Reading (I : Type) := {f : Sample I → ℝ // Measurable f}

private def readCut {I : Type} (u : Reading I) : Name I := measurableRationalCutName u.val u.property

private theorem readCut_typed {I : Type} (u : Reading I)
    (hR : (⊤ : B I) ≤ dedekindCutSpace I =ᴮ roundedCutCarrier (B I)) :
    (⊤ : B I) ≤ readCut u ∈ᴮ roundedCutCarrier (B I) := by
  have h : (⊤ : B I) ≤ readCut u ∈ᴮ dedekindCutSpace I := by
    rw [readCut,dedekindCutSpace_mem,measurableRationalCut_isDedekind]
  exact bSet.mem_congr bSet.bv_refl hR h

private theorem constantReading_subset_checked {I : Type} (a : ℚ) (C : Name I) :
    (measurableRationalCutName (fun _ : Sample I => (a : ℝ)) measurable_const ⊆ᴮ C) =
      (checkedCut a ⊆ᴮ C) := by
  have h := measurableRationalCut_const_rat (I := I) a
  exact le_antisymm
    ((le_inf (le_top.trans h) le_rfl).trans (bSet.B_ext_subset_left _ _))
    ((le_inf (le_top.trans (bSet.bv_symm h)) le_rfl).trans (bSet.B_ext_subset_left _ _))

private theorem checkedLess_reading_event {I : Type} (a : ℚ) (u : Reading I) :
    ((checkedCut a ⊆ᴮ readCut u)ᶜ : B I) =
      ofSet {ω : Sample I | u.val ω < (a : ℝ)} (measurableSet_lt u.property measurable_const) := by
  rw [← constantReading_subset_checked]
  exact measurableRationalCutName_lt_eq u.val (fun _ => (a : ℝ)) u.property measurable_const

private theorem realRatLess_reading {I : Type} (hR : (⊤ : B I) ≤ dedekindCutSpace I =ᴮ roundedCutCarrier (B I))
    (q : ℚ) (u : Reading I) :
    (bSet.pair (readCut u) (rationalTag q) ∈ᴮ realRatLessGraph I) =
      (bSet.pair (readCut u) (rationalTag q) ∈ᴮ modelRealRationalLessGraph (B I)) := by
  rw [modelRealRationalLessGraph_mem,top_unique (readCut_typed u hR),top_inf_eq,checkedLess_reading_event]
  exact realRatLessGraph_mem q u.val u.property

private theorem floor_reading {I : Type} (hR : (⊤ : B I) ≤ dedekindCutSpace I =ᴮ roundedCutCarrier (B I))
    (m j : ℕ) (u : Reading I) :
    (gridBinPair m j (readCut u) ∈ᴮ floorGraph I) =
      (floorKey (m,j) (readCut u) ∈ᴮ modelFloorGraph (B I)) := by
  change (gridBinPair m j (readingCut u) ∈ᴮ floorGraph I) =
    (floorKey (m,j) (readCut u) ∈ᴮ modelFloorGraph (B I))
  rw [floorGraph_mem_cut m j u,modelFloorGraph_mem,top_unique (readCut_typed u hR),top_inf_eq]
  change gridBin m j (readCut u) = floorWeight (m,j) (readCut u)
  have hLo : (asCut ((j : ℝ)/(m : ℝ)) ⊆ᴮ readCut u) = (checkedCut ((j : ℚ)/m) ⊆ᴮ readCut u) := by
    simpa only [asCut,Rat.cast_div,Rat.cast_natCast] using constantReading_subset_checked ((j : ℚ)/m) (readCut u)
  have hHi : (asCut (((j : ℝ)+1)/(m : ℝ)) ⊆ᴮ readCut u) = (checkedCut (((j : ℚ)+1)/m) ⊆ᴮ readCut u) := by
    simpa only [asCut,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] using
      constantReading_subset_checked (((j : ℚ)+1)/m) (readCut u)
  simp only [gridBin,floorWeight,hLo,hHi]

private theorem gridLess_reading {I : Type} (hR : (⊤ : B I) ≤ dedekindCutSpace I =ᴮ roundedCutCarrier (B I))
    (m : ℕ) (q : ℚ) (u : Reading I) :
    (gridLessKey (m,q) (readCut u) ∈ᴮ gridLessGraph I) =
      (gridLessKey (m,q) (readCut u) ∈ᴮ modelGridLessGraph (B I)) := by
  have hm := modelGridLessGraph_mem m q (readCut u)
  change (gridLessKey (m,q) (readCut u) ∈ᴮ modelGridLessGraph (B I)) = _ at hm
  have hn := gridLessGraph_mem m q u.val u.property
  change (gridLessKey (m,q) (readCut u) ∈ᴮ gridLessGraph I) = _ at hn
  rw [hm,hn,top_unique (readCut_typed u hR),top_inf_eq,checkedLess_reading_event]
  apply ofSet_congr _ _ _
  ext ω
  change u.val ω + 1/(m : ℝ) < 1-(q : ℝ) ↔ u.val ω < ((1-q-1/(m : ℚ) : ℚ) : ℝ)
  simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,lt_sub_iff_add_lt]

private theorem wholeComparison_eq {I K : Type} {L G : Name I} (key : K → Name I → Name I)
    (hR : (⊤ : B I) ≤ dedekindCutSpace I =ᴮ roundedCutCarrier (B I))
    (oldEntries : ∀ i : L.type, ∃ k : K, ∃ f : Reading I, L.func i = key k (readCut f))
    (newEntries : ∀ i : G.type, ∃ k : K, ∃ C : Name I, G.func i = key k C ∧ G.bval i ≤ C ∈ᴮ roundedCutCarrier (B I))
    (rowEq : ∀ (k : K) (f : Reading I), (key k (readCut f) ∈ᴮ L) = (key k (readCut f) ∈ᴮ G))
    (keyCongr : ∀ (k : K) {C D : Name I} {Γ : B I}, Γ ≤ C =ᴮ D → Γ ≤ key k C =ᴮ key k D) :
    (⊤ : B I) ≤ L =ᴮ G := by
  apply bSet.subset_ext
  · apply A4CH.namedEvent_subset_of_mem
    intro z
    rw [top_inf_eq,bSet.mem_unfold]
    apply iSup_le
    intro i
    obtain ⟨k,f,h⟩ := oldEntries i
    let Γ := L.bval i ⊓ (z =ᴮ L.func i)
    have hi : Γ ≤ L.func i ∈ᴮ L := bSet.mem_mk'' (x := L) (a := i) inf_le_left
    rw [h,rowEq] at hi
    exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans_eq (congrArg (fun x => z =ᴮ x) h))) bSet.bv_refl hi
  · apply A4CH.namedEvent_subset_of_mem
    intro z
    rw [top_inf_eq,bSet.mem_unfold]
    apply iSup_le
    intro i
    obtain ⟨k,C,hRow,hC⟩ := newEntries i
    let Γ := G.bval i ⊓ (z =ᴮ G.func i)
    have ht : Γ ≤ C ∈ᴮ dedekindCutSpace I :=
      bSet.mem_congr bSet.bv_refl (bSet.bv_symm (le_top.trans hR)) (inf_le_left.trans hC)
    obtain ⟨f,hf,hfEq⟩ := exists_dedekindSpaceReading ht
    let u : Reading I := ⟨f,hf⟩
    have hKey : Γ ≤ key k C =ᴮ key k (readCut u) := keyCongr k hfEq
    have hi : Γ ≤ G.func i ∈ᴮ G := bSet.mem_mk'' (x := G) (a := i) inf_le_left
    rw [hRow] at hi
    have hj := bSet.mem_congr hKey bSet.bv_refl hi
    rw [← rowEq] at hj
    have hz : Γ ≤ z =ᴮ key k C := inf_le_right.trans_eq (congrArg (fun x => z =ᴮ x) hRow)
    exact bSet.mem_congr (bSet.bv_symm (bSet.bv_trans hz hKey)) bSet.bv_refl hj

theorem realRatLessGraph_eq_canonical {I : Type}
    (hR : (⊤ : B I) ≤ dedekindCutSpace I =ᴮ roundedCutCarrier (B I)) :
    (⊤ : B I) ≤ realRatLessGraph I =ᴮ modelRealRationalLessGraph (B I) := by
  let R := roundedCutCarrier (B I)
  apply wholeComparison_eq (fun (q : ℚ) C => bSet.pair C (rationalTag q)) hR
  · rintro ⟨q,f⟩
    exact ⟨q,f,rfl⟩
  · rintro ⟨q,i⟩
    exact ⟨q,R.func i,rfl,bSet.mem_mk'' (x := R) (a := i) inf_le_left⟩
  · exact realRatLess_reading hR
  · intro q C D Γ h
    exact bSet.pair_congr h bSet.bv_refl

theorem floorGraph_eq_canonical {I : Type}
    (hR : (⊤ : B I) ≤ dedekindCutSpace I =ᴮ roundedCutCarrier (B I)) :
    (⊤ : B I) ≤ floorGraph I =ᴮ modelFloorGraph (B I) := by
  let R := roundedCutCarrier (B I)
  apply wholeComparison_eq (fun (k : ℕ × ℕ) C => floorKey k C) hR
  · rintro ⟨k,f⟩
    exact ⟨k,f,rfl⟩
  · rintro ⟨k,i⟩
    exact ⟨k,R.func i,rfl,bSet.mem_mk'' (x := R) (a := i) inf_le_left⟩
  · rintro ⟨m,j⟩ f
    exact floor_reading hR m j f
  · intro k C D Γ h
    exact bSet.pair_congr (bSet.pair_congr bSet.bv_refl h) bSet.bv_refl

theorem gridLessGraph_eq_canonical {I : Type}
    (hR : (⊤ : B I) ≤ dedekindCutSpace I =ᴮ roundedCutCarrier (B I)) :
    (⊤ : B I) ≤ gridLessGraph I =ᴮ modelGridLessGraph (B I) := by
  let R := roundedCutCarrier (B I)
  apply wholeComparison_eq (fun (k : ℕ × ℚ) C => gridLessKey k C) hR
  · rintro ⟨k,f⟩
    exact ⟨k,f,rfl⟩
  · rintro ⟨k,i⟩
    exact ⟨k,R.func i,rfl,bSet.mem_mk'' (x := R) (a := i) inf_le_left⟩
  · rintro ⟨m,q⟩ f
    exact gridLess_reading hR m q f
  · intro k C D Γ h
    exact bSet.pair_congr (bSet.pair_congr bSet.bv_refl h) bSet.bv_refl

#print axioms realRatLessGraph_eq_canonical
#print axioms floorGraph_eq_canonical
#print axioms gridLessGraph_eq_canonical

end A4Probability
