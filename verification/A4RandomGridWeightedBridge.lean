import A4RandomCutCarrierBridge
import A4MeasuredCutArithmetic
import A4GridWeightedAddition
import A4BooleanGridAddition
import A4CHNamedHahnEventOps

/-! The weighted update in the random model is the canonical
Dedekind sum and rational scaling on every named graph row. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4RationalCovers A4BooleanReal A4SectionRisk
open MeasureTheory Set Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4Probability

open private gridKey gridOutput readingCut weightedReading from A4GridWeightedAddition

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev Reading (I : Type) := {f : Sample I → ℝ // Measurable f}

theorem measurableRationalCut_scaleCut {I : Type} (a : ℚ) (ha : 0 ≤ a)
    (f : Sample I → ℝ) (hf : Measurable f) :
    (⊤ : B I) ≤ scaleCut a (measurableRationalCutName f hf) =ᴮ
      measurableRationalCutName (fun ω => (a : ℝ)*f ω) (measurable_const.mul hf) := by
  by_cases h : 0 < a
  · have hReal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast h
    have hEq (q : ℚ) :
        (rationalTag q ∈ᴮ scaleCut a (measurableRationalCutName f hf)) =
          (rationalTag q ∈ᴮ measurableRationalCutName (fun ω => (a : ℝ)*f ω) (measurable_const.mul hf)) := by
      rw [scaleCut_mem h]
      change (rationalNameTag (q/a) ∈ᴮ measurableRationalCutName f hf) =
        (rationalNameTag q ∈ᴮ measurableRationalCutName (fun ω => (a : ℝ)*f ω) (measurable_const.mul hf))
      rw [measurableRationalCutName_mem_tag,measurableRationalCutName_mem_tag]
      apply ofSet_congr _ _ _
      ext ω
      change ((q/a : ℚ) : ℝ) < f ω ↔ (q : ℝ) < (a : ℝ)*f ω
      rw [Rat.cast_div,div_lt_iff₀ hReal,mul_comm]
    have hScale : (⊤ : B I) ≤ scaleCut a (measurableRationalCutName f hf) ⊆ᴮ modelRationalNameCarrier (B I) := by
      rw [scaleCut,if_pos h]
      exact cutName_subset _
    exact bSet.subset_ext (cutSubset_of_checked hScale (fun q => inf_le_right.trans_eq (hEq q)))
      (cutSubset_of_checked (le_top.trans (measurableRationalCutName_subset _ _))
        (fun q => inf_le_right.trans_eq (hEq q).symm))
  · have hA : a = 0 := le_antisymm (le_of_not_gt h) ha
    subst a
    simpa only [scaleCut,lt_irrefl,if_false,Rat.cast_zero,zero_mul] using
      (bSet.bv_symm (measurableRationalCut_const_rat (I := I) 0))

private theorem weightedOutput_eq {I : Type} (m j : ℕ) (p u : Reading I) :
    (⊤ : B I) ≤ addCut (readingCut u) (scaleCut ((j : ℚ)/m) (readingCut p)) =ᴮ gridOutput (m,j,p,u) := by
  have h := measurableRationalCut_scaleCut ((j : ℚ)/m) (by positivity) p.val p.property
  refine bSet.bv_trans (addCut_congr bSet.bv_refl h) ?_
  simpa only [gridOutput,readingCut,weightedReading,Rat.cast_div,Rat.cast_natCast] using
    (measurableRationalCut_addCut u.val (fun ω => ((j : ℚ)/m : ℚ) * p.val ω)
      u.property (measurable_const.mul p.property))

private abbrev weightedKey {I : Type} (m j : ℕ) (P U : Name I) : Name I :=
  bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair P U))

set_option maxHeartbeats 1400000 in
theorem gridWeightedAdditionGraph_eq_canonical (I : Type) :
    (⊤ : B I) ≤ gridWeightedAdditionGraph I =ᴮ modelWeightedAddGraph (B I) := by
  let R := roundedCutCarrier (B I)
  let L := gridWeightedAdditionGraph I
  let G := modelWeightedAddGraph (B I)
  apply bSet.subset_ext
  · apply A4CH.namedEvent_subset_of_mem
    intro z
    rw [top_inf_eq,bSet.mem_unfold]
    change (⨆ a : ℕ × ℕ × Reading I × Reading I, L.bval a ⊓ (z =ᴮ L.func a)) ≤ _
    apply iSup_le
    rintro ⟨m,j,p,u⟩
    let a : ℕ × ℕ × Reading I × Reading I := (m,j,p,u)
    let Γ := L.bval a ⊓ (z =ᴮ L.func a)
    let P := readingCut p
    let U := readingCut u
    let W := addCut U (scaleCut ((j : ℚ)/m) P)
    have hP : Γ ≤ P ∈ᴮ R := le_top.trans (measurableRationalCut_typed_rounded p.val p.property)
    have hU : Γ ≤ U ∈ᴮ R := le_top.trans (measurableRationalCut_typed_rounded u.val u.property)
    have hW : Γ ≤ bSet.pair (weightedKey m j P U) W ∈ᴮ G :=
      (modelWeightedAddGraph_eval m j P U hP hU).trans inf_le_right
    have hOut : Γ ≤ gridOutput a =ᴮ W := bSet.bv_symm (le_top.trans (weightedOutput_eq m j p u))
    have hz : Γ ≤ z =ᴮ bSet.pair (weightedKey m j P U) (gridOutput a) := inf_le_right
    exact bSet.mem_congr (bSet.bv_symm (bSet.bv_trans hz (bSet.pair_congr bSet.bv_refl hOut))) bSet.bv_refl hW
  · apply A4CH.namedEvent_subset_of_mem
    intro z
    rw [top_inf_eq,bSet.mem_unfold]
    change (⨆ a : ℕ × ℕ × R.type × R.type, G.bval a ⊓ (z =ᴮ G.func a)) ≤ _
    apply iSup_le
    rintro ⟨m,j,p,u⟩
    let a : ℕ × ℕ × R.type × R.type := (m,j,p,u)
    let Γ := G.bval a ⊓ (z =ᴮ G.func a)
    let P := R.func p
    let U := R.func u
    let W := addCut U (scaleCut ((j : ℚ)/m) P)
    have heR : Γ ≤ R =ᴮ dedekindCutSpace I :=
      bSet.bv_symm (le_top.trans (dedekindCutSpace_eq_roundedCutCarrier I))
    have hP : Γ ≤ P ∈ᴮ dedekindCutSpace I :=
      bSet.mem_congr bSet.bv_refl heR (bSet.mem_mk'' (x := R) (a := p) (inf_le_left.trans inf_le_left))
    have hU : Γ ≤ U ∈ᴮ dedekindCutSpace I :=
      bSet.mem_congr bSet.bv_refl heR (bSet.mem_mk'' (x := R) (a := u) (inf_le_left.trans inf_le_right))
    obtain ⟨f,hf,hfEq⟩ := exists_dedekindSpaceReading hP
    obtain ⟨g,hg,hgEq⟩ := exists_dedekindSpaceReading hU
    let b : ℕ × ℕ × Reading I × Reading I := (m,j,⟨f,hf⟩,⟨g,hg⟩)
    have ha : Γ ≤ L.func b ∈ᴮ L := le_top.trans (bSet.mem_mk' L b)
    have hKey : Γ ≤ weightedKey m j P U =ᴮ gridKey b :=
      bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl (bSet.pair_congr hfEq hgEq))
    have hOut : Γ ≤ W =ᴮ gridOutput b :=
      bSet.bv_trans (addCut_congr hgEq (scaleCut_congr _ hfEq))
        (le_top.trans (weightedOutput_eq m j ⟨f,hf⟩ ⟨g,hg⟩))
    have hz : Γ ≤ z =ᴮ bSet.pair (weightedKey m j P U) W := inf_le_right
    exact bSet.mem_congr (bSet.bv_symm (bSet.bv_trans hz (bSet.pair_congr hKey hOut))) bSet.bv_refl ha

#print axioms measurableRationalCut_scaleCut
#print axioms gridWeightedAdditionGraph_eq_canonical

end A4Probability
