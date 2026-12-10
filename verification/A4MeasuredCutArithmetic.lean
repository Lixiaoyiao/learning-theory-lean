import A4NamedProbabilitySections
import A4BooleanDedekindCuts
import A4CHDominatedCutContinuity

/-! Exact rational-cut arithmetic for real-valued measurable readings
in the random model. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4BooleanReal
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4Probability

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I

theorem measurableRationalCut_const_rat {I : Type} (q : ℚ) :
    (⊤ : B I) ≤ measurableRationalCutName (fun _ : Sample I => (q : ℝ)) measurable_const =ᴮ checkedCut q := by
  have he (r : ℚ) : (rationalTag r ∈ᴮ measurableRationalCutName
      (fun _ : Sample I => (q : ℝ)) measurable_const) = (rationalTag r ∈ᴮ (checkedCut q : bSet (B I))) := by
    rw [checkedCut_mem]
    change (rationalNameTag r ∈ᴮ measurableRationalCutName (fun _ : Sample I => (q : ℝ)) measurable_const) = _
    rw [measurableRationalCutName_mem_tag]
    by_cases h : r < q
    · rw [if_pos h]
      exact (ofSet_congr (show {ω : Sample I | (r : ℝ) < q} = univ from eq_univ_of_forall
        (fun _ => by exact_mod_cast h)) _ MeasurableSet.univ).trans ofSet_univ
    · rw [if_neg h]
      exact (ofSet_congr (show {ω : Sample I | (r : ℝ) < q} = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun _ hr => h (by exact_mod_cast hr))) _ MeasurableSet.empty).trans ofSet_empty
  exact bSet.subset_ext
    (cutSubset_of_checked bSet.check_set_of_indicator_subset (fun r => inf_le_right.trans_eq (he r)))
    (cutSubset_of_checked (cutName_subset _) (fun r => inf_le_right.trans_eq (he r).symm))

theorem measurableRationalCut_addCut {I : Type} (f g : Sample I → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    (⊤ : B I) ≤ addCut (measurableRationalCutName f hf) (measurableRationalCutName g hg) =ᴮ
      measurableRationalCutName (fun ω => f ω + g ω) (hf.add hg) := by
  have hSubset : (⊤ : B I) ≤ measurableRationalCutName (fun ω => f ω+g ω) (hf.add hg) ⊆ᴮ
      modelRationalNameCarrier (B I) := bSet.check_set_of_indicator_subset
  have hEq (q : ℚ) :
      (rationalTag q ∈ᴮ addCut (measurableRationalCutName f hf) (measurableRationalCutName g hg)) =
        (rationalTag q ∈ᴮ measurableRationalCutName (fun ω => f ω+g ω) (hf.add hg)) := by
    rw [addCut_mem]
    let P := {ab : ℚ × ℚ // q < ab.1 + ab.2}
    let E (p : P) : Set (Sample I) := {ω | (p.val.1 : ℝ) < f ω} ∩ {ω | (p.val.2 : ℝ) < g ω}
    have hE (p : P) : MeasurableSet (E p) :=
      (measurableSet_lt measurable_const hf).inter (measurableSet_lt measurable_const hg)
    have he (p : P) :
        (rationalTag p.val.1 ∈ᴮ measurableRationalCutName f hf) ⊓
          (rationalTag p.val.2 ∈ᴮ measurableRationalCutName g hg) = ofSet (E p) (hE p) := by
      change (rationalNameTag p.val.1 ∈ᴮ measurableRationalCutName f hf) ⊓
        (rationalNameTag p.val.2 ∈ᴮ measurableRationalCutName g hg) = _
      rw [measurableRationalCutName_mem_tag,measurableRationalCutName_mem_tag,← ofSet_inter]
      rfl
    simp only [he]
    rw [← ofSet_iUnion E hE]
    have hSet : (⋃ p : P, E p) = {ω | (q : ℝ) < f ω + g ω} := by
      ext ω
      constructor
      · intro h
        obtain ⟨p,hp⟩ := mem_iUnion.mp h
        have hq : (q : ℝ) < (p.val.1 : ℝ) + (p.val.2 : ℝ) := by exact_mod_cast p.property
        exact hq.trans (add_lt_add hp.1 hp.2)
      · intro h
        obtain ⟨a,ha₁,ha₂⟩ := exists_rat_btwn (show (q : ℝ) - g ω < f ω by
          have hq : (q : ℝ) < f ω + g ω := h
          linarith)
        obtain ⟨b,hb₁,hb₂⟩ := exists_rat_btwn (show (q : ℝ) - (a : ℝ) < g ω by linarith)
        have hab : q < a+b := by exact_mod_cast (show (q : ℝ) < (a : ℝ)+(b : ℝ) by linarith)
        exact mem_iUnion.mpr ⟨⟨(a,b),hab⟩,ha₂,hb₂⟩
    change _ = (rationalNameTag q ∈ᴮ measurableRationalCutName (fun ω => f ω+g ω) (hf.add hg))
    rw [measurableRationalCutName_mem_tag]
    exact ofSet_congr hSet _ _
  exact bSet.subset_ext
    (cutSubset_of_checked (cutName_subset _) (fun q => inf_le_right.trans_eq (hEq q)))
    (cutSubset_of_checked hSubset (fun q => inf_le_right.trans_eq (hEq q).symm))

#print axioms measurableRationalCut_addCut

theorem measurableRationalCut_countableSup {I : Type} (f : ℕ → Sample I → ℝ) (g : Sample I → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hSup : ∀ (ω : Sample I) (q : ℚ), (q : ℝ) < g ω ↔ ∃ n, (q : ℝ) < f n ω) :
    (⊤ : B I) ≤ A4CH.countableCutSup (fun n => measurableRationalCutName (f n) (hf n)) =ᴮ
      measurableRationalCutName g hg := by
  have he (q : ℚ) : (rationalTag q ∈ᴮ A4CH.countableCutSup (fun n => measurableRationalCutName (f n) (hf n))) =
      (rationalTag q ∈ᴮ measurableRationalCutName g hg) := by
    rw [A4CH.countableCutSup_mem]
    let E (n : ℕ) := {ω | (q : ℝ) < f n ω}
    have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const (hf n)
    have hm (n : ℕ) : (rationalTag q ∈ᴮ measurableRationalCutName (f n) (hf n)) = ofSet (E n) (hE n) :=
      measurableRationalCutName_mem_tag (f n) (hf n) q
    simp only [hm]
    rw [← ofSet_iUnion E hE]
    have hSet : (⋃ n, E n) = {ω | (q : ℝ) < g ω} := by
      ext ω
      exact mem_iUnion.trans (hSup ω q).symm
    exact (ofSet_congr hSet _ (measurableSet_lt measurable_const hg)).trans
      (measurableRationalCutName_mem_tag g hg q).symm
  exact bSet.subset_ext
    (cutSubset_of_checked (cutName_subset _) (fun q => inf_le_right.trans_eq (he q)))
    (cutSubset_of_checked bSet.check_set_of_indicator_subset (fun q => inf_le_right.trans_eq (he q).symm))

#print axioms measurableRationalCut_const_rat
#print axioms measurableRationalCut_countableSup

end A4Probability

