import A4RationalRandomPoint

/-! The order of the actual Boolean-valued Dedekind reals agrees with the
order of their measurable readings. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4RationalCovers

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I

/-- Inclusion of the names of the strict rational lower cuts is exactly the
event that the corresponding measurable real numbers are ordered. -/
theorem measurableRationalCutName_subset_eq {I : Type} (f g : Sample I → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    (measurableRationalCutName f hf ⊆ᴮ measurableRationalCutName g hg) =
      (ofSet {ω | f ω ≤ g ω} (measurableSet_le hf hg) : Algebra I) := by
  let F := measurableRationalCutName f hf
  let G := measurableRationalCutName g hg
  let Q := rationalNameCarrier I
  let P (q : RandomRationalName I) : Algebra I := (q ∈ᴮ F) ⟹ (q ∈ᴮ G)
  have hExt : bSet.B_ext P := bSet.B_ext_imp (h₁ := bSet.B_ext_mem_left) (h₂ := bSet.B_ext_mem_left)
  have hRestrict : (F ⊆ᴮ G) = ⨅ q : RandomRationalName I, (q ∈ᴮ Q) ⟹ P q := by
    rw [bSet.subset_unfold']
    apply le_antisymm
    · exact le_iInf fun q => (iInf_le P q).trans (deduction.mp inf_le_left)
    · apply le_iInf
      intro q
      rw [← deduction]
      let Γ := (⨅ z : RandomRationalName I, (z ∈ᴮ Q) ⟹ P z) ⊓ (q ∈ᴮ F)
      have hq : Γ ≤ q ∈ᴮ Q :=
        bSet.mem_of_mem_subset (le_top.trans (measurableRationalCutName_subset f hf)) inf_le_right
      have hP : Γ ≤ P q :=
        (le_inf (inf_le_left.trans (iInf_le _ q)) hq).trans bv_imp_elim
      exact (le_inf hP inf_le_right).trans bv_imp_elim
  let A (q : ℚ) : Set (Sample I) := {ω | (q : ℝ) < f ω}ᶜ ∪ {ω | (q : ℝ) < g ω}
  have hA (q : ℚ) : MeasurableSet (A q) :=
    (measurableSet_lt measurable_const hf).compl.union (measurableSet_lt measurable_const hg)
  have hP (q : ℚ) : P (rationalNameTag q) = ofSet (A q) (hA q) := by
    unfold P
    rw [measurableRationalCutName_mem_tag f hf q,measurableRationalCutName_mem_tag g hg q]
    change ((ofSet {ω : Sample I | (q : ℝ) < f ω} (measurableSet_lt measurable_const hf) : Algebra I)ᶜ ⊔
      ofSet {ω : Sample I | (q : ℝ) < g ω} (measurableSet_lt measurable_const hg)) = _
    rw [← ofSet_compl]
    rfl
  change (F ⊆ᴮ G) = _
  rw [hRestrict,rationalNameCarrier_all _ hExt]
  simp_rw [hP]
  rw [← ofSet_iInter A hA]
  apply ofSet_congr _ _ _
  ext ω
  rw [mem_iInter]
  constructor
  · intro h
    change f ω ≤ g ω
    by_contra! hgt
    obtain ⟨q,hgq,hqf⟩ := exists_rat_btwn hgt
    exact (h q).elim (fun h => h hqf) (fun h => hgq.not_gt h)
  · intro h q
    change f ω ≤ g ω at h
    by_cases hq : (q : ℝ) < f ω
    · exact Or.inr (hq.trans_le h)
    · exact Or.inl hq

/-- Strict Dedekind order is noninclusion in the reverse direction. -/
theorem measurableRationalCutName_lt_eq {I : Type} (f g : Sample I → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    ((measurableRationalCutName g hg ⊆ᴮ measurableRationalCutName f hf)ᶜ : Algebra I) =
      (ofSet {ω | f ω < g ω} (measurableSet_lt hf hg) : Algebra I) := by
  rw [measurableRationalCutName_subset_eq,← ofSet_compl]
  apply ofSet_congr _ _ _
  ext ω
  exact not_le (a := g ω) (b := f ω)

#print axioms measurableRationalCutName_subset_eq
#print axioms measurableRationalCutName_lt_eq

private abbrev Name (I : Type) := RandomRationalName I

private def constantCut {I : Type} (a : ℝ) : Name I :=
  measurableRationalCutName (fun _ : Sample I => a) measurable_const

private def belowConstant {I : Type} (C : Name I) (a : ℝ) : Algebra I :=
  (constantCut a ⊆ᴮ C)ᶜ

private theorem belowConstant_ext {I : Type} (a : ℝ) : bSet.B_ext (fun C : Name I => belowConstant C a) :=
  bSet.B_ext_neg (h := bSet.B_ext_subset_right)

private abbrev Reading (I : Type) := {f : Sample I → ℝ // Measurable f}

private def readingCut {I : Type} (f : Reading I) : Name I :=
  measurableRationalCutName f.val f.property

private def checkedCutComparison {I : Type} {K : Type} (pairAt : K → Name I → Name I) (limit : K → ℝ) : Name I :=
  bSet.mk (K × Reading I) (fun z => pairAt z.1 (readingCut z.2))
    (fun z => belowConstant (readingCut z.2) (limit z.1))

private theorem checkedCutComparison_mem {I K : Type} (pairAt : K → Name I → Name I) (limit : K → ℝ)
    (same : ∀ k C D, (pairAt k C =ᴮ pairAt k D) ≤ C =ᴮ D)
    (other : ∀ k l C D, k ≠ l → (pairAt k C =ᴮ pairAt l D) ≤ ⊥) (k : K) (f : Reading I) :
    (pairAt k (readingCut f) ∈ᴮ checkedCutComparison pairAt limit) = belowConstant (readingCut f) (limit k) := by
  let C := readingCut f
  rw [bSet.mem_unfold]
  change (⨆ z : K × Reading I, belowConstant (readingCut z.2) (limit z.1) ⊓
    (pairAt k C =ᴮ pairAt z.1 (readingCut z.2))) = belowConstant C (limit k)
  apply le_antisymm _ (le_iSup_of_le (k,f) (le_inf le_rfl bSet.bv_refl))
  apply iSup_le
  rintro ⟨l,g⟩
  let D := readingCut g
  by_cases h : k = l
  · subst l
    exact (le_inf (inf_le_right.trans (bSet.bv_symm (same k C D))) inf_le_left).trans
      (belowConstant_ext (limit k) D C)
  · exact (inf_le_right.trans (other k l C D h)).trans bot_le

/-- The model's strict comparison relation with a checked rational, used to
form the sublevel sets in the completed training space. -/
private def realRatCompareEntry {I : Type} (q : ℚ) (p : Name I) : Name I :=
  bSet.pair p (rationalNameTag q)

def realRatLessGraph (I : Type) : Name I :=
  checkedCutComparison realRatCompareEntry (fun q : ℚ => (q : ℝ))

theorem realRatLessGraph_mem {I : Type} (q : ℚ) (f : Sample I → ℝ) (hf : Measurable f) :
    (bSet.pair (measurableRationalCutName f hf) (rationalNameTag q) ∈ᴮ realRatLessGraph I) =
      (ofSet {ω | f ω < (q : ℝ)} (measurableSet_lt hf measurable_const) : Algebra I) := by
  change (realRatCompareEntry q (readingCut ⟨f,hf⟩) ∈ᴮ realRatLessGraph I) = _
  unfold realRatLessGraph
  rw [checkedCutComparison_mem realRatCompareEntry _ ?_ ?_ q ⟨f,hf⟩]
  · exact measurableRationalCutName_lt_eq f (fun _ => (q : ℝ)) hf measurable_const
  · intro k C D
    exact (bSet.pair_eq_pair_iff.mp le_rfl).1
  · intro k l C D h
    exact (bSet.pair_eq_pair_iff.mp le_rfl).2.trans_eq (rationalNameTag_neq h)

private def gridCompareEntry {I : Type} (k : ℕ × ℚ) (p : Name I) : Name I :=
  bSet.pair (bSet.pair (bSet.of_nat k.1) p) (rationalNameTag k.2)

/-- The scalar mesh-margin comparison table used by `gridBelowFormula`. -/
def gridLessGraph (I : Type) : Name I :=
  checkedCutComparison gridCompareEntry (fun k => 1 - (k.2 : ℝ) - 1 / (k.1 : ℝ))

theorem gridLessGraph_mem {I : Type} (m : ℕ) (q : ℚ) (f : Sample I → ℝ) (hf : Measurable f) :
    (bSet.pair (bSet.pair (bSet.of_nat m) (measurableRationalCutName f hf))
      (rationalNameTag q) ∈ᴮ gridLessGraph I) =
      (ofSet {ω | f ω + 1 / (m : ℝ) < 1 - (q : ℝ)}
        (measurableSet_lt (hf.add measurable_const) measurable_const) : Algebra I) := by
  change (gridCompareEntry (m,q) (readingCut ⟨f,hf⟩) ∈ᴮ gridLessGraph I) = _
  unfold gridLessGraph
  rw [checkedCutComparison_mem _ _ ?_ ?_ (m,q) ⟨f,hf⟩]
  · refine (measurableRationalCutName_lt_eq f (fun _ => 1 - (q : ℝ) - 1 / (m : ℝ)) hf measurable_const).trans ?_
    apply ofSet_congr _ _ _
    ext ω
    exact lt_sub_iff_add_lt (a := f ω) (b := 1 / (m : ℝ)) (c := 1 - (q : ℝ))
  · intro k C D
    exact (bSet.pair_eq_pair_iff.mp (bSet.pair_eq_pair_iff.mp le_rfl).1).2
  · rintro ⟨m₁,q₁⟩ ⟨m₂,q₂⟩ C D h
    have hPair := bSet.pair_eq_pair_iff.mp (show (gridCompareEntry (m₁,q₁) C =ᴮ gridCompareEntry (m₂,q₂) D) ≤ _ from le_rfl)
    by_cases hm : m₁ = m₂
    · have hq : q₁ ≠ q₂ := fun hq => h (Prod.ext hm hq)
      exact hPair.2.trans_eq (rationalNameTag_neq hq)
    · exact (bSet.pair_eq_pair_iff.mp hPair.1).1.trans_eq (bSet.of_nat_inj' hm)

#print axioms realRatLessGraph_mem
#print axioms gridLessGraph_mem

end A4RationalCovers
