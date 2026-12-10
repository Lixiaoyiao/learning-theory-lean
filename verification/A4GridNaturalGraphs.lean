import A4CutComparison
import Mathlib.MeasureTheory.Function.Floor

/-! The ground natural arithmetic injected into the probability-grid formulas. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4GridNaturalGraphs

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (Algebra I)

private def naturalGraph (I : Type) (R : ℕ → ℕ → Prop) : Name I :=
  bSet.check'' (fun p : {p : ℕ × ℕ // R p.1 p.2} =>
    bSet.pair (bSet.of_nat p.1.1) (bSet.of_nat p.1.2))

private theorem naturalGraph_mem {I : Type} (R : ℕ → ℕ → Prop) [DecidableRel R] (a b : ℕ) :
    (bSet.pair (bSet.of_nat a) (bSet.of_nat b) ∈ᴮ naturalGraph I R) =
      if R a b then ⊤ else ⊥ := by
  rw [bSet.mem_unfold]
  change (⨆ p : {p : ℕ × ℕ // R p.1 p.2}, (⊤ : Algebra I) ⊓
    (bSet.pair (bSet.of_nat a) (bSet.of_nat b) =ᴮ bSet.pair (bSet.of_nat p.1.1) (bSet.of_nat p.1.2))) = _
  simp only [top_inf_eq]
  by_cases h : R a b
  · rw [if_pos h]
    exact le_antisymm le_top (le_iSup_of_le ⟨(a,b),h⟩ bSet.bv_refl)
  · rw [if_neg h]
    apply le_antisymm (iSup_le fun p => ?_) bot_le
    have hp := bSet.pair_eq_pair_iff.mp (show
      (bSet.pair (bSet.of_nat a : Name I) (bSet.of_nat b) =ᴮ
        bSet.pair (bSet.of_nat p.1.1) (bSet.of_nat p.1.2)) ≤ _ from le_rfl)
    by_cases ha : a = p.1.1
    · have hb : b ≠ p.1.2 := fun hb => h (by simpa only [← ha,← hb] using p.2)
      exact hp.2.trans_eq (bSet.of_nat_inj' hb)
    · exact hp.1.trans_eq (bSet.of_nat_inj' ha)

/-- Graph of the inclusive checked natural order, for the last grid cell. -/
def natOrderGraph (I : Type) : Name I :=
  naturalGraph I (fun a b : ℕ => a ≤ b)

/-- Checked successor graph, for consecutive partial sums and the final index. -/
def natSuccessorGraph (I : Type) : Name I :=
  naturalGraph I (fun j k => k = j+1)

theorem natOrderGraph_mem {I : Type} (a b : ℕ) :
    (bSet.pair (bSet.of_nat a) (bSet.of_nat b) ∈ᴮ natOrderGraph I) =
      if a ≤ b then ⊤ else ⊥ :=
  naturalGraph_mem (fun a b : ℕ => a ≤ b) a b

theorem natSuccessorGraph_mem {I : Type} (j k : ℕ) :
    (bSet.pair (bSet.of_nat j) (bSet.of_nat k) ∈ᴮ natSuccessorGraph I) =
      if k = j+1 then ⊤ else ⊥ :=
  naturalGraph_mem (fun j k => k = j+1) j k

def natZero (I : Type) : Name I := bSet.of_nat 0

theorem natZero_mem_omega {I : Type} : (natZero I ∈ᴮ bSet.omega) = ⊤ :=
  le_antisymm le_top bSet.of_nat_mem_omega

theorem natZero_eq_iff {I : Type} (j : ℕ) :
    ((bSet.of_nat j : Name I) =ᴮ natZero I) = if j = 0 then ⊤ else ⊥ := by
  by_cases h : j = 0
  · subst j
    rw [if_pos rfl]
    exact le_antisymm le_top bSet.bv_refl
  · rw [if_neg h]
    exact bSet.of_nat_inj' h

/-- The real zero at which a running probability sum starts. -/
def realZero (I : Type) : Name I :=
  measurableRationalCutName (fun _ : I → ℕ → Bool => (0:ℝ)) measurable_const

theorem realZero_mem_tag {I : Type} (q : ℚ) :
    (rationalNameTag q ∈ᴮ realZero I) = if (q:ℝ) < 0 then ⊤ else ⊥ := by
  unfold realZero
  rw [measurableRationalCutName_mem_tag]
  change (ofSet {ω : I → ℕ → Bool | (q:ℝ) < 0} _) = _
  by_cases h : (q:ℝ) < 0
  · rw [if_pos h]
    exact (ofSet_congr (by ext; simp [h]) _ MeasurableSet.univ).trans ofSet_univ
  · rw [if_neg h]
    exact (ofSet_congr (by ext; simp [h]) _ MeasurableSet.empty).trans ofSet_empty

/-- Strict order on checked rational tags, for the risk witness. -/
def ratLessGraph (I : Type) : Name I := bSet.check rationalStrictOrderTable

theorem ratLessGraph_mem {I : Type} (a b : ℚ) :
    (bSet.pair (rationalNameTag a) (rationalNameTag b) ∈ᴮ ratLessGraph I) =
      if a < b then ⊤ else ⊥ :=
  rationalNameLess_tags a b

private abbrev Reading (I : Type) := {f : (I → ℕ → Bool) → ℝ // Measurable f}

private def readingCut {I : Type} (f : Reading I) : Name I := measurableRationalCutName f.1 f.2

private def asCut {I : Type} (x : ℝ) : Name I :=
  measurableRationalCutName (fun _ : I → ℕ → Bool => x) measurable_const

private def gridBin {I : Type} (m j : ℕ) (C : Name I) : Algebra I :=
  if m = 0 then
    if j = 0 then ⊤ else ⊥
  else
    (if j = 0 then ⊤ else asCut ((j:ℝ)/(m:ℝ)) ⊆ᴮ C) ⊓ ((asCut (((j:ℝ)+1)/(m:ℝ)) ⊆ᴮ C)ᶜ)

private theorem gridBin_ext {I : Type} (m j : ℕ) : bSet.B_ext (gridBin (I := I) m j) := by
  unfold gridBin
  by_cases hm : m = 0
  · simp only [hm,if_true]
    exact bSet.B_ext_const
  · simp only [hm,if_false]
    have hLo : bSet.B_ext (fun C : Name I => if j = 0 then ⊤ else asCut ((j:ℝ)/(m:ℝ)) ⊆ᴮ C) := by
      by_cases hj : j = 0
      · simp only [hj,if_true]; exact bSet.B_ext_const
      · simp only [hj,if_false]; exact bSet.B_ext_subset_right
    exact bSet.B_ext_inf hLo (bSet.B_ext_neg (h := bSet.B_ext_subset_right))

private def gridBinPair {I : Type} (m j : ℕ) (C : Name I) : Name I :=
  bSet.pair (bSet.pair (bSet.of_nat m) C) (bSet.of_nat j)

/-- The floor graph uses the key `(m,p)` and gives the nonnegative
integer part of `m*p` by the two exact Dedekind endpoints. -/
def floorGraph (I : Type) : Name I :=
  bSet.mk ((ℕ × ℕ) × Reading I) (fun a => gridBinPair a.1.1 a.1.2 (readingCut a.2))
    (fun a => gridBin a.1.1 a.1.2 (readingCut a.2))

private theorem floorGraph_mem_cut {I : Type} (m j : ℕ) (f : Reading I) :
    (gridBinPair m j (readingCut f) ∈ᴮ floorGraph I) = gridBin m j (readingCut f) := by
  let C := readingCut f
  rw [bSet.mem_unfold]
  change (⨆ a : (ℕ × ℕ) × Reading I, gridBin a.1.1 a.1.2 (readingCut a.2) ⊓
    (gridBinPair m j C =ᴮ gridBinPair a.1.1 a.1.2 (readingCut a.2))) = _
  apply le_antisymm _ (le_iSup_of_le ((m,j),f) (le_inf le_rfl bSet.bv_refl))
  apply iSup_le
  rintro ⟨⟨k,l⟩,g⟩
  let D := readingCut g
  have hp := bSet.pair_eq_pair_iff.mp (le_rfl : (gridBinPair m j C =ᴮ gridBinPair k l D) ≤ _)
  have hq := bSet.pair_eq_pair_iff.mp hp.1
  by_cases hm : m = k
  · subst k
    by_cases hj : j = l
    · subst l
      exact (le_inf (inf_le_right.trans (bSet.bv_symm hq.2)) inf_le_left).trans (gridBin_ext m j D C)
    · exact (inf_le_right.trans (hp.2.trans_eq (bSet.of_nat_inj' hj))).trans bot_le
  · exact (inf_le_right.trans (hq.1.trans_eq (bSet.of_nat_inj' hm))).trans bot_le

theorem floorGraph_mem {I : Type} (m j : ℕ) (f : (I → ℕ → Bool) → ℝ) (hf : Measurable f) :
    (bSet.pair (bSet.pair (bSet.of_nat m) (measurableRationalCutName f hf)) (bSet.of_nat j) ∈ᴮ floorGraph I) =
      (ofSet {ω | ⌊(m:ℝ)*f ω⌋₊ = j}
        ((measurable_const.mul hf).nat_floor (measurableSet_singleton j)) : Algebra I) := by
  change (gridBinPair m j (readingCut ⟨f,hf⟩) ∈ᴮ floorGraph I) = _
  rw [floorGraph_mem_cut]
  dsimp only [readingCut]
  by_cases hm : m = 0
  · subst m
    by_cases hj : j = 0
    · subst j
      simp only [gridBin,if_true]
      exact ofSet_univ.symm.trans (ofSet_congr (by ext; simp) _ _)
    · simp only [gridBin,if_true,if_neg hj]
      exact ofSet_empty.symm.trans (ofSet_congr (by ext; simp [Ne.symm hj]) _ _)
  · have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    by_cases hj : j = 0
    · subst j
      simp only [gridBin,if_neg hm,if_true,top_inf_eq,Nat.cast_zero,zero_add,asCut]
      rw [A4RationalCovers.measurableRationalCutName_lt_eq]
      apply ofSet_congr _ _ _
      ext ω
      simp only [Set.mem_setOf_eq,lt_div_iff₀ hm',Nat.floor_eq_zero,mul_comm (f ω) (m:ℝ)]
    · simp only [gridBin,if_neg hm,if_neg hj,asCut]
      rw [A4RationalCovers.measurableRationalCutName_subset_eq,A4RationalCovers.measurableRationalCutName_lt_eq,
        ← ofSet_inter]
      apply ofSet_congr _ _ _
      ext ω
      simp only [Set.mem_inter_iff,Set.mem_setOf_eq,div_le_iff₀ hm',lt_div_iff₀ hm',Nat.floor_eq_iff' hj,
        mul_comm (f ω) (m:ℝ)]

#print axioms floorGraph_mem

#print axioms natOrderGraph_mem
#print axioms natSuccessorGraph_mem
#print axioms natZero_mem_omega
#print axioms realZero_mem_tag
#print axioms ratLessGraph_mem

end A4GridNaturalGraphs
