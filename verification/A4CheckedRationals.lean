import A4RandomModel
import Mathlib.Data.Rat.Encodable

/-! The natural-number tags for rationals and their checked strict order. -/

open LeanPapers.DirectSums.Risk
open scoped bSet Flypitch Classical

noncomputable section

/-- A ground rational is represented by its injective natural-number tag. -/
def rationalPSetTag (q : ℚ) : PSet := PSet.ofNat (Encodable.encode q)

/-- The checked carrier of all rational tags. -/
def rationalTagCarrier : PSet := PSet.mk ℚ rationalPSetTag

/-- The checked ordered-pair table for the strict rational order. -/
def rationalStrictOrderTable : PSet :=
  PSet.mk {p : ℚ × ℚ // p.1 < p.2}
    (fun p => PSet.pSet_pair (rationalPSetTag p.val.1) (rationalPSetTag p.val.2))

abbrev RandomRationalName (I : Type) := bSet (RandomRealProbabilityAlgebra I)

/-- The same checked rational tag in any Boolean-valued set model. -/
def modelRationalNameTag {B : Type} [NontrivialCompleteBooleanAlgebra B] (q : ℚ) : bSet B :=
  bSet.check (rationalPSetTag q)

def modelRationalNameCarrier (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  bSet.check rationalTagCarrier

theorem modelRationalNameTag_neq {B : Type} [NontrivialCompleteBooleanAlgebra B] {a b : ℚ} (hab : a ≠ b) :
    ((modelRationalNameTag a : bSet B) =ᴮ modelRationalNameTag b) = ⊥ :=
  bSet.check_bv_eq_bot_of_not_equiv (PSet.ofNat_inj (Encodable.encode_injective.ne hab))

theorem modelRationalNameCarrier_exists {B : Type} [NontrivialCompleteBooleanAlgebra B] (P : bSet B → B)
    (hP : bSet.B_ext P) :
    (⨆ q : bSet B, (q ∈ᴮ modelRationalNameCarrier B) ⊓ P q) =
      ⨆ q : ℚ, P (modelRationalNameTag q) := by
  refine (bSet.bounded_exists (v := modelRationalNameCarrier B) (ϕ := P) (h_congr := hP)).symm.trans ?_
  change (⨆ q : ℚ, (⊤ : B) ⊓ P (modelRationalNameTag q)) = _
  simp only [top_inf_eq]

def rationalNameTag {I : Type} (q : ℚ) : RandomRationalName I :=
  modelRationalNameTag q

def rationalNameCarrier (I : Type) : RandomRationalName I :=
  modelRationalNameCarrier (RandomRealProbabilityAlgebra I)

def rationalNameLess {I : Type} (a b : RandomRationalName I) : RandomRealProbabilityAlgebra I :=
  bSet.pair a b ∈ᴮ bSet.check rationalStrictOrderTable

theorem rationalNameLess_congr_left {I : Type} (b : RandomRationalName I) :
    bSet.B_ext (fun a => rationalNameLess a b) := bSet.B_ext_pair_mem_left

theorem rationalNameLess_congr_right {I : Type} (a : RandomRationalName I) :
    bSet.B_ext (fun b => rationalNameLess a b) := bSet.B_ext_pair_mem_right

theorem rationalNameTag_neq {I : Type} {a b : ℚ} (hab : a ≠ b) :
    ((rationalNameTag a : RandomRationalName I) =ᴮ rationalNameTag b) = ⊥ :=
  modelRationalNameTag_neq hab

private theorem check_ordered_pair {I : Type} (x y : PSet) :
    (bSet.check (PSet.pSet_pair x y) : RandomRationalName I) = bSet.pair (bSet.check x) (bSet.check y) := by
  show bSet.check (PSet.insert (PSet.insert x ∅) (PSet.insert (PSet.insert x (PSet.insert y ∅)) ∅)) =
    bSet.insert1 (bSet.insert1 (bSet.check x) ∅)
      (bSet.insert1 (bSet.insert1 (bSet.check x) (bSet.insert1 (bSet.check y) ∅)) ∅)
  rw [bSet.check_insert,bSet.check_insert,bSet.check_insert,bSet.check_insert]
  simp [bSet.check_empty_eq_empty]

private theorem rationalOrderTable_entry {I : Type} (p : {p : ℚ × ℚ // p.1 < p.2}) :
    ((bSet.check rationalStrictOrderTable : RandomRationalName I).func p) =
      bSet.pair (rationalNameTag p.val.1) (rationalNameTag p.val.2) :=
  check_ordered_pair _ _

set_option maxHeartbeats 500000 in
theorem rationalNameLess_tags {I : Type} (a b : ℚ) :
    rationalNameLess (rationalNameTag (I := I) a) (rationalNameTag b) =
      if a < b then ⊤ else ⊥ := by
  let R : RandomRationalName I := bSet.check rationalStrictOrderTable
  have hr (p : {p : ℚ × ℚ // p.1 < p.2}) :
      R.func p = bSet.pair (rationalNameTag p.val.1) (rationalNameTag p.val.2) :=
    rationalOrderTable_entry p
  change (bSet.pair (rationalNameTag a) (rationalNameTag b) ∈ᴮ R) = _
  rw [bSet.mem_unfold]
  change (⨆ p : {p : ℚ × ℚ // p.1 < p.2}, (⊤ : RandomRealProbabilityAlgebra I) ⊓
    (bSet.pair (rationalNameTag a) (rationalNameTag b) =ᴮ R.func p)) = _
  simp only [top_inf_eq,hr]
  by_cases hab : a < b
  · rw [if_pos hab]
    exact le_antisymm le_top (le_iSup_of_le (⟨(a,b),hab⟩ : {p : ℚ × ℚ // p.1 < p.2}) bSet.bv_refl)
  · rw [if_neg hab]
    apply le_antisymm _ bot_le
    apply iSup_le
    intro p
    have h := bSet.pair_eq_pair_iff.mp (le_rfl :
      (bSet.pair (rationalNameTag (I := I) a) (rationalNameTag b) =ᴮ
        bSet.pair (rationalNameTag p.val.1) (rationalNameTag p.val.2)) ≤ _)
    by_cases ha : a = p.val.1
    · have hb : b ≠ p.val.2 := by
        intro hb
        exact hab (by simpa only [← ha,← hb] using p.property)
      exact h.2.trans_eq (rationalNameTag_neq hb)
    · exact h.1.trans_eq (rationalNameTag_neq ha)

theorem rationalNameCarrier_all {I : Type} (P : RandomRationalName I → RandomRealProbabilityAlgebra I)
    (hP : bSet.B_ext P) :
    (⨅ q : RandomRationalName I, (q ∈ᴮ rationalNameCarrier I) ⟹ P q) =
      ⨅ q : ℚ, P (rationalNameTag q) := by
  refine (bSet.bounded_forall (v := rationalNameCarrier I) (ϕ := P) (h_congr := hP)).symm.trans ?_
  change (⨅ q : ℚ, (⊤ : RandomRealProbabilityAlgebra I) ⟹ P (rationalNameTag q)) = _
  simp only [top_imp]

theorem rationalNameCarrier_exists {I : Type} (P : RandomRationalName I → RandomRealProbabilityAlgebra I)
    (hP : bSet.B_ext P) :
    (⨆ q : RandomRationalName I, (q ∈ᴮ rationalNameCarrier I) ⊓ P q) =
      ⨆ q : ℚ, P (rationalNameTag q) :=
  modelRationalNameCarrier_exists P hP

#print axioms rationalNameLess_tags
#print axioms rationalNameCarrier_all
#print axioms rationalNameCarrier_exists

end
