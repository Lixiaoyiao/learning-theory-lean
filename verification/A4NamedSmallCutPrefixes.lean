import A4DedekindCountableNull

/-! The named order in the small random family has null initial sections,
as required by the prefix decoder in the circle learning experiment. -/

open LeanPapers.DirectSums.Risk A4CompletedSections Lattice Set
open scoped bSet Flypitch Cardinal Classical

noncomputable section

namespace A4RationalCovers

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev Alg := RandomRealProbabilityAlgebra Coordinates
private abbrev Name := RandomRationalName Coordinates
private abbrev Index := smallLebesgueCutFamily.type
private abbrev OrdinalIndex := ((Cardinal.aleph 1).ord).ToType

private theorem smallLebesgueCutIndex_eq : Index = OrdinalIndex := by
  change (bSet.check (PSet.card_ex (Cardinal.aleph 1)) : Name).type = _
  rw [bSet.check_type']
  exact PSet.ordinalMk_type

/-- Each index of the small random family is a ground ordinal below `ω₁`. -/
def smallLebesgueCutRank (i : Index) : OrdinalIndex := cast smallLebesgueCutIndex_eq i

private theorem smallLebesgueCutRank_injective : Function.Injective smallLebesgueCutRank := by
  intro i j h
  have h' := congrArg (cast smallLebesgueCutIndex_eq.symm) h
  simpa [smallLebesgueCutRank] using h'

private abbrev Earlier (i : Index) := {j : Index // smallLebesgueCutRank j ≤ smallLebesgueCutRank i}

private theorem countable_earlier (i : Index) : Countable (Earlier i) := by
  have hOpen : (Iio (smallLebesgueCutRank i)).Countable :=
    (Cardinal.countable_iff_lt_aleph_one _).mpr (Cardinal.mk_Iio_toType_ord_lt (smallLebesgueCutRank i))
  have hClosed : (Iic (smallLebesgueCutRank i)).Countable := by
    apply (hOpen.union (Set.countable_singleton _)).mono
    intro x hx
    exact (lt_or_eq_of_le hx).elim Or.inl Or.inr
  haveI := hClosed.to_subtype
  let f : Earlier i ↪ Iic (smallLebesgueCutRank i) :=
    ⟨fun j => ⟨smallLebesgueCutRank j.val,j.property⟩,
      fun _ _ h => Subtype.ext (smallLebesgueCutRank_injective (congrArg Subtype.val h))⟩
  exact f.countable

/-- All named constant targets of rank at most the row rank. -/
def smallLebesgueCutPrefix (i : Index) : Name :=
  bSet.check'' (fun j : Earlier i => smallLebesgueCutFamily.func j.val)

theorem smallLebesgueCutPrefixIndex_countable (i : Index) :
    Countable {j : Index // smallLebesgueCutRank j ≤ smallLebesgueCutRank i} := countable_earlier i

theorem smallLebesgueCutPrefix_mem_value (i : Index) (z : Name) :
    (z ∈ᴮ smallLebesgueCutPrefix i) =
      ⨆ j : {j : Index // smallLebesgueCutRank j ≤ smallLebesgueCutRank i}, (z =ᴮ smallLebesgueCutFamily.func j.val) := by
  rw [bSet.mem_unfold]
  change (⨆ j : Earlier i, (⊤ : Alg) ⊓ (z =ᴮ smallLebesgueCutFamily.func j.val)) = _
  simp only [top_inf_eq]

/-- The prefix relation on the named small family, row first and prefix point
second. Its checked index relation is the actual ground `ω₁` order. -/
def smallLebesgueCutPrefixRelation : Name :=
  bSet.check'' (fun p : {p : Index × Index // smallLebesgueCutRank p.2 ≤ smallLebesgueCutRank p.1} =>
    bSet.pair (smallLebesgueCutFamily.func p.val.1) (smallLebesgueCutFamily.func p.val.2))

/-- The actual graph row at a named point gives exactly its named prefix. -/
theorem smallLebesgueCutPrefixRelation_row (i : Index) (y : Name) :
    (bSet.pair (smallLebesgueCutFamily.func i) y ∈ᴮ smallLebesgueCutPrefixRelation) =
      (y ∈ᴮ smallLebesgueCutPrefix i) := by
  rw [bSet.mem_unfold,bSet.mem_unfold]
  change (⨆ p : {p : Index × Index // smallLebesgueCutRank p.2 ≤ smallLebesgueCutRank p.1},
    (⊤ : Alg) ⊓ (bSet.pair (smallLebesgueCutFamily.func i) y =ᴮ
      bSet.pair (smallLebesgueCutFamily.func p.val.1) (smallLebesgueCutFamily.func p.val.2))) =
    ⨆ j : Earlier i, (⊤ : Alg) ⊓ (y =ᴮ smallLebesgueCutFamily.func j.val)
  simp only [top_inf_eq]
  apply le_antisymm
  · apply iSup_le
    intro p
    have he := bSet.pair_eq_pair_iff.mp (le_rfl :
      (bSet.pair (smallLebesgueCutFamily.func i) y =ᴮ
        bSet.pair (smallLebesgueCutFamily.func p.val.1) (smallLebesgueCutFamily.func p.val.2)) ≤ _)
    by_cases hi : i = p.val.1
    · exact le_iSup_of_le (⟨p.val.2,hi.symm ▸ p.property⟩ : Earlier i) he.2
    · exact (he.1.trans_eq (smallLebesgueCutFamily_func_ne hi)).trans bot_le
  · apply iSup_le
    intro j
    refine le_iSup_of_le ⟨(i,j.val),j.property⟩ (bSet.pair_eq_pair_iff.mpr ⟨bSet.bv_refl,le_rfl⟩)

/-- The named relation compares the actual ordinal ranks of its two points. -/
theorem smallLebesgueCutPrefixRelation_order (i j : Index) :
    (bSet.pair (smallLebesgueCutFamily.func i) (smallLebesgueCutFamily.func j) ∈ᴮ smallLebesgueCutPrefixRelation) =
      if smallLebesgueCutRank j ≤ smallLebesgueCutRank i then ⊤ else ⊥ := by
  rw [smallLebesgueCutPrefixRelation_row,bSet.mem_unfold]
  change (⨆ k : Earlier i, (⊤ : Alg) ⊓ (smallLebesgueCutFamily.func j =ᴮ smallLebesgueCutFamily.func k.val)) = _
  simp only [top_inf_eq]
  by_cases h : smallLebesgueCutRank j ≤ smallLebesgueCutRank i
  · rw [if_pos h]
    exact le_antisymm le_top (le_iSup_of_le (⟨j,h⟩ : Earlier i) bSet.bv_refl)
  · rw [if_neg h]
    apply le_antisymm (iSup_le fun k => ?_) bot_le
    have hk : j ≠ k.val := by
      intro he
      exact h (by simpa only [← he] using k.property)
    exact (smallLebesgueCutFamily_func_ne hk).le

/-- Each inclusive initial segment has a valid rational interval cover in the
random model. The upper endpoint belongs to the segment. -/
theorem smallLebesgueCutPrefix_mem_rationalNullFamily (i : Index) :
    (⊤ : Alg) ≤ smallLebesgueCutPrefix i ∈ᴮ rationalNullFamily (dedekindCutSpace Coordinates) := by
  haveI : Countable (Earlier i) := countable_earlier i
  haveI : Nonempty (Earlier i) := ⟨⟨i,le_rfl⟩⟩
  obtain ⟨enum,hEnum⟩ := exists_surjective_nat (Earlier i)
  let C := dedekindCutSpace Coordinates
  have hSubset : (⊤ : Alg) ≤ smallLebesgueCutPrefix i ⊆ᴮ C := by
    rw [bSet.subset_unfold]
    apply le_iInf
    intro j
    rw [← deduction,top_inf_eq]
    change (⊤ : Alg) ≤ smallLebesgueCutFamily.func j.val ∈ᴮ C
    exact bSet.mem_of_mem_subset smallLebesgueCutFamily_subset
      (bSet.mem_mk'' (x := smallLebesgueCutFamily) (a := j.val) le_rfl)
  let z (n : ℕ) := smallLebesgueCutFamily.func (enum n).val
  have hCut (n : ℕ) : (⊤ : Alg) ≤ rationalDedekindCutValue (z n) := by
    have h := bSet.mem_of_mem_subset hSubset
      (bSet.mem_mk'' (x := smallLebesgueCutPrefix i) (a := enum n) le_rfl)
    rw [dedekindCutSpace_mem_value] at h
    exact h.trans inf_le_right
  obtain ⟨c,hValid,hCovers⟩ := sequence_rationalCoverGraph (⊤ : Alg) z hCut
  rw [rationalNullFamily_mem]
  refine le_inf hSubset (le_iSup_of_le c (le_inf hValid ?_))
  refine LE.le.trans_eq ?_ (bSet.bounded_forall (v := smallLebesgueCutPrefix i) (ϕ := rationalCoverGraphCovers c)
    (h_congr := rationalCoverGraphCovers_point_ext c))
  apply le_iInf
  intro j
  change (⊤ : Alg) ≤ ⊤ ⟹ rationalCoverGraphCovers c (smallLebesgueCutFamily.func j.val)
  rw [top_imp]
  obtain ⟨n,rfl⟩ := hEnum j
  exact hCovers n

/-- For all internal rows from the small family, the prefix relation has a
rationally outer-null section on the Dedekind point carrier. -/
theorem smallLebesgueCutPrefixRelation_sections_outerNull :
    (⊤ : Alg) ≤ ⨅ row : Name, (row ∈ᴮ smallLebesgueCutFamily) ⟹
      sectionOuterNullValue smallLebesgueCutPrefixRelation row (dedekindCutSpace Coordinates)
        (rationalNullFamily (dedekindCutSpace Coordinates)) := by
  have hExt : bSet.B_ext (fun row => sectionOuterNullValue smallLebesgueCutPrefixRelation row
      (dedekindCutSpace Coordinates) (rationalNullFamily (dedekindCutSpace Coordinates))) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left)
        (h₂ := bSet.B_ext_const))))
  refine LE.le.trans_eq ?_ (bSet.bounded_forall (v := smallLebesgueCutFamily) (h_congr := hExt))
  apply le_iInf
  intro i
  change (⊤ : Alg) ≤ ⊤ ⟹ sectionOuterNullValue smallLebesgueCutPrefixRelation
    (smallLebesgueCutFamily.func i) (dedekindCutSpace Coordinates) (rationalNullFamily (dedekindCutSpace Coordinates))
  rw [top_imp]
  refine le_iSup_of_le (smallLebesgueCutPrefix i) (le_inf (smallLebesgueCutPrefix_mem_rationalNullFamily i)
    (le_iInf fun y => ?_))
  rw [← deduction,top_inf_eq,smallLebesgueCutPrefixRelation_row]
  exact inf_le_right

open Fol in
/-- Free variables are the prefix relation, the row family, the point carrier
and its outer-null family. -/
def allPrefixSectionsOuterNullFormula : bounded_formula L_ZFC 4 :=
  bd_all (bd_imp (mem' (bd_var 0) (bd_var 2))
    (PaperFormula.instantiate sectionOuterNullFormula
      (DVec.cons (bd_var 1) (DVec.cons (bd_var 0) (DVec.cons (bd_var 3) (DVec.cons (bd_var 4) DVec.nil))))))

open Fol in
/-- This prefix-clause of the learning witness has Boolean value one on the
actual random small family and its named ordinal order. -/
theorem smallLebesgueCutPrefixRelation_firstOrder_outerNull : (⊤ : Alg) ≤
    boolean_realize_bounded_formula (S := V Alg)
      (DVec.cons smallLebesgueCutPrefixRelation (DVec.cons smallLebesgueCutFamily
        (DVec.cons (dedekindCutSpace Coordinates)
          (DVec.cons (rationalNullFamily (dedekindCutSpace Coordinates)) DVec.nil))))
      allPrefixSectionsOuterNullFormula DVec.nil := by
  simp only [allPrefixSectionsOuterNullFormula,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_mem',PaperFormula.realize_instantiate,
    boolean_realize_bounded_term,DVec.map,DVec.nth,sectionOuterNullFormula_realize,V_forall]
  exact smallLebesgueCutPrefixRelation_sections_outerNull

#print axioms smallLebesgueCutPrefixRelation_row
#print axioms smallLebesgueCutPrefixRelation_sections_outerNull
#print axioms smallLebesgueCutPrefixRelation_firstOrder_outerNull

end A4RationalCovers
