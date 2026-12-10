import A4DedekindCoverCardinals

/-! The row/column null-section obstruction used in the circle lower bound. -/

open LeanPapers.DirectSums.Risk Lattice
open scoped bSet Flypitch Cardinal

noncomputable section

namespace A4RationalCovers

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra Coordinates
private abbrev Name := bSet B
private abbrev D := dedekindCutSpace Coordinates
private abbrev T := smallLebesgueCutFamily

/-- A rational interval cover of all exceptional points in a fixed row of
the relation. -/
def exceptionalRowCoverValue (relation t c : Name) : B :=
  rationalCoverGraphValid c ⊓ ⨅ s : Name,
    ((s ∈ᴮ D) ⊓ (bSet.pair t s ∈ᴮ relation)ᶜ) ⟹ rationalCoverGraphCovers c s

/-- A rational interval cover of the true entries in a fixed column. -/
def positiveColumnCoverValue (relation s c : Name) : B :=
  rationalCoverGraphValid c ⊓ ⨅ t : Name,
    ((t ∈ᴮ T) ⊓ (bSet.pair t s ∈ᴮ relation)) ⟹ rationalCoverGraphCovers c t

private theorem exceptionalRowCover_ext (relation t : Name) : bSet.B_ext (exceptionalRowCoverValue relation t) :=
  bSet.B_ext_inf rationalCoverGraphValid_ext (bSet.B_ext_iInf (h := fun s =>
    bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := rationalCoverGraphCovers_ext s)))

private theorem positiveColumnCover_ext (relation s : Name) : bSet.B_ext (positiveColumnCoverValue relation s) :=
  bSet.B_ext_inf rationalCoverGraphValid_ext (bSet.B_ext_iInf (h := fun t =>
    bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := rationalCoverGraphCovers_ext t)))

/-- No internal named relation on the circle's parameter space can have
null exceptional rows on the small nonnull family and simultaneously
null true columns. The countable supports are extracted from the row covers
under the proposed Boolean condition, not from the relation. -/
theorem rational_row_column_obstruction (relation : Name) {Γ : B}
    (hRows : Γ ≤ ⨅ t : Name, (t ∈ᴮ T) ⟹ ⨆ c : Name, exceptionalRowCoverValue relation t c)
    (hColumns : Γ ≤ ⨅ s : Name, (s ∈ᴮ D) ⟹ ⨆ c : Name, positiveColumnCoverValue relation s c) :
    Γ ≤ ⊥ := by
  have hAt (i : T.type) : ∃ c : Name, Γ ≤ exceptionalRowCoverValue relation (T.func i) c := by
    have hi : Γ ≤ T.func i ∈ᴮ T := bSet.mem_mk'' (x := T) (a := i) le_top
    exact bSet.exists_convert ((le_inf (hRows.trans (iInf_le _ (T.func i))) hi).trans bv_imp_elim)
      (exceptionalRowCover_ext relation (T.func i))
  choose code hCode using hAt
  choose S hCount hMiss using fun i => rationalCoverGraph_fresh (code i)
  have h1 : #T.type = Cardinal.aleph 1 := by
    change #((bSet.check (PSet.card_ex (Cardinal.aleph 1)) : Name).type) = _
    rw [bSet.check_type']
    exact PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)
  have h2 : #Coordinates = Cardinal.aleph 2 := PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 2)
  have hlt : #T.type < #Coordinates := by rw [h1,h2]; exact PSet.aleph_one_lt_aleph_two
  have hu : (ℵ₀ : Cardinal) < #Coordinates := by
    rw [h2]
    exact Cardinal.aleph0_lt_aleph_one.trans PSet.aleph_one_lt_aleph_two
  obtain ⟨j,hj⟩ := countable_supports_have_fresh hlt hu S hCount
  let s := randomLebesgueCutName j
  have hs : Γ ≤ s ∈ᴮ D := le_top.trans (randomLebesgueCutName_mem_space j)
  have hTrue (i : T.type) : Γ ≤ bSet.pair (T.func i) s ∈ᴮ relation := by
    rw [← compl_compl (bSet.pair (T.func i) s ∈ᴮ relation)]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    let Δ := Γ ⊓ (bSet.pair (T.func i) s ∈ᴮ relation)ᶜ
    have hCover : Δ ≤ rationalCoverGraphCovers (code i) s :=
      (le_inf (inf_le_left.trans (((hCode i).trans inf_le_right).trans (iInf_le _ s)))
        (le_inf (inf_le_left.trans hs) inf_le_right)).trans bv_imp_elim
    exact (le_inf (inf_le_left.trans ((hCode i).trans inf_le_left)) hCover).trans (hMiss i j (hj i)).le
  have hEvery : Γ ≤ ⨅ t : Name, (t ∈ᴮ T) ⟹ (bSet.pair t s ∈ᴮ relation) := by
    refine (le_iInf fun i => ?_).trans (bSet.bounded_forall (v := T) (h_congr := bSet.B_ext_pair_mem_left)).le
    change Γ ≤ (⊤ : B) ⟹ (bSet.pair (T.func i) s ∈ᴮ relation)
    rw [top_imp]
    exact hTrue i
  have hHere : Γ ≤ ⨆ c : Name, positiveColumnCoverValue relation s c :=
    (le_inf (hColumns.trans (iInf_le _ s)) hs).trans bv_imp_elim
  obtain ⟨c,hc⟩ := bSet.exists_convert hHere (positiveColumnCover_ext relation s)
  have hAll : Γ ≤ ⨅ t : Name, (t ∈ᴮ T) ⟹ rationalCoverGraphCovers c t := by
    apply le_iInf
    intro t
    rw [← deduction]
    have ht := (le_inf (inf_le_left.trans (hEvery.trans (iInf_le _ t))) inf_le_right).trans bv_imp_elim
    exact (le_inf (inf_le_left.trans (((hc.trans inf_le_right).trans (iInf_le _ t))))
      (le_inf inf_le_right ht)).trans bv_imp_elim
  exact (le_inf (hc.trans inf_le_left) hAll).trans
    (smallLebesgueCutFamily_not_covered c (rationalCoverGraph_fresh c)).le

#print axioms rational_row_column_obstruction

end A4RationalCovers
