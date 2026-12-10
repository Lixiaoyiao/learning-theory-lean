import A4NamedHaarBorelCantelli
import A4DedekindCoverCardinals

/-! The row/column contradiction for the actual circle parameters and
summable Haar failures. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch Cardinal ENNReal

noncomputable section

namespace A4MarkedCircle

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev Sample := Coordinates → ℕ → Bool
private abbrev B := RandomRealProbabilityAlgebra Coordinates
private abbrev Name := bSet B
private abbrev T := smallLebesgueCutFamily

/-- On the given forcing condition the named failure event is contained
in a limsup of measurable Haar bands whose conditional masses are summable. -/
def SummableHaarFailure (A : Set Sample) (hA : MeasurableSet A) (failure : Name → B) : Prop :=
  ∃ E : ℕ → Set (Sample × G), ∃ hE : ∀ n, MeasurableSet (E n),
    (∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A →
      (∑' n, haar (Prod.mk ω ⁻¹' E n)) ≠ ∞) ∧
    (∀ (f : Sample → G) (hf : Measurable f), (ofSet A hA : B) ⊓ failure (namedCircleParam f hf) ≤
      ⨅ k : ℕ, ⨆ n : {n : ℕ // k ≤ n}, ofSet ((fun ω => (ω,f ω)) ⁻¹' E n)
        ((hE n).preimage (measurable_id.prodMk hf)))

private theorem SummableHaarFailure.avoids {A : Set Sample} {hA : MeasurableSet A} {failure : Name → B}
    (h : SummableHaarFailure A hA failure) (hExt : bSet.B_ext failure) :
    ∃ S : Set Coordinates, S.Countable ∧ ∀ j ∉ S,
      (ofSet A hA : B) ⊓ failure (randomLebesgueCutName j) = ⊥ := by
  obtain ⟨E,hE,hSum,hFailure⟩ := h
  exact namedHaarFailure_fresh E hE A hA hSum failure hExt hFailure

/-- Freshness suffices for the row/column contradiction. A fresh column
hits every good row, then a fresh member of the small nonnull family hits
that column even though the column's true entries must be avoided. -/
theorem markedCircle_row_column_fresh_obstruction (relation : Name) {Γ : B}
    (hRows : ∀ i : T.type, ∃ S : Set Coordinates, S.Countable ∧ ∀ j ∉ S,
      Γ ⊓ (bSet.pair (T.func i) (randomLebesgueCutName j) ∈ᴮ relation)ᶜ = ⊥)
    (hColumns : ∀ j : Coordinates, ∃ S : Set Coordinates, S.Countable ∧ ∀ k ∉ S,
      Γ ⊓ ((randomLebesgueCutName k ∈ᴮ T) ⊓
        (bSet.pair (randomLebesgueCutName k) (randomLebesgueCutName j) ∈ᴮ relation)) = ⊥) :
    Γ ≤ ⊥ := by
  choose S hSupport hAvoid using hRows
  have h1 : #T.type = Cardinal.aleph 1 := by
    change #((bSet.check (PSet.card_ex (Cardinal.aleph 1)) : Name).type) = _
    rw [bSet.check_type']
    exact PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)
  have h2 : #Coordinates = Cardinal.aleph 2 := PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 2)
  have hlt : #T.type < #Coordinates := by rw [h1,h2]; exact PSet.aleph_one_lt_aleph_two
  have hu : (ℵ₀ : Cardinal) < #Coordinates := by
    rw [h2]
    exact Cardinal.aleph0_lt_aleph_one.trans PSet.aleph_one_lt_aleph_two
  obtain ⟨j,hj⟩ := countable_supports_have_fresh hlt hu S hSupport
  let s := randomLebesgueCutName j
  have hTrue (i : T.type) : Γ ≤ bSet.pair (T.func i) s ∈ᴮ relation := by
    rw [← compl_compl (bSet.pair (T.func i) s ∈ᴮ relation)]
    apply le_compl_iff_disjoint_right.mpr
    exact disjoint_iff_inf_le.mpr (hAvoid i j (hj i)).le
  have hAll : Γ ≤ ⨅ t : Name, (t ∈ᴮ T) ⟹ (bSet.pair t s ∈ᴮ relation) := by
    refine (le_iInf fun i => ?_).trans (bSet.bounded_forall (v := T) (h_congr := bSet.B_ext_pair_mem_left)).le
    change Γ ≤ (⊤ : B) ⟹ (bSet.pair (T.func i) s ∈ᴮ relation)
    rw [top_imp]
    exact hTrue i
  obtain ⟨U,hU,hCol⟩ := hColumns j
  obtain ⟨k,hk,hMem⟩ := smallLebesgueCutFamily_has_fresh U hU
  let t := randomLebesgueCutName k
  have ht : Γ ≤ bSet.pair t s ∈ᴮ relation :=
    (le_inf (hAll.trans (iInf_le _ t)) (le_top.trans hMem)).trans bv_imp_elim
  exact (le_inf le_rfl (le_inf (le_top.trans hMem) ht)).trans (hCol k hk).le

/-- The two summable Haar assertions that would follow from a sequence of
vanishing-risk rules are contradictory in the actual random-real model. -/
theorem markedCircle_summable_row_column_obstruction (A : Set Sample) (hA : MeasurableSet A) (relation : Name)
    (hRows : ∀ i : T.type, SummableHaarFailure A hA
      (fun s => (bSet.pair (T.func i) s ∈ᴮ relation)ᶜ))
    (hColumns : ∀ j : Coordinates, SummableHaarFailure A hA
      (fun t => (t ∈ᴮ T) ⊓ (bSet.pair t (randomLebesgueCutName j) ∈ᴮ relation))) :
    (ofSet A hA : B) ≤ ⊥ := by
  apply markedCircle_row_column_fresh_obstruction relation
  · intro i
    apply (hRows i).avoids
    have hh : bSet.B_ext (fun s : Name => (bSet.pair (T.func i) s ∈ᴮ relation) ⟹ (⊥ : B)) :=
      bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_right) (h₂ := bSet.B_ext_const)
    simpa only [imp_bot] using hh
  · intro j
    exact (hColumns j).avoids (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_left)

#print axioms markedCircle_row_column_fresh_obstruction
#print axioms markedCircle_summable_row_column_obstruction

end A4MarkedCircle
