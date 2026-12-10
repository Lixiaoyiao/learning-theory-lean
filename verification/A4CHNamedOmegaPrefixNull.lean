import A4CHNamedOmegaScoreTable

/-! A genuine prefix of the canonical ω₁ table has one named null
exceptional set even when its predecessor index is a mixed name. -/

open Lattice A4Borel A4CodedNull
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedOmegaScoreTable_prefix_null {G : B} {X N i : bSet B}
    (row : (omegaOne : bSet B).type → bSet B)
    (hi : G ≤ i ∈ᴮ (omegaOne : bSet B))
    (hIdeal : G ≤ sigmaIdealClosureValue N) (hEmpty : G ≤ (∅ : bSet B) ∈ᴮ N)
    (hRow : ∀ j, G ≤ row j ∈ᴮ N) :
    G ≤ namedBadUnion X i (namedOmegaScoreTable row) ∈ᴮ N := by
  apply namedBadUnion_null hIdeal hEmpty (bSet.injects_into_omega_of_mem_aleph_one_check hi)
  have hOrd : G ≤ bSet.Ord (omegaOne : bSet B) := bSet.check_Ord PSet.aleph_one_Ord
  have hSub : G ≤ i ⊆ᴮ (omegaOne : bSet B) :=
    (le_inf ((hOrd.trans inf_le_right).trans (iInf_le _ i)) hi).trans bv_imp_elim
  apply le_iInf
  intro j
  rw [← deduction]
  let D : B := G ⊓ (j ∈ᴮ i)
  have hD : D ≤ j ∈ᴮ (omegaOne : bSet B) :=
    bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
  rw [omegaOne_checkedIndex_cover] at hD
  refine (le_inf le_rfl hD).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro k
  let K := D ⊓ (j =ᴮ (omegaOne : bSet B).func k)
  have hKG : K ≤ G := inf_le_left.trans inf_le_left
  refine le_iSup_of_le (row k) (le_inf (hKG.trans (hRow k)) ?_)
  apply le_iInf
  intro z
  rw [← deduction]
  have hLocal := namedOmegaScoreTable_lookup_on row j k z (show K ≤ j =ᴮ (omegaOne : bSet B).func k from inf_le_right)
  exact ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans_eq hLocal).trans inf_le_right

/-- A prefix-null exception contains every bad record in any specific
predecessor row in the actual table. -/
theorem namedOmegaScoreTable_prefix_contains {G : B} {X i j z : bSet B}
    (row : (omegaOne : bSet B).type → bSet B)
    (hX : G ≤ z ∈ᴮ X) (hj : G ≤ j ∈ᴮ i)
    (hBad : G ≤ bSet.pair j z ∈ᴮ namedOmegaScoreTable row) :
    G ≤ z ∈ᴮ namedBadUnion X i (namedOmegaScoreTable row) := by
  rw [namedBadUnion_mem]
  exact le_inf hX (le_iSup_of_le j (le_inf hj hBad))

#print axioms namedOmegaScoreTable_prefix_null
end A4CH

