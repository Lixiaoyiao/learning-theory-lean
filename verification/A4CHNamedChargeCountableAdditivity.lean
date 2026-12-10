import A4CHDominatedCutContinuity
import A4CHNamedMeasureAtoms

/-! Countable additivity of a named dominated charge on named disjoint
events. Finite-prefix and remainder event names are built explicitly. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Union of the first n named events. -/
def namedChargePrefix (E : ℕ → bSet B) (n : ℕ) : bSet B :=
  namedIndexedUnion (fun i : Fin n => E i.val)

/-- Union of the named events at and after n. -/
def namedChargeRemainder (E : ℕ → bSet B) (n : ℕ) : bSet B :=
  namedIndexedUnion (fun j : ℕ => E (n+j))

theorem namedChargePrefix_remainder_union (E : ℕ → bSet B) (n : ℕ) :
    (⊤ : B) ≤ namedUnion₂ (namedChargePrefix E n) (namedChargeRemainder E n) =ᴮ namedIndexedUnion E := by
  have he (z : bSet B) :
      (z ∈ᴮ namedUnion₂ (namedChargePrefix E n) (namedChargeRemainder E n)) =
        (z ∈ᴮ namedIndexedUnion E) := by
    rw [namedUnion₂_mem,namedChargePrefix,namedChargeRemainder]
    simp only [namedIndexedUnion_mem]
    apply le_antisymm
    · exact sup_le (iSup_le fun i => le_iSup (fun j : ℕ => z ∈ᴮ E j) i.val)
        (iSup_le fun i => le_iSup (fun j : ℕ => z ∈ᴮ E j) (n+i))
    · apply iSup_le
      intro i
      by_cases hi : i < n
      · exact (le_iSup (fun j : Fin n => z ∈ᴮ E j.val) ⟨i,hi⟩).trans le_sup_left
      · have hni : n ≤ i := le_of_not_gt hi
        exact (le_iSup_of_le (i-n) (by rw [Nat.add_sub_of_le hni])).trans le_sup_right
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,he]
    exact inf_le_right
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,he]
    exact inf_le_right

theorem namedChargePrefix_remainder_disjoint {G : B} (E : ℕ → bSet B) (n : ℕ)
    (hDisj : ∀ i j, i ≠ j → G ≤ namedDisjointValue (E i) (E j)) :
    G ≤ namedDisjointValue (namedChargePrefix E n) (namedChargeRemainder E n) := by
  unfold namedDisjointValue
  apply le_iInf
  intro z
  rw [← deduction,namedChargePrefix,namedChargeRemainder,namedIndexedUnion_mem,
    namedIndexedUnion_mem,iSup_inf_eq,inf_iSup_eq']
  apply iSup_le
  intro i
  rw [inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro j
  have hne : i.val ≠ n+j := by have hi := i.isLt; omega
  have h := (hDisj i.val (n+j) hne).trans (iInf_le _ z)
  exact (le_inf (inf_le_left.trans h) inf_le_right).trans bv_imp_elim

/-- For actual named disjoint events, exact two-event additivity and
domination transfer the reference law's vanishing tails to an exact
countable-sum equality of rounded mass cuts. -/
theorem namedCharge_countable_additive_of_law_tails (G : B) (σ : bSet B)
    (charge law : bSet B → bSet B) (E : ℕ → bSet B)
    (hDisj : ∀ i j, i ≠ j → G ≤ namedDisjointValue (E i) (E j))
    (hWhole : G ≤ namedIndexedUnion E ∈ᴮ σ)
    (hPrefix : ∀ n, G ≤ namedChargePrefix E n ∈ᴮ σ)
    (hRemainder : ∀ n, G ≤ namedChargeRemainder E n ∈ᴮ σ)
    (hCharge : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ charge U ∈ᴮ roundedCutCarrier B)
    (hNonnegative : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ checkedCut 0 ⊆ᴮ charge U)
    (hDom : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ charge U ⊆ᴮ law U)
    (hExt : ∀ U V : bSet B, G ⊓ (U =ᴮ V) ≤ charge U =ᴮ charge V)
    (hAdd : ∀ U V : bSet B, G ⊓ ((U ∈ᴮ σ) ⊓ (V ∈ᴮ σ)) ⊓ namedDisjointValue U V ≤
      addCut (charge U) (charge V) =ᴮ charge (namedUnion₂ U V))
    (hTail : ∀ δ : ℚ, 0 < δ → G ≤ ⨆ n : ℕ, law (namedChargeRemainder E n) ⊆ᴮ checkedCut δ) :
    G ≤ charge (namedIndexedUnion E) =ᴮ countableCutSup (fun n => charge (namedChargePrefix E n)) := by
  apply namedCut_eq_countableCutSup_of_dominated_tails G (charge (namedIndexedUnion E))
    (fun n => charge (namedChargePrefix E n)) (fun n => charge (namedChargeRemainder E n))
    (fun n => law (namedChargeRemainder E n))
    ((le_inf le_rfl hWhole).trans (hCharge _))
    (fun n => (le_inf le_rfl (hPrefix n)).trans (hCharge _))
    (fun n => (le_inf le_rfl (hRemainder n)).trans (hNonnegative _)) _
    (fun n => (le_inf le_rfl (hRemainder n)).trans (hDom _)) hTail
  intro n
  apply bSet.bv_trans
  · exact (le_inf (le_inf le_rfl (le_inf (hPrefix n) (hRemainder n)))
      (namedChargePrefix_remainder_disjoint E n hDisj)).trans (hAdd _ _)
  · exact (le_inf le_rfl (le_top.trans (namedChargePrefix_remainder_union E n))).trans (hExt _ _)

#print axioms namedCharge_countable_additive_of_law_tails

end A4CH

