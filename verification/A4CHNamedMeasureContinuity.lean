import A4CHNamedHahnPartitions
import A4CHNamedCutAlgebra

/-! Continuity from below for an actual countably additive named law. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem countableCutSup_le_of_forall {Γ : B} {C : ℕ → bSet B} {U : bSet B}
    (h : ∀ n, Γ ≤ C n ⊆ᴮ U) : Γ ≤ countableCutSup C ⊆ᴮ U := by
  apply cutSubset_of_checked (C := countableCutSup C) (le_top.trans (cutName_subset _))
  intro q
  rw [countableCutSup_mem,inf_iSup_eq']
  exact iSup_le fun n => bSet.mem_of_mem_subset (inf_le_left.trans (h n)) inf_le_right

theorem le_countableCutSup_of_le_one {Γ : B} {C : ℕ → bSet B} {U : bSet B} (n : ℕ)
    (hU : Γ ≤ U ∈ᴮ roundedCutCarrier B) (h : Γ ≤ U ⊆ᴮ C n) :
    Γ ≤ U ⊆ᴮ countableCutSup C := by
  apply cutSubset_of_checked (roundedCut_subset hU)
  intro q
  rw [countableCutSup_mem]
  exact (bSet.mem_of_mem_subset (inf_le_left.trans h) inf_le_right).trans (le_iSup (fun k => rationalTag q ∈ᴮ C k) n)

theorem countableCutSup_mono_of_subsets {Γ : B} {C D : ℕ → bSet B}
    (hC : ∀ n, Γ ≤ C n ∈ᴮ roundedCutCarrier B) (h : ∀ n, Γ ≤ C n ⊆ᴮ D n) :
    Γ ≤ countableCutSup C ⊆ᴮ countableCutSup D :=
  countableCutSup_le_of_forall (fun n => le_countableCutSup_of_le_one n (hC n) (h n))

set_option maxHeartbeats 1200000 in
/-- Continuity for an increasing sequence read in any Boolean condition.
The disjoint refinement is made of actual named events, and the right
side is the actual named supremum of the masses. -/
theorem NamedCountablyAdditiveCutCharge.from_below {Γ Δ : B} {Z σ : bSet B} {μ : bSet B → bSet B}
    (law : NamedCountablyAdditiveCutCharge Γ σ μ) (hσ : Γ ≤ sigmaFamilyValue Z σ)
    (F : ℕ → bSet B) (hΔ : Δ ≤ Γ) (hF : ∀ n, Δ ≤ F n ∈ᴮ σ)
    (hMon : ∀ i j : ℕ, i ≤ j → Δ ≤ F i ⊆ᴮ F j) :
    Δ ≤ μ (namedIndexedUnion F) =ᴮ countableCutSup (fun n => μ (F n)) := by
  let U := namedIndexedUnion F
  have hU : Δ ≤ U ∈ᴮ σ := namedIndexedUnion_sigma F (hΔ.trans hσ) hF
  obtain ⟨E,hE,hEF,_,hDisj,hEq⟩ :=
    exists_named_disjoint_refinement_of_cover F (hΔ.trans hσ) hU hF bSet.subset_self
  have hWhole : Δ ≤ μ U =ᴮ countableCutSup (fun n => μ (namedChargePrefix E n)) :=
    bSet.bv_trans (bSet.bv_symm ((le_inf hΔ hEq).trans (law.ext _ _))) (law.addCountable Δ E hΔ hE hDisj)
  have hP (n : ℕ) : Δ ≤ namedChargePrefix E n ∈ᴮ σ := namedChargePrefix_sigma E n (hΔ.trans hσ) hE
  have hSub (n : ℕ) : Δ ≤ namedChargePrefix E n ⊆ᴮ F n := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedChargePrefix_mem,inf_iSup_eq']
    apply iSup_le
    intro i
    apply bSet.mem_of_mem_subset ((inf_le_left : Δ ⊓ (z ∈ᴮ E i.val) ≤ Δ).trans
      (bSet.subset_trans' (hEF i.val) (hMon i.val n i.isLt.le))) inf_le_right
  apply bSet.subset_ext
  · have hh : Δ ≤ countableCutSup (fun n => μ (namedChargePrefix E n)) ⊆ᴮ countableCutSup (fun n => μ (F n)) :=
      countableCutSup_mono_of_subsets (fun n => (le_inf hΔ (hP n)).trans (law.typed _))
        (fun n => law.mono_of_subset hΔ (hP n) (hF n) (hSub n))
    exact bSet.bv_rw'' (bSet.bv_symm hWhole) hh bSet.B_ext_subset_left
  · apply countableCutSup_le_of_forall
    intro n
    have hf : Δ ≤ F n ⊆ᴮ U := by
      apply namedEvent_subset_of_mem
      intro z
      rw [namedIndexedUnion_mem]
      exact inf_le_right.trans (le_iSup (fun k => z ∈ᴮ F k) n)
    exact law.mono_of_subset hΔ (hF n) hU hf

#print axioms NamedCountablyAdditiveCutCharge.from_below

end A4CH
