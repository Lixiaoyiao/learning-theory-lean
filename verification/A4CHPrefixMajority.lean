import A4CHCountableNullUnion

/-! Internal least selection on named ordinals and the strict-majority
allocation using first compatible labels. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def earliestValue (U : bSet B) (P : bSet B → B) (i : bSet B) : B :=
  ((i ∈ᴮ U) ⊓ P i) ⊓ ⨅ j : bSet B, ((j ∈ᴮ U) ⊓ P j) ⟹ (j ∈ᴮ i)ᶜ

theorem earliestValue_exists {Γ : B} {U : bSet B} (P : bSet B → B) (hP : bSet.B_ext P)
    (hWF : Γ ≤ bSet.epsilon_well_founded U)
    (hExists : Γ ≤ ⨆ i : bSet B, (i ∈ᴮ U) ⊓ P i) :
    Γ ≤ ⨆ i : bSet B, earliestValue U P i := by
  let S := bSet.subset.mk (u := U) (fun k => P (U.func k))
  have hS (i : bSet B) : (i ∈ᴮ S) = (i ∈ᴮ U) ⊓ P i := comprehension_mem_value U P hP i
  have hx : Γ ≤ ⨆ i : bSet B, i ∈ᴮ S := by simpa only [hS] using hExists
  have hne : Γ ≤ (S =ᴮ (∅ : bSet B))ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    refine (le_inf (inf_le_left.trans hx) inf_le_right).trans ?_
    rw [iSup_inf_eq']
    apply iSup_le
    intro i
    exact bSet.bot_of_mem_empty (bSet.mem_congr bSet.bv_refl inf_le_right inf_le_left)
  have hf := (le_inf (hWF.trans (iInf_le _ S)) (bSet.subset.mk_subset : Γ ≤ S ⊆ᴮ U)).trans bv_imp_elim
  simpa only [earliestValue,hS] using ((le_inf hf hne).trans bv_imp_elim)

theorem ordinal_trichotomy_at {Γ : B} {U i j : bSet B} (hOrd : Γ ≤ bSet.Ord U)
    (hi : Γ ≤ i ∈ᴮ U) (hj : Γ ≤ j ∈ᴮ U) :
    Γ ≤ (i =ᴮ j) ⊔ (i ∈ᴮ j) ⊔ (j ∈ᴮ i) :=
  (le_inf ((le_inf (hOrd.trans (inf_le_left.trans (bSet.epsilon_dichotomy U i j))) hi).trans bv_imp_elim) hj).trans
    bv_imp_elim

theorem earliestValue_le_candidate {Γ : B} {U i j : bSet B} {P : bSet B → B}
    (hOrd : Γ ≤ bSet.Ord U) (hi : Γ ≤ earliestValue U P i) (hj : Γ ≤ (j ∈ᴮ U) ⊓ P j) :
    Γ ≤ (i =ᴮ j) ⊔ (i ∈ᴮ j) := by
  have hd := ordinal_trichotomy_at hOrd (hi.trans (inf_le_left.trans inf_le_left)) (hj.trans inf_le_left)
  have hn := (le_inf ((hi.trans inf_le_right).trans (iInf_le _ j)) hj).trans bv_imp_elim
  refine (le_inf hn hd).trans ?_
  rw [inf_sup_left,inf_comm ((j ∈ᴮ i)ᶜ) (j ∈ᴮ i),inf_compl_eq_bot,sup_bot_eq]
  exact inf_le_right

theorem earliestValue_unique {Γ : B} {U i j : bSet B} {P : bSet B → B}
    (hOrd : Γ ≤ bSet.Ord U) (hi : Γ ≤ earliestValue U P i) (hj : Γ ≤ earliestValue U P j) :
    Γ ≤ i =ᴮ j := by
  have hLe := earliestValue_le_candidate hOrd hi (hj.trans inf_le_left)
  have hNot := (le_inf ((hj.trans inf_le_right).trans (iInf_le _ i)) (hi.trans inf_le_left)).trans bv_imp_elim
  refine (le_inf hNot hLe).trans ?_
  rw [inf_sup_left,inf_comm ((i ∈ᴮ j)ᶜ) (i ∈ᴮ j),inf_compl_eq_bot,sup_bot_eq]
  exact inf_le_right

/-- A high-score candidate emits its first compatible representative label.
The predicates correspond to observation agreement, label lookup and
score strictly above one half at a fixed training/test record. -/
def majorityCandidate (U Y : bSet B) (eligible high : bSet B → B)
    (label : bSet B → bSet B → B) (i : bSet B) : B :=
  high i ⊓ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ earliestValue U (fun j => eligible j ⊓ label j y) i

/-- A deterministic clipped-majority surrogate. At most one candidate
index is selected, with a designated fallback when none exists. -/
def prefixPredictionValue (U Y : bSet B) (eligible high : bSet B → B)
    (label : bSet B → bSet B → B) (fallback y : bSet B) : B :=
  (⨆ i : bSet B, earliestValue U (majorityCandidate U Y eligible high label) i ⊓
      earliestValue U (fun j => eligible j ⊓ label j y) i) ⊔
    ((⨆ i : bSet B, (i ∈ᴮ U) ⊓ majorityCandidate U Y eligible high label i)ᶜ ⊓ (y =ᴮ fallback))

private theorem bad_of_compl {δ a : B} (h₁ : δ ≤ a) (h₂ : δ ≤ aᶜ) : δ ≤ ⊥ :=
  (le_inf h₁ h₂).trans_eq inf_compl_eq_bot

private theorem inputOrdinal_trans {Γ : B} {U i j k : bSet B} (hOrd : Γ ≤ bSet.Ord U)
    (hi : Γ ≤ i ∈ᴮ U) (hji : Γ ≤ j ∈ᴮ i) (hkj : Γ ≤ k ∈ᴮ j) :
    Γ ≤ k ∈ᴮ i := by
  have ht := (le_inf hOrd hi).trans (bSet.is_transitive_of_mem_Ord i U)
  have hsub : Γ ≤ j ⊆ᴮ i := (le_inf (ht.trans (iInf_le _ j)) hji).trans bv_imp_elim
  exact bSet.mem_of_mem_subset hsub hkj

/-- At a joint record, only the true target's strict prefix is used in the
compatibility premises. These two implications are the >1/2 consequences
of equal scores on matching outputs and the two-label mass constraint. -/
theorem prefixPrediction_correct_when_high {Γ : B} {U Y i y fallback : bSet B}
    {eligible high : bSet B → B} {label : bSet B → bSet B → B}
    (hEligible : bSet.B_ext eligible) (hLabel : ∀ z, bSet.B_ext (fun j => label j z))
    (hHigh : bSet.B_ext high)
    (hOrd : Γ ≤ bSet.Ord U) (hi : Γ ≤ i ∈ᴮ U) (hy : Γ ≤ y ∈ᴮ Y)
    (hEi : Γ ≤ eligible i) (hLi : Γ ≤ label i y) (hHi : Γ ≤ high i)
    (hAgree : Γ ≤ ⨅ j : bSet B, ((j ∈ᴮ i) ⊓ eligible j ⊓ label j y) ⟹ high j)
    (hForced : Γ ≤ ⨅ j : bSet B, ((j ∈ᴮ i) ⊓ eligible j ⊓ high j) ⟹ label j y) :
    Γ ≤ prefixPredictionValue U Y eligible high label fallback y := by
  let P (j : bSet B) := eligible j ⊓ label j y
  let C := majorityCandidate U Y eligible high label
  have hex : Γ ≤ ⨆ j : bSet B, earliestValue U P j := earliestValue_exists P
    (bSet.B_ext_inf hEligible (hLabel y)) (hOrd.trans (inf_le_left.trans inf_le_right))
    (le_iSup_of_le i (le_inf hi (le_inf hEi hLi)))
  refine (le_inf le_rfl hex).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro j
  let Δ := Γ ⊓ earliestValue U P j
  have hΓ : Δ ≤ Γ := inf_le_left
  have hJ : Δ ≤ earliestValue U P j := inf_le_right
  have hLe := earliestValue_le_candidate (hΓ.trans hOrd) hJ
    (le_inf (hΓ.trans hi) (le_inf (hΓ.trans hEi) (hΓ.trans hLi)))
  have hHJ : Δ ≤ high j := by
    refine (le_inf le_rfl hLe).trans ?_
    rw [inf_sup_left]
    apply sup_le
    · exact (le_inf (bSet.bv_symm inf_le_right) (inf_le_left.trans (hΓ.trans hHi))).trans (hHigh i j)
    · exact (le_inf (inf_le_left.trans (hΓ.trans (hAgree.trans (iInf_le _ j))))
        (le_inf (le_inf inf_le_right (inf_le_left.trans (hJ.trans (inf_le_left.trans
          (inf_le_right.trans inf_le_left))))) (inf_le_left.trans (hJ.trans (inf_le_left.trans
          (inf_le_right.trans inf_le_right)))))).trans bv_imp_elim
  have hCandJ : Δ ≤ C j := le_inf hHJ (le_iSup_of_le y (le_inf (hΓ.trans hy) hJ))
  have hFirst : Δ ≤ earliestValue U C j := by
    refine le_inf (le_inf (hJ.trans (inf_le_left.trans inf_le_left)) hCandJ) ?_
    apply le_iInf
    intro k
    rw [← deduction]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    let Ξ := (Δ ⊓ ((k ∈ᴮ U) ⊓ C k)) ⊓ (k ∈ᴮ j)
    have hΔ : Ξ ≤ Δ := inf_le_left.trans inf_le_left
    have hkU : Ξ ≤ k ∈ᴮ U := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hkC : Ξ ≤ C k := inf_le_left.trans (inf_le_right.trans inf_le_right)
    have hKJ : Ξ ≤ k ∈ᴮ j := inf_le_right
    have hKI : Ξ ≤ k ∈ᴮ i := by
      refine (le_inf le_rfl (hΔ.trans hLe)).trans ?_
      rw [inf_sup_left]
      apply sup_le
      · exact bSet.mem_congr bSet.bv_refl inf_le_right (inf_le_left.trans hKJ)
      · exact inputOrdinal_trans (inf_le_left.trans (hΔ.trans (hΓ.trans hOrd)))
          (inf_le_left.trans (hΔ.trans (hΓ.trans hi))) inf_le_right (inf_le_left.trans hKJ)
    have hkLabel : Ξ ≤ ⨆ z : bSet B, (z ∈ᴮ Y) ⊓ earliestValue U (fun l => eligible l ⊓ label l z) k :=
      hkC.trans inf_le_right
    refine (le_inf le_rfl hkLabel).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro z
    let Φ := Ξ ⊓ ((z ∈ᴮ Y) ⊓ earliestValue U (fun l => eligible l ⊓ label l z) k)
    have hkE : Φ ≤ eligible k := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans
      (inf_le_right.trans inf_le_left)))
    have hkH : Φ ≤ high k := inf_le_left.trans (hkC.trans inf_le_left)
    have hkY : Φ ≤ label k y := (le_inf
      (inf_le_left.trans (hΔ.trans (hΓ.trans (hForced.trans (iInf_le _ k)))))
      (le_inf (le_inf (inf_le_left.trans hKI) hkE) hkH)).trans bv_imp_elim
    have hn : Φ ≤ (k ∈ᴮ j)ᶜ := (le_inf
      (inf_le_left.trans (hΔ.trans ((hJ.trans inf_le_right).trans (iInf_le _ k))))
      (le_inf (inf_le_left.trans hkU) (le_inf hkE hkY))).trans bv_imp_elim
    exact bad_of_compl (inf_le_left.trans hKJ) hn
  exact (le_iSup_of_le j (le_inf hFirst hJ)).trans le_sup_left

/-- On the same prefix, and when fallback is wrong, reporting the true
label implies that the true target's score was strictly above a half. -/
theorem prefixPrediction_high_when_correct {Γ : B} {U Y i y fallback : bSet B}
    {eligible high : bSet B → B} {label : bSet B → bSet B → B}
    (hHigh : bSet.B_ext high)
    (hOrd : Γ ≤ bSet.Ord U) (hi : Γ ≤ i ∈ᴮ U)
    (hEi : Γ ≤ eligible i) (hLi : Γ ≤ label i y) (hFallback : Γ ≤ (y =ᴮ fallback)ᶜ)
    (hAgree : Γ ≤ ⨅ j : bSet B, ((j ∈ᴮ i) ⊓ eligible j ⊓ label j y ⊓ high j) ⟹ high i)
    (hCorrect : Γ ≤ prefixPredictionValue U Y eligible high label fallback y) :
    Γ ≤ high i := by
  unfold prefixPredictionValue at hCorrect
  refine (le_inf le_rfl hCorrect).trans ?_
  rw [inf_sup_left]
  apply sup_le
  · rw [inf_iSup_eq']
    apply iSup_le
    intro j
    let Δ := Γ ⊓ (earliestValue U (majorityCandidate U Y eligible high label) j ⊓
      earliestValue U (fun l => eligible l ⊓ label l y) j)
    have hΓ : Δ ≤ Γ := inf_le_left
    have hJ : Δ ≤ earliestValue U (fun l => eligible l ⊓ label l y) j := inf_le_right.trans inf_le_right
    have hJH : Δ ≤ high j := inf_le_right.trans (inf_le_left.trans (inf_le_left.trans
      (inf_le_right.trans inf_le_left)))
    have hLe := earliestValue_le_candidate (hΓ.trans hOrd) hJ
      (le_inf (hΓ.trans hi) (le_inf (hΓ.trans hEi) (hΓ.trans hLi)))
    refine (le_inf le_rfl hLe).trans ?_
    rw [inf_sup_left]
    apply sup_le
    · exact (le_inf inf_le_right (inf_le_left.trans hJH)).trans (hHigh j i)
    · exact (le_inf (inf_le_left.trans (hΓ.trans (hAgree.trans (iInf_le _ j)))) (le_inf
        (le_inf (le_inf inf_le_right (inf_le_left.trans (hJ.trans (inf_le_left.trans
          (inf_le_right.trans inf_le_left))))) (inf_le_left.trans (hJ.trans (inf_le_left.trans
          (inf_le_right.trans inf_le_right))))) (inf_le_left.trans hJH))).trans bv_imp_elim
  · exact (bad_of_compl (inf_le_right.trans inf_le_right) (inf_le_left.trans hFallback)).trans bot_le

#print axioms earliestValue_exists
#print axioms earliestValue_unique
#print axioms prefixPrediction_correct_when_high
#print axioms prefixPrediction_high_when_correct

end A4CH



