import A4BooleanDedekindCuts

/-! The quantitative failure bound on named masses uses exact rational cuts
and Boolean-local addition and domination. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Simultaneous strict lower tests for the failure mass and the total
charge cannot exceed the signed threshold imposed by the reference law. -/
theorem namedFailureMass_no_joint_lower_tests {G : B}
    {M Mc N Nc T : bSet B} {θ s r : ℚ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hM : G ≤ addCut M Mc =ᴮ checkedCut 1)
    (hN : G ≤ addCut N Nc =ᴮ T)
    (hFail : G ≤ N ⊆ᴮ scaleCut θ M)
    (hRest : G ≤ Nc ⊆ᴮ Mc)
    (hr : 1-(1-θ)*s ≤ r) :
    G ⊓ ((rationalTag s ∈ᴮ M) ⊓ (rationalTag r ∈ᴮ T)) ≤ ⊥ := by
  let D : B := G ⊓ ((rationalTag s ∈ᴮ M) ⊓ (rationalTag r ∈ᴮ T))
  change D ≤ ⊥
  have hDG : D ≤ G := inf_le_left
  have hDs : D ≤ rationalTag s ∈ᴮ M := inf_le_right.trans inf_le_left
  have hDT : D ≤ rationalTag r ∈ᴮ T := inf_le_right.trans inf_le_right
  have hDa : D ≤ rationalTag r ∈ᴮ addCut N Nc :=
    bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hDG.trans hN)) hDT
  refine (le_inf le_rfl hDa).trans ?_
  rw [addCut_mem,inf_iSup_eq']
  apply iSup_le
  intro xy
  rcases xy with ⟨⟨x,y⟩,hxy⟩
  let E : B := D ⊓ ((rationalTag x ∈ᴮ N) ⊓ (rationalTag y ∈ᴮ Nc))
  change E ≤ ⊥
  have hEG : E ≤ G := inf_le_left.trans hDG
  have hEs : E ≤ rationalTag s ∈ᴮ M := inf_le_left.trans hDs
  have hEx : E ≤ rationalTag (x/θ) ∈ᴮ M := by
    rw [← scaleCut_mem hθ]
    exact bSet.mem_of_mem_subset (hEG.trans hFail) (inf_le_right.trans inf_le_left)
  have hEy : E ≤ rationalTag y ∈ᴮ Mc :=
    bSet.mem_of_mem_subset (hEG.trans hRest) (inf_le_right.trans inf_le_right)
  let p := max s (x/θ)
  have hEp : E ≤ rationalTag p ∈ᴮ M := by
    by_cases h : s ≤ x/θ
    · simpa only [p,max_eq_right h] using hEx
    · simpa only [p,max_eq_left (le_of_not_ge h)] using hEs
  have hx : x ≤ θ*p := by
    have hp : x/θ ≤ p := le_max_right _ _
    linarith [(div_le_iff₀ hθ).mp hp]
  have hAffine : (1-θ)*s ≤ (1-θ)*p :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ₁)
  have hpy : 1 < p+y := by linarith
  have hRef : E ≤ rationalTag 1 ∈ᴮ addCut M Mc := by
    rw [addCut_mem]
    exact le_iSup_of_le ⟨(p,y),hpy⟩ (le_inf hEp hEy)
  have hImpossible : E ≤ rationalTag 1 ∈ᴮ checkedCut 1 :=
    bSet.mem_congr bSet.bv_refl (hEG.trans hM) hRef
  simpa only [checkedCut_mem,if_neg (lt_irrefl (1 : ℚ))] using hImpossible

/-- If the total named charge has mass at least a checked value c, then
the actual reference-law failure mass is at most (1-c)/(1-θ). -/
theorem namedFailureMass_le_checked_of_dominated_charge {G : B}
    {M Mc N Nc T : bSet B} {θ c : ℚ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hTyped : G ≤ M ∈ᴮ roundedCutCarrier B)
    (hM : G ≤ addCut M Mc =ᴮ checkedCut 1)
    (hN : G ≤ addCut N Nc =ᴮ T)
    (hFail : G ≤ N ⊆ᴮ scaleCut θ M)
    (hRest : G ≤ Nc ⊆ᴮ Mc)
    (hTotal : G ≤ checkedCut c ⊆ᴮ T) :
    G ≤ M ⊆ᴮ checkedCut ((1-c)/(1-θ)) := by
  rw [roundedCutCarrier_mem] at hTyped
  apply cutSubset_of_checked
    (hTyped.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))
  intro q
  rw [checkedCut_mem]
  by_cases hq : q < (1-c)/(1-θ)
  · rw [if_pos hq]
    exact le_top
  · rw [if_neg hq]
    have hδ : 0 < 1-θ := sub_pos.mpr hθ₁
    have hq' : 1-c ≤ q*(1-θ) := (div_le_iff₀ hδ).mp (le_of_not_gt hq)
    have hRound : G ≤ (rationalTag q ∈ᴮ M) ⟹
        (⨆ s : {s : ℚ // q < s}, rationalTag s.val ∈ᴮ M) :=
      hTyped.trans (inf_le_right.trans (iInf_le _ q))
    rw [← deduction] at hRound
    refine (le_inf inf_le_left hRound).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro s
    let r := 1-(1-θ)*s.val
    have hrs : (1-θ)*q < (1-θ)*s.val := mul_lt_mul_of_pos_left s.property hδ
    have hrc : r < c := by dsimp [r]; linarith
    have hT : G ≤ rationalTag r ∈ᴮ T := bSet.mem_of_mem_subset hTotal (by
      rw [checkedCut_mem,if_pos hrc]
      exact le_top)
    have hAt : G ⊓ (rationalTag s.val ∈ᴮ M) ≤
        G ⊓ ((rationalTag s.val ∈ᴮ M) ⊓ (rationalTag r ∈ᴮ T)) :=
      le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hT))
    exact hAt.trans (namedFailureMass_no_joint_lower_tests hθ hθ₁.le hM hN hFail hRest
      (show 1-(1-θ)*s.val ≤ r from le_rfl))

#print axioms namedFailureMass_no_joint_lower_tests
#print axioms namedFailureMass_le_checked_of_dominated_charge

end A4CH

