import A4CHNamedRectangleLayerSum
import A4CHNamedLayerPartition
import A4CHNamedCutProduct

/-! The exact product formula for the strict layer integral of an
actual named rectangle score. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem rectangleLayerMask_bracket {D : B} {C : bSet B} (m : ℕ)
    (mask : Fin (m+1) → Bool) (ht : D ≤ C ∈ᴮ roundedCutCarrier B)
    (h₀ : D ≤ checkedCut 0 ⊆ᴮ C) (h₁ : D ≤ C ⊆ᴮ checkedCut 1)
    (hM : D ≤ rectangleLayerBand m C mask) :
    D ≤ (checkedCut (rectangleLayerWeight m mask) ⊆ᴮ C) ⊓
      (C ⊆ᴮ checkedCut (rectangleLayerWeight m mask + 1/(m+1:ℕ))) := by
  have h := namedStrictMask_brackets (Nat.succ_pos m) ht h₀ h₁ mask
    (fun j => hM.trans (iInf_le _ j))
  have he : (∑ j : Fin (m+1), if mask j then (1/((m+1:ℕ):ℚ)) else 0) = rectangleLayerWeight m mask := by
    calc
      _ = ∑ j : Fin (m+1), (if mask j then (1:ℚ) else 0) * (1/((m+1:ℕ):ℚ)) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      _ = _ := by rw [← Finset.sum_mul,rectangleLayerWeight]; ring
  dsimp only at h
  rw [he] at h
  exact h

set_option maxHeartbeats 1850000 in
/-- The rectangle score's actual strict layer integral is exactly the
product of the two named marginal masses. Arbitrarily varying named
values are handled by finite mask branches and strict rational witnesses. -/
theorem namedRectangle_section_integral {Γ : B} {S X σ τ A C graph nulls : bSet B}
    {μ : bSet B → bSet B} (μLaw : NamedFiniteCutLaw Γ S σ μ)
    (f : NamedUnitTrainingScore Γ S σ) (ν : NamedProbabilityCutReading Γ X τ graph nulls)
    (hA : Γ ≤ A ∈ᴮ σ) (hC : Γ ≤ C ∈ᴮ τ)
    (hValue : ∀ s, f.value s = ν.mass (namedRelationSection X (bSet.prod A C) s)) :
    Γ ≤ f.namedIntegral μ =ᴮ nonnegativeMulCut (μ A) (ν.mass C) := by
  let P := μ A
  let V := ν.mass C
  let M := nonnegativeMulCut P V
  have hP : Γ ≤ P ∈ᴮ roundedCutCarrier B := (le_inf le_rfl hA).trans (μLaw.typed _)
  have hP₀ : Γ ≤ checkedCut 0 ⊆ᴮ P := (le_inf le_rfl hA).trans (μLaw.nonnegative _)
  have hV : Γ ≤ V ∈ᴮ roundedCutCarrier B := (le_inf le_rfl hC).trans (ν.finite.typed _)
  have hV₀ : Γ ≤ checkedCut 0 ⊆ᴮ V := (le_inf le_rfl hC).trans (ν.finite.nonnegative _)
  have hV₁ : Γ ≤ V ⊆ᴮ checkedCut 1 := (le_inf le_rfl hC).trans (ν.finite.bounded _)
  have hLayer {D : B} (hD : D ≤ Γ) (m : ℕ) (mask : Fin (m+1) → Bool)
      (hM : D ≤ rectangleLayerBand m V mask) :
      D ≤ f.strictLayerSum μ m =ᴮ nonnegativeMulCut P (checkedCut (rectangleLayerWeight m mask)) :=
    bSet.bv_trans (namedRectangle_strictLayerSum_eq_scaled μLaw f ν hA hC hValue hD m mask hM)
      (bSet.bv_symm (nonnegativeMulCut_checked_right _ (rectangleLayerWeight_nonnegative m mask)
        (hD.trans hP) (hD.trans hP₀)))
  change Γ ≤ f.namedIntegral μ =ᴮ M
  apply bSet.subset_ext
  · apply countableCutSup_le_of_forall
    intro m
    refine (le_inf le_rfl (le_top.trans (rectangleLayerBand_cover m V))).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro mask
    let D := Γ ⊓ rectangleLayerBand m V mask
    have hD : D ≤ Γ := inf_le_left
    have hB : D ≤ rectangleLayerBand m V mask := inf_le_right
    have hBr := rectangleLayerMask_bracket m mask (hD.trans hV) (hD.trans hV₀) (hD.trans hV₁) hB
    have hMul : D ≤ nonnegativeMulCut P (checkedCut (rectangleLayerWeight m mask)) ⊆ᴮ M :=
      nonnegativeMulCut_mono bSet.subset_self (hBr.trans inf_le_left)
    exact bSet.bv_rw'' (bSet.bv_symm (hLayer hD m mask hB)) hMul bSet.B_ext_subset_left
  · apply cutSubset_of_checked (C := M) (le_top.trans (cutName_subset _))
    intro q
    change Γ ⊓ (rationalTag q ∈ᴮ nonnegativeMulCut P V) ≤ rationalTag q ∈ᴮ f.namedIntegral μ
    rw [nonnegativeMulCut_mem]
    by_cases hq : q < 0
    · rw [if_pos hq,inf_top_eq]
      exact bSet.mem_of_mem_subset (f.namedIntegral_unit μLaw).2.1 (by rw [checkedCut_mem,if_pos hq]; exact le_top)
    · rw [if_neg hq,inf_iSup_eq']
      apply iSup_le
      intro ab
      let a := ab.val.1
      let b := ab.val.2
      have ha : 0 < a := ab.property.1
      have hab : 0 < a*b-q := sub_pos.mpr ab.property.2.2
      obtain ⟨m,hm⟩ := exists_nat_gt (a/(a*b-q))
      let δ : ℚ := 1/(m+1:ℕ)
      have ht : (0:ℚ) < (m+1:ℕ) := by positivity
      have haδ : a*δ < a*b-q := by
        unfold δ
        rw [mul_one_div]
        apply (div_lt_iff₀ ht).mpr
        have hh := (div_lt_iff₀ hab).mp hm
        push_cast
        nlinarith
      let H := Γ ⊓ ((rationalTag a ∈ᴮ P) ⊓ (rationalTag b ∈ᴮ V))
      change H ≤ _
      refine (le_inf le_rfl (le_top.trans (rectangleLayerBand_cover m V))).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro mask
      let D := H ⊓ rectangleLayerBand m V mask
      have hD : D ≤ Γ := inf_le_left.trans inf_le_left
      have hBand : D ≤ rectangleLayerBand m V mask := inf_le_right
      let w := rectangleLayerWeight m mask
      have hBr := rectangleLayerMask_bracket m mask (hD.trans hV) (hD.trans hV₀) (hD.trans hV₁) hBand
      have hTest : D ≤ rationalTag b ∈ᴮ checkedCut (w+δ) :=
        bSet.mem_of_mem_subset (hBr.trans inf_le_right) (inf_le_left.trans (inf_le_right.trans inf_le_right))
      by_cases hb : b < w+δ
      · have hw : q < a*w := by
          have hp := mul_lt_mul_of_pos_left (show b-δ < w by linarith) ha
          nlinarith
        have hDiv : q/a < w := (div_lt_iff₀ ha).mpr (by rw [mul_comm]; exact hw)
        obtain ⟨x,hx,hxw⟩ := exists_between hDiv
        have hxPos : 0 < x := (div_nonneg (le_of_not_gt hq) ha.le).trans_lt hx
        have hax : q < a*x := by simpa only [mul_comm x a] using (div_lt_iff₀ ha).mp hx
        have hAt : D ≤ rationalTag q ∈ᴮ nonnegativeMulCut P (checkedCut w) := by
          rw [nonnegativeMulCut_mem,if_neg hq]
          exact le_iSup_of_le (⟨(a,x),ha,hxPos,hax⟩ : {ab : ℚ × ℚ // 0 < ab.1 ∧ 0 < ab.2 ∧ q < ab.1*ab.2})
            (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left)) (by rw [checkedCut_mem,if_pos hxw]; exact le_top))
        have he : D ≤ rationalTag q ∈ᴮ f.strictLayerSum μ m :=
          bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hLayer hD m mask hBand)) hAt
        rw [NamedUnitTrainingScore.namedIntegral,countableCutSup_mem]
        exact he.trans (le_iSup (fun n : ℕ => rationalTag q ∈ᴮ f.strictLayerSum μ n) m)
      · rw [checkedCut_mem,if_neg hb] at hTest
        exact hTest.trans bot_le

#print axioms namedRectangle_section_integral

end A4CH
