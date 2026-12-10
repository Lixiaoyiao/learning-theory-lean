import A4CHNamedIidMeasureGraph

/-! Commutativity and associativity of the actual named nonnegative
cut product, and finite coordinatewise multiplication. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem nonnegativeMulCut_comm (C D : bSet B) :
    (⊤ : B) ≤ nonnegativeMulCut C D =ᴮ nonnegativeMulCut D C := by
  apply namedCut_eq_of_checked_mem (C := nonnegativeMulCut C D) (D := nonnegativeMulCut D C)
    (cutName_subset _) (cutName_subset _)
  intro q
  simp only [top_inf_eq,nonnegativeMulCut_mem]
  by_cases hq : q < 0
  · simp only [if_pos hq]
  · simp only [if_neg hq]
    apply le_antisymm
    · apply iSup_le
      intro a
      exact le_iSup_of_le (⟨(a.val.2,a.val.1),a.property.2.1,a.property.1,
        by simpa only [mul_comm a.val.2 a.val.1] using a.property.2.2⟩ :
          {a : ℚ × ℚ // 0 < a.1 ∧ 0 < a.2 ∧ q < a.1*a.2}) (le_inf inf_le_right inf_le_left)
    · apply iSup_le
      intro a
      exact le_iSup_of_le (⟨(a.val.2,a.val.1),a.property.2.1,a.property.1,
        by simpa only [mul_comm a.val.2 a.val.1] using a.property.2.2⟩ :
          {a : ℚ × ℚ // 0 < a.1 ∧ 0 < a.2 ∧ q < a.1*a.2}) (le_inf inf_le_right inf_le_left)

set_option maxHeartbeats 1500000 in
private theorem nonnegativeMulCut_assoc_le (C D E : bSet B) :
    (⊤ : B) ≤ nonnegativeMulCut (nonnegativeMulCut C D) E ⊆ᴮ nonnegativeMulCut C (nonnegativeMulCut D E) := by
  apply cutSubset_of_checked (C := nonnegativeMulCut (nonnegativeMulCut C D) E) (cutName_subset _)
  intro q
  rw [nonnegativeMulCut_mem,nonnegativeMulCut_mem,top_inf_eq]
  by_cases hq : q < 0
  · simp only [if_pos hq,le_refl]
  · simp only [if_neg hq]
    apply iSup_le
    intro x
    have hxPos : 0 < x.val.1 := x.property.1
    have hzPos : 0 < x.val.2 := x.property.2.1
    rw [nonnegativeMulCut_mem,if_neg (not_lt_of_ge hxPos.le),iSup_inf_eq']
    apply iSup_le
    intro y
    let a := y.val.1
    let b := y.val.2
    let c := x.val.2
    have ha : 0 < a := y.property.1
    have hGap : q < a*(b*c) := x.property.2.2.trans
      ((mul_lt_mul_of_pos_right y.property.2.2 hzPos).trans_eq (mul_assoc _ _ _))
    have hDiv : q/a < b*c := (div_lt_iff₀ ha).mpr (by rw [mul_comm]; exact hGap)
    obtain ⟨s,hs,hbc⟩ := exists_between hDiv
    have hsPos : 0 < s := (div_nonneg (le_of_not_gt hq) ha.le).trans_lt hs
    have hq' : q < a*s := by simpa only [mul_comm s a] using (div_lt_iff₀ ha).mp hs
    refine le_iSup_of_le (⟨(a,s),ha,hsPos,hq'⟩ : {z : ℚ × ℚ // 0 < z.1 ∧ 0 < z.2 ∧ q < z.1*z.2}) ?_
    apply le_inf (inf_le_left.trans inf_le_left)
    rw [nonnegativeMulCut_mem,if_neg (not_lt_of_ge hsPos.le)]
    exact le_iSup_of_le (⟨(b,c),y.property.2.1,hzPos,hbc⟩ :
      {z : ℚ × ℚ // 0 < z.1 ∧ 0 < z.2 ∧ s < z.1*z.2}) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)

/-- Associativity of actual lower-cut multiplication; no choice of real
representatives of the three factor names is needed. -/
theorem nonnegativeMulCut_assoc (C D E : bSet B) :
    (⊤ : B) ≤ nonnegativeMulCut (nonnegativeMulCut C D) E =ᴮ nonnegativeMulCut C (nonnegativeMulCut D E) := by
  apply bSet.subset_ext (nonnegativeMulCut_assoc_le C D E)
  have h₁ := nonnegativeMulCut_assoc_le D E C
  have h₂ := nonnegativeMulCut_assoc_le E C D
  have hD : (⊤ : B) ≤ nonnegativeMulCut C (nonnegativeMulCut D E) ⊆ᴮ nonnegativeMulCut D (nonnegativeMulCut E C) :=
    bSet.bv_rw'' (nonnegativeMulCut_comm (nonnegativeMulCut D E) C) h₁ bSet.B_ext_subset_left
  have hE : (⊤ : B) ≤ nonnegativeMulCut D (nonnegativeMulCut E C) ⊆ᴮ nonnegativeMulCut (nonnegativeMulCut C D) E :=
    bSet.bv_rw'' (nonnegativeMulCut_comm E (nonnegativeMulCut C D))
      (bSet.bv_rw'' (nonnegativeMulCut_comm (nonnegativeMulCut E C) D) h₂ bSet.B_ext_subset_left)
      bSet.B_ext_subset_right
  exact bSet.subset_trans' hD hE

private theorem nonnegativeMulCut_swap_middle (A B' C D : bSet B) :
    (⊤ : B) ≤ nonnegativeMulCut (nonnegativeMulCut A B') (nonnegativeMulCut C D) =ᴮ
      nonnegativeMulCut (nonnegativeMulCut A C) (nonnegativeMulCut B' D) := by
  have hInner : (⊤ : B) ≤ nonnegativeMulCut B' (nonnegativeMulCut C D) =ᴮ
      nonnegativeMulCut C (nonnegativeMulCut B' D) :=
    bSet.bv_trans (bSet.bv_symm (nonnegativeMulCut_assoc B' C D))
      (bSet.bv_trans (nonnegativeMulCut_congr_on (nonnegativeMulCut_comm B' C) bSet.bv_refl)
        (nonnegativeMulCut_assoc C B' D))
  exact bSet.bv_trans (nonnegativeMulCut_assoc A B' (nonnegativeMulCut C D))
    (bSet.bv_trans (nonnegativeMulCut_congr_on bSet.bv_refl hInner)
      (bSet.bv_symm (nonnegativeMulCut_assoc A C (nonnegativeMulCut B' D))))

/-- Product over rows commutes with multiplying the two actual
coordinate probability cut names in each row. -/
theorem namedIidCutProduct_mul_interchange (r : ℕ) (A C : Fin r → bSet B) :
    (⊤ : B) ≤ namedIidCutProduct r (fun i => nonnegativeMulCut (A i) (C i)) =ᴮ
      nonnegativeMulCut (namedIidCutProduct r A) (namedIidCutProduct r C) := by
  induction r with
  | zero =>
    change (⊤ : B) ≤ checkedCut 1 =ᴮ nonnegativeMulCut (checkedCut 1) (checkedCut 1)
    exact bSet.bv_symm (by simpa only [one_mul] using (nonnegativeMulCut_checked (B := B) 1 1 zero_le_one zero_le_one))
  | succ r ih =>
    unfold namedIidCutProduct
    exact bSet.bv_trans (nonnegativeMulCut_congr_on bSet.bv_refl (ih (A ∘ Fin.succ) (C ∘ Fin.succ)))
      (nonnegativeMulCut_swap_middle _ _ _ _)

#print axioms nonnegativeMulCut_comm
#print axioms nonnegativeMulCut_assoc
#print axioms namedIidCutProduct_mul_interchange

end A4CH
