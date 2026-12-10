import A4CHFiniteWeightedCuts

/-! Exact algebraic identities for internally rounded Dedekind cuts. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedCut_eq_of_checked_mem {Γ : B} {C D : bSet B}
    (hC : Γ ≤ C ⊆ᴮ modelRationalNameCarrier B) (hD : Γ ≤ D ⊆ᴮ modelRationalNameCarrier B)
    (h : ∀ q : ℚ, Γ ⊓ (rationalTag q ∈ᴮ C) = Γ ⊓ (rationalTag q ∈ᴮ D)) :
    Γ ≤ C =ᴮ D :=
  bSet.subset_ext (cutSubset_of_checked hC (fun q => (h q).le.trans inf_le_right))
    (cutSubset_of_checked hD (fun q => (h q).ge.trans inf_le_right))

theorem roundedCut_subset {Γ : B} {C : bSet B} (h : Γ ≤ C ∈ᴮ roundedCutCarrier B) :
    Γ ≤ C ⊆ᴮ modelRationalNameCarrier B :=
  (h.trans_eq (roundedCutCarrier_mem C)).trans
    (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))

theorem addCut_comm (C D : bSet B) : (⊤ : B) ≤ addCut C D =ᴮ addCut D C := by
  have step (C D : bSet B) : (⊤ : B) ≤ addCut C D ⊆ᴮ addCut D C := by
    apply cutSubset_of_checked (C := addCut C D) (D := addCut D C) (cutName_subset _)
    intro q
    rw [top_inf_eq,addCut_mem,addCut_mem]
    apply iSup_le
    intro ab
    exact le_iSup_of_le (⟨(ab.val.2,ab.val.1),by simpa only [add_comm] using ab.property⟩ :
      {ab : ℚ × ℚ // q < ab.1 + ab.2}) (le_inf inf_le_right inf_le_left)
  exact bSet.subset_ext (step C D) (step D C)

theorem addCut_assoc (C D E : bSet B) : (⊤ : B) ≤ addCut (addCut C D) E =ᴮ addCut C (addCut D E) := by
  have step (C D E : bSet B) : (⊤ : B) ≤ addCut (addCut C D) E ⊆ᴮ addCut C (addCut D E) := by
    apply cutSubset_of_checked (C := addCut (addCut C D) E) (D := addCut C (addCut D E)) (cutName_subset _)
    intro q
    rw [top_inf_eq,addCut_mem,addCut_mem]
    apply iSup_le
    intro ab
    rw [addCut_mem,iSup_inf_eq']
    apply iSup_le
    intro cd
    have h : q - cd.val.1 < cd.val.2 + ab.val.2 := by
      have h₁ := ab.property
      have h₂ := cd.property
      linarith
    obtain ⟨u,hu,hu'⟩ := exists_between h
    apply le_iSup_of_le (⟨(cd.val.1,u),by dsimp; linarith⟩ : {ab : ℚ × ℚ // q < ab.1 + ab.2})
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    rw [addCut_mem]
    exact le_iSup_of_le (⟨(cd.val.2,ab.val.2),hu'⟩ : {ab : ℚ × ℚ // u < ab.1 + ab.2})
      (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
  apply bSet.subset_ext (step C D E)
  have hLeft : (⊤ : B) ≤ addCut (addCut E D) C =ᴮ addCut C (addCut D E) :=
    bSet.bv_trans (addCut_congr (addCut_comm E D) bSet.bv_refl) (addCut_comm _ _)
  have hRight : (⊤ : B) ≤ addCut E (addCut D C) =ᴮ addCut (addCut C D) E :=
    bSet.bv_trans (addCut_congr bSet.bv_refl (addCut_comm D C)) (addCut_comm _ _)
  exact bSet.bv_rw'' hRight (bSet.bv_rw'' hLeft (step E D C) bSet.B_ext_subset_left) bSet.B_ext_subset_right

theorem addCut_zero_left {Γ : B} {C : bSet B} (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) :
    Γ ≤ addCut (checkedCut 0) C =ᴮ C := by
  apply bSet.subset_ext
  · apply cutSubset_of_checked (C := addCut (checkedCut 0) C) (D := C)
      (le_top.trans (cutName_subset _))
    intro q
    rw [addCut_mem,inf_iSup_eq']
    apply iSup_le
    intro ab
    rw [checkedCut_mem]
    by_cases ha : ab.val.1 < 0
    · rw [if_pos ha,top_inf_eq]
      exact cut_down hC (by have he := ab.property; linarith)
    · rw [if_neg ha,bot_inf_eq,inf_bot_eq]
      exact bot_le
  · apply cutSubset_of_checked (C := C) (D := addCut (checkedCut 0) C) (roundedCut_subset hC)
    intro q
    have hRounded := (hC.trans_eq (roundedCutCarrier_mem C)).trans (inf_le_right.trans (iInf_le _ q))
    refine (deduction.mpr hRounded).trans ?_
    rw [addCut_mem]
    apply iSup_le
    intro r
    let a := (q-r.val)/2
    have ha : a < 0 := by dsimp [a]; linarith [r.property]
    have hq : q < a+r.val := by dsimp [a]; linarith [r.property]
    apply le_iSup_of_le (⟨(a,r.val),hq⟩ : {ab : ℚ × ℚ // q < ab.1 + ab.2})
    rw [checkedCut_mem,if_pos ha,top_inf_eq]

theorem addCut_zero_right {Γ : B} {C : bSet B} (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) :
    Γ ≤ addCut C (checkedCut 0) =ᴮ C :=
  bSet.bv_trans (le_top.trans (addCut_comm _ _)) (addCut_zero_left hC)

theorem le_addCut_of_nonnegative {Γ : B} {C D : bSet B} (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B)
    (hD : Γ ≤ checkedCut 0 ⊆ᴮ D) : Γ ≤ C ⊆ᴮ addCut C D := by
  have h : Γ ≤ addCut C (checkedCut 0) ⊆ᴮ addCut C D := addCut_subset_mono bSet.subset_self hD
  exact bSet.bv_rw'' (addCut_zero_right hC) h bSet.B_ext_subset_left

theorem scaleCut_add_positive (a : ℚ) (ha : 0 < a) (C D : bSet B) :
    (⊤ : B) ≤ scaleCut a (addCut C D) =ᴮ addCut (scaleCut a C) (scaleCut a D) := by
  have hs : (⊤ : B) ≤ scaleCut a (addCut C D) ⊆ᴮ modelRationalNameCarrier B := by
    rw [scaleCut,if_pos ha]; exact cutName_subset _
  apply namedCut_eq_of_checked_mem (C := scaleCut a (addCut C D)) (D := addCut (scaleCut a C) (scaleCut a D))
    hs (cutName_subset _)
  intro r
  simp only [top_inf_eq,scaleCut_mem ha,addCut_mem]
  apply le_antisymm
  · apply iSup_le
    intro uv
    have hq : r < uv.val.1*a+uv.val.2*a := by rw [← add_mul]; exact (div_lt_iff₀ ha).mp uv.property
    apply le_iSup_of_le (⟨(uv.val.1*a,uv.val.2*a),hq⟩ : {ab : ℚ × ℚ // r < ab.1 + ab.2})
    change _ ≤ (rationalTag (uv.val.1*a/a) ∈ᴮ C) ⊓ (rationalTag (uv.val.2*a/a) ∈ᴮ D)
    rw [mul_div_cancel_right₀ _ ha.ne',mul_div_cancel_right₀ _ ha.ne']
  · apply iSup_le
    intro uv
    have hq : r/a < uv.val.1/a+uv.val.2/a := by rw [← add_div]; exact (div_lt_div_iff_of_pos_right ha).mpr uv.property
    exact le_iSup_of_le (⟨(uv.val.1/a,uv.val.2/a),hq⟩ : {ab : ℚ × ℚ // r/a < ab.1 + ab.2}) le_rfl

theorem scaleCut_add_nonneg (a : ℚ) (ha : 0 ≤ a) (C D : bSet B) :
    (⊤ : B) ≤ scaleCut a (addCut C D) =ᴮ addCut (scaleCut a C) (scaleCut a D) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    simp only [scaleCut,lt_irrefl,if_false]
    exact bSet.bv_symm (addCut_zero_left (checkedCut_typed 0))
  · exact scaleCut_add_positive a h C D

theorem scaleCut_one {Γ : B} {C : bSet B} (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) :
    Γ ≤ scaleCut 1 C =ᴮ C := by
  have h : Γ ≤ scaleCut 1 C ⊆ᴮ modelRationalNameCarrier B := by
    rw [scaleCut,if_pos zero_lt_one]
    exact le_top.trans (cutName_subset _)
  apply namedCut_eq_of_checked_mem h (roundedCut_subset hC)
  intro q
  rw [scaleCut_mem zero_lt_one,div_one]

theorem scaleCut_mul (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (C : bSet B) :
    (⊤ : B) ≤ scaleCut a (scaleCut b C) =ᴮ scaleCut (a*b) C := by
  rcases eq_or_lt_of_le ha with h | ha
  · subst a
    simp only [scaleCut,lt_irrefl,if_false,zero_mul]
    exact bSet.bv_refl
  rcases eq_or_lt_of_le hb with h | hb
  · subst b
    have hz : scaleCut 0 C = checkedCut 0 := by rw [scaleCut,if_neg (lt_irrefl 0)]
    rw [mul_zero,hz]
    simpa only [mul_zero] using (scaleCut_checked (B := B) a 0 ha.le)
  have hab : 0 < a*b := mul_pos ha hb
  have h (d : ℚ) (hd : 0 < d) (D : bSet B) : (⊤ : B) ≤ scaleCut d D ⊆ᴮ modelRationalNameCarrier B := by
    rw [scaleCut,if_pos hd]
    exact cutName_subset _
  apply namedCut_eq_of_checked_mem (h a ha _) (h (a*b) hab _)
  intro q
  rw [scaleCut_mem ha,scaleCut_mem hb,scaleCut_mem hab,div_div]

set_option maxHeartbeats 750000 in
theorem scaleCut_add_scalar {Γ : B} (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {C : bSet B} (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) :
    Γ ≤ scaleCut (a+b) C =ᴮ addCut (scaleCut a C) (scaleCut b C) := by
  rcases eq_or_lt_of_le ha with h | ha
  · subst a
    rw [zero_add]
    have hh : scaleCut 0 C = checkedCut 0 := by rw [scaleCut,if_neg (lt_irrefl 0)]
    rw [hh]
    exact bSet.bv_symm (addCut_zero_left (scaleCut_typed b hC))
  rcases eq_or_lt_of_le hb with h | hb
  · subst b
    rw [add_zero]
    have hh : scaleCut 0 C = checkedCut 0 := by rw [scaleCut,if_neg (lt_irrefl 0)]
    rw [hh]
    exact bSet.bv_symm (addCut_zero_right (scaleCut_typed a hC))
  have hab : 0 < a+b := add_pos ha hb
  apply namedCut_eq_of_checked_mem (C := scaleCut (a+b) C) (D := addCut (scaleCut a C) (scaleCut b C))
    (roundedCut_subset (scaleCut_typed (a+b) hC))
    (le_top.trans (cutName_subset _))
  intro q
  rw [scaleCut_mem hab,addCut_mem]
  simp only [scaleCut_mem ha,scaleCut_mem hb]
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    have hp := (hC.trans_eq (roundedCutCarrier_mem C)).trans (inf_le_right.trans (iInf_le _ (q/(a+b))))
    refine (deduction.mpr hp).trans ?_
    apply iSup_le
    intro r
    have hq : q < r.val*a + r.val*b := by
      rw [← mul_add]
      exact (div_lt_iff₀ hab).mp r.property
    apply le_iSup_of_le (⟨(r.val*a,r.val*b),hq⟩ : {ab : ℚ × ℚ // q < ab.1 + ab.2})
    change (rationalTag r.val ∈ᴮ C) ≤
      (rationalTag (r.val*a/a) ∈ᴮ C) ⊓ (rationalTag (r.val*b/b) ∈ᴮ C)
    rw [mul_div_cancel_right₀ _ ha.ne',mul_div_cancel_right₀ _ hb.ne',inf_idem]
  · refine le_inf inf_le_left ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro r
    by_cases hl : r.val.2/b ≤ r.val.1/a
    · have hR : r.val.2 ≤ r.val.1/a*b := (div_le_iff₀ hb).mp hl
      have he : r.val.1/a*a = r.val.1 := div_mul_cancel₀ _ ha.ne'
      have hq : q/(a+b) < r.val.1/a := by
        apply (div_lt_iff₀ hab).mpr
        rw [mul_add,he]
        exact r.property.trans_le (add_le_add_right hR _)
      exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (cut_down hC hq)
    · have hL : r.val.1 ≤ r.val.2/b*a := (div_le_iff₀ ha).mp (le_of_lt (lt_of_not_ge hl))
      have he : r.val.2/b*b = r.val.2 := div_mul_cancel₀ _ hb.ne'
      have hq : q/(a+b) < r.val.2/b := by
        apply (div_lt_iff₀ hab).mpr
        rw [mul_add,he]
        exact r.property.trans_le (add_le_add_left hL _)
      exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (cut_down hC hq)

#print axioms addCut_assoc
#print axioms addCut_zero_left
#print axioms scaleCut_add_positive
#print axioms scaleCut_add_scalar

end A4CH
