import A4CHNamedMeasureContinuity
import A4CHNamedScoreMesh
import A4CHNamedPolicyEvents

/-! Measurability and exact lower tests for the pointwise supremum of
bounded named section scores. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedCountableUnion_sigma {I : Type} [Countable I] {Γ : B} {X σ : bSet B}
    (F : I → bSet B) (hσ : Γ ≤ sigmaFamilyValue X σ) (hF : ∀ i, Γ ≤ F i ∈ᴮ σ) :
    Γ ≤ namedIndexedUnion F ∈ᴮ σ := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat I
  let seq : ℕ → bSet B := fun n => if h : ∃ i, e i = n then F h.choose else ∅
  have hseq (n : ℕ) : Γ ≤ seq n ∈ᴮ σ := by
    by_cases h : ∃ i, e i = n
    · simpa only [seq,dif_pos h] using hF h.choose
    · simpa only [seq,dif_neg h] using hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hen (i : I) : seq (e i) = F i := by
    let h : ∃ j, e j = e i := ⟨i,rfl⟩
    dsimp only [seq]
    rw [dif_pos h,he h.choose_spec]
  have hEq : Γ ≤ namedIndexedUnion seq =ᴮ namedIndexedUnion F := by
    apply namedSet_eq_of_mem
    intro z
    simp only [namedIndexedUnion_mem]
    apply congrArg (Γ ⊓ ·)
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases h : ∃ i, e i = n
      · dsimp only [seq]
        rw [dif_pos h]
        exact le_iSup (fun i => z ∈ᴮ F i) h.choose
      · dsimp only [seq]
        rw [dif_neg h]
        exact (bSet.bot_of_mem_empty le_rfl).trans bot_le
    · exact iSup_le fun i => le_iSup_of_le (e i) (by rw [hen])
  exact bSet.mem_congr hEq bSet.bv_refl (namedIndexedUnion_sigma seq hσ hseq)

theorem checkedCut_subset_name (q : ℚ) (C : bSet B) :
    (checkedCut q ⊆ᴮ C) = ⨅ r : {r : ℚ // r < q}, rationalTag r.val ∈ᴮ C := by
  apply le_antisymm
  · apply le_iInf
    intro r
    exact bSet.mem_of_mem_subset le_rfl (by rw [checkedCut_mem,if_pos r.property]; exact le_top)
  · apply cutSubset_of_checked (C := checkedCut q) (le_top.trans (cutName_subset _))
    intro r
    by_cases hr : r < q
    · rw [checkedCut_mem,if_pos hr,inf_top_eq]
      exact iInf_le _ (⟨r,hr⟩ : {r : ℚ // r < q})
    · rw [checkedCut_mem,if_neg hr,inf_bot_eq]
      exact bot_le

set_option maxHeartbeats 900000 in
theorem countableCutSup_unit {G : B} (C : ℕ → bSet B)
    (ht : ∀ n, G ≤ C n ∈ᴮ roundedCutCarrier B)
    (h₀ : ∀ n, G ≤ checkedCut 0 ⊆ᴮ C n) (h₁ : ∀ n, G ≤ C n ⊆ᴮ checkedCut 1) :
    G ≤ countableCutSup C ∈ᴮ roundedCutCarrier B ∧
      G ≤ checkedCut 0 ⊆ᴮ countableCutSup C ∧ G ≤ countableCutSup C ⊆ᴮ checkedCut 1 := by
  have hLo := le_countableCutSup_of_le_one 0 (le_top.trans (checkedCut_typed (B := B) 0)) (h₀ 0)
  have hHi := countableCutSup_le_of_forall h₁
  refine ⟨?_,hLo,hHi⟩
  rw [roundedCutCarrier_mem]
  unfold roundedCutValue
  refine le_inf (le_inf (le_inf (le_inf (le_top.trans (cutName_subset _)) ?_) ?_) ?_) ?_
  · apply le_iSup_of_le (-1)
    exact bSet.mem_of_mem_subset hLo (by rw [checkedCut_mem,if_pos (by norm_num)]; exact le_top)
  · apply le_iSup_of_le 1
    rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    have h := bSet.mem_of_mem_subset (inf_le_left.trans hHi)
      (inf_le_right : G ⊓ (rationalTag 1 ∈ᴮ countableCutSup C) ≤ rationalTag 1 ∈ᴮ countableCutSup C)
    simpa only [checkedCut_mem,if_neg (lt_irrefl (1:ℚ))] using h
  · apply le_iInf
    rintro ⟨⟨p,q⟩,hpq⟩
    rw [← deduction,countableCutSup_mem,countableCutSup_mem,inf_iSup_eq']
    exact iSup_le fun n => (cut_down (ht n) hpq).trans (le_iSup (fun m => rationalTag p ∈ᴮ C m) n)
  · apply le_iInf
    intro q
    rw [← deduction,countableCutSup_mem,inf_iSup_eq']
    apply iSup_le
    intro n
    have hRound := (ht n).trans_eq (roundedCutCarrier_mem (C n))
    have hLocal := deduction.mpr (hRound.trans (inf_le_right.trans (iInf_le _ q)))
    refine hLocal.trans (iSup_le fun r => ?_)
    apply le_iSup_of_le r
    rw [countableCutSup_mem]
    exact le_iSup (fun m => rationalTag r.val ∈ᴮ C m) n

/-- A strict upper bound for a supremum holds on exactly the bands
where a smaller rational is already a strict upper bound for every term. -/
theorem countableCutSup_strictSublevel {G : B} (C : ℕ → bSet B) (q : ℚ)
    (ht : ∀ n, G ≤ C n ∈ᴮ roundedCutCarrier B) :
    G ⊓ (checkedCut q ⊆ᴮ countableCutSup C)ᶜ =
      G ⊓ (⨆ r : {r : ℚ // r < q}, ⨅ n : ℕ, (checkedCut r.val ⊆ᴮ C n)ᶜ) := by
  rw [checkedCut_subset_name q,compl_iInf]
  simp only [countableCutSup_mem,compl_iSup,inf_iSup_eq']
  apply le_antisymm
  · apply iSup_le
    intro r
    obtain ⟨t,hrt,htq⟩ := exists_between r.property
    apply le_iSup_of_le (⟨t,htq⟩ : {t : ℚ // t < q})
    refine le_inf inf_le_left (le_iInf fun n => ?_)
    exact inf_le_right.trans ((iInf_le (fun j => (rationalTag r.val ∈ᴮ C j)ᶜ) n).trans
      (compl_le_compl (by rw [checkedCut_subset_name t]; exact iInf_le _ (⟨r.val,hrt⟩ : {p : ℚ // p < t}))))
  · apply iSup_le
    intro r
    apply le_iSup_of_le r
    refine le_inf inf_le_left (le_iInf fun n => ?_)
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hUpper : G ⊓ (⨅ j, (checkedCut r.val ⊆ᴮ C j)ᶜ) ≤ C n ⊆ᴮ checkedCut r.val :=
      (le_inf inf_le_left (inf_le_right.trans (iInf_le (fun j => (checkedCut r.val ⊆ᴮ C j)ᶜ) n))).trans
        (cut_upper_on_not_lower (ht n) r.val)
    have hBit := bSet.mem_of_mem_subset (inf_le_left.trans hUpper)
      (inf_le_right : (G ⊓ (⨅ j, (checkedCut r.val ⊆ᴮ C j)ᶜ)) ⊓
        (rationalTag r.val ∈ᴮ C n) ≤ rationalTag r.val ∈ᴮ C n)
    simpa only [checkedCut_mem,if_neg (lt_irrefl r.val)] using hBit

theorem inf_iInf_of_local_eq {I : Type} {G : B} {a b : I → B}
    (h : ∀ i, G ⊓ a i = G ⊓ b i) :
    G ⊓ (⨅ i, a i) = G ⊓ (⨅ i, b i) := by
  apply le_antisymm
  · exact le_inf inf_le_left (le_iInf fun i =>
      ((le_inf inf_le_left (inf_le_right.trans (iInf_le a i))).trans_eq (h i)).trans inf_le_right)
  · exact le_inf inf_le_left (le_iInf fun i =>
      ((le_inf inf_le_left (inf_le_right.trans (iInf_le b i))).trans_eq (h i).symm).trans inf_le_right)

set_option maxHeartbeats 900000 in
/-- Supremum of a countable collection of actual measurable unit scores.
Both the pointwise cut and the measurable strict sublevels are explicit names. -/
def NamedUnitTrainingScore.countableSup {Γ : B} {X σ : bSet B}
    (f : ℕ → NamedUnitTrainingScore Γ X σ) (hσ : Γ ≤ sigmaFamilyValue X σ) :
    NamedUnitTrainingScore Γ X σ where
  value z := countableCutSup (fun n => (f n).value z)
  sublevel q := namedIndexedUnion (fun r : {r : ℚ // r < q} =>
    namedHahnIntersection X (fun n => (f n).sublevel r.val))
  typed z := (countableCutSup_unit _ (fun n => (f n).typed z)
    (fun n => (f n).nonnegative z) (fun n => (f n).bounded z)).1
  nonnegative z := (countableCutSup_unit _ (fun n => (f n).typed z)
    (fun n => (f n).nonnegative z) (fun n => (f n).bounded z)).2.1
  bounded z := (countableCutSup_unit _ (fun n => (f n).typed z)
    (fun n => (f n).nonnegative z) (fun n => (f n).bounded z)).2.2
  measurable q := namedCountableUnion_sigma _ hσ (fun r =>
    namedHahnIntersection_sigma _ hσ (fun n => (f n).measurable r.val))
  sublevelValue q z := by
    rw [countableCutSup_strictSublevel _ q (fun n => (f n).typed z),namedIndexedUnion_mem,inf_iSup_eq',inf_iSup_eq']
    apply iSup_congr
    intro r
    rw [namedHahnIntersection_mem,← inf_assoc,inf_right_idem]
    exact inf_iInf_of_local_eq (fun n => (f n).sublevelValue r.val z)

#print axioms countableCutSup_unit
#print axioms NamedUnitTrainingScore.countableSup

end A4CH
