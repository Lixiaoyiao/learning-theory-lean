import A4CHNamedCutAlgebra
import A4CHNamedHahnScale
import A4CHFiniteWeightedCuts

/-! Exact products of nonnegative named Dedekind cuts, needed for
rectangles with genuinely varying marginal probabilities. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The product of two nonnegative cuts, encoded by strictly positive
rational lower witnesses. Negative rationals are always in the cut. -/
def nonnegativeMulCut (C D : bSet B) : bSet B :=
  cutName (fun q => if q < 0 then ⊤ else
    ⨆ ab : {ab : ℚ × ℚ // 0 < ab.1 ∧ 0 < ab.2 ∧ q < ab.1*ab.2},
      (rationalTag ab.val.1 ∈ᴮ C) ⊓ (rationalTag ab.val.2 ∈ᴮ D))

theorem nonnegativeMulCut_mem (C D : bSet B) (q : ℚ) :
    (rationalTag q ∈ᴮ nonnegativeMulCut C D) = if q < 0 then ⊤ else
      ⨆ ab : {ab : ℚ × ℚ // 0 < ab.1 ∧ 0 < ab.2 ∧ q < ab.1*ab.2},
        (rationalTag ab.val.1 ∈ᴮ C) ⊓ (rationalTag ab.val.2 ∈ᴮ D) :=
  cutName_mem _ _

theorem nonnegativeMulCut_mono {G : B} {C D C' D' : bSet B}
    (hC : G ≤ C ⊆ᴮ C') (hD : G ≤ D ⊆ᴮ D') :
    G ≤ nonnegativeMulCut C D ⊆ᴮ nonnegativeMulCut C' D' := by
  apply cutSubset_of_checked (C := nonnegativeMulCut C D) (le_top.trans (cutName_subset _))
  intro q
  simp only [nonnegativeMulCut_mem]
  by_cases hq : q < 0
  · simp only [if_pos hq]
    exact le_top
  simp only [if_neg hq]
  rw [inf_iSup_eq']
  apply iSup_le
  intro ab
  exact le_iSup_of_le ab (le_inf
    (bSet.mem_of_mem_subset (inf_le_left.trans hC) (inf_le_right.trans inf_le_left))
    (bSet.mem_of_mem_subset (inf_le_left.trans hD) (inf_le_right.trans inf_le_right)))

private theorem cut_round_at {G : B} {C : bSet B}
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) (q : ℚ) :
    G ⊓ (rationalTag q ∈ᴮ C) ≤
      ⨆ a : {a : ℚ // q < a}, rationalTag a.val ∈ᴮ C := by
  have h := (hC.trans_eq (roundedCutCarrier_mem C)).trans (inf_le_right.trans (iInf_le _ q))
  exact deduction.mpr h

/-- Multiplication by a checked nonnegative real agrees with the
project's existing exact rational scaling operation. -/
theorem nonnegativeMulCut_checked_right {G : B} {C : bSet B} (a : ℚ) (ha : 0 ≤ a)
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) (hC₀ : G ≤ checkedCut 0 ⊆ᴮ C) :
    G ≤ nonnegativeMulCut C (checkedCut a) =ᴮ scaleCut a C := by
  rcases ha.eq_or_lt with he | ha
  · have ha : a = 0 := he.symm
    subst a
    simp only [scaleCut,lt_irrefl,if_false]
    apply namedCut_eq_of_checked_mem (C := nonnegativeMulCut C (checkedCut 0)) (D := checkedCut 0)
      (le_top.trans (cutName_subset _)) (le_top.trans (cutName_subset _))
    intro q
    simp only [nonnegativeMulCut_mem,checkedCut_mem]
    by_cases hq : q < 0
    · simp only [if_pos hq]
    simp only [if_neg hq]
    have hz (ab : {ab : ℚ × ℚ // 0 < ab.1 ∧ 0 < ab.2 ∧ q < ab.1*ab.2}) :
        (if ab.val.2 < 0 then (⊤ : B) else ⊥) = ⊥ := if_neg (not_lt_of_ge ab.property.2.1.le)
    simp only [hz,inf_bot_eq,iSup_bot]
  have hs : G ≤ scaleCut a C ⊆ᴮ modelRationalNameCarrier B :=
    roundedCut_subset (scaleCut_typed a hC)
  apply namedCut_eq_of_checked_mem (C := nonnegativeMulCut C (checkedCut a)) (D := scaleCut a C)
    (le_top.trans (cutName_subset _)) hs
  intro q
  rw [nonnegativeMulCut_mem,scaleCut_mem ha]
  by_cases hq : q < 0
  · rw [if_pos hq,inf_top_eq]
    have hc : G ≤ rationalTag (q/a) ∈ᴮ C := bSet.mem_of_mem_subset hC₀ (by
      rw [checkedCut_mem,if_pos (div_neg_of_neg_of_pos hq ha)]
      exact le_top)
    exact (inf_eq_left.mpr hc).symm
  rw [if_neg hq]
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [inf_iSup_eq']
    apply iSup_le
    intro ab
    rw [checkedCut_mem]
    by_cases hb : ab.val.2 < a
    · rw [if_pos hb,inf_top_eq]
      have hx : q/a < ab.val.1 := (div_lt_iff₀ ha).mpr
        (ab.property.2.2.trans (mul_lt_mul_of_pos_left hb ab.property.1))
      exact cut_down hC hx
    · rw [if_neg hb,inf_bot_eq,inf_bot_eq]
      exact bot_le
  · refine (le_inf inf_le_left (cut_round_at hC (q/a))).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro x
    have hx : 0 < x.val := (div_nonneg (le_of_not_gt hq) ha.le).trans_lt x.property
    have hqa : q/x.val < a := by
      apply (div_lt_iff₀ hx).mpr
      exact (mul_comm x.val a) ▸ (div_lt_iff₀ ha).mp x.property
    obtain ⟨b,hb,hba⟩ := exists_between hqa
    have hbp : 0 < b := (div_nonneg (le_of_not_gt hq) hx.le).trans_lt hb
    have hab : q < x.val*b := by simpa only [mul_comm b x.val] using (div_lt_iff₀ hx).mp hb
    apply le_inf inf_le_left
    apply le_iSup_of_le (⟨(x.val,b),hx,hbp,hab⟩ :
      {ab : ℚ × ℚ // 0 < ab.1 ∧ 0 < ab.2 ∧ q < ab.1*ab.2})
    rw [checkedCut_mem,if_pos hba,inf_top_eq]
    exact inf_le_right

theorem nonnegativeMulCut_checked (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (⊤ : B) ≤ nonnegativeMulCut (checkedCut a) (checkedCut b) =ᴮ checkedCut (a*b) :=
  bSet.bv_trans (nonnegativeMulCut_checked_right b hb (checkedCut_typed a) (namedCheckedCut_mono 0 a ha))
    (by simpa only [mul_comm b a] using (scaleCut_checked b a hb : (⊤ : B) ≤ _))

/-- Actual named rectangle masses respect rational upper bounds of both
marginals, without selecting ground representatives of either mass. -/
theorem nonnegativeMulCut_le_checked {G : B} {C D : bSet B} {a b : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : G ≤ C ⊆ᴮ checkedCut a) (hD : G ≤ D ⊆ᴮ checkedCut b) :
    G ≤ nonnegativeMulCut C D ⊆ᴮ checkedCut (a*b) :=
  bSet.bv_rw'' (le_top.trans (nonnegativeMulCut_checked a b ha hb)) (nonnegativeMulCut_mono hC hD)
    bSet.B_ext_subset_right

/-- The product of two unit-bounded mass names is a genuine unit-bounded
rounded cut. -/
theorem nonnegativeMulCut_unit {G : B} {C D : bSet B}
    (hC : G ≤ C ⊆ᴮ checkedCut 1) (hD : G ≤ D ⊆ᴮ checkedCut 1) :
    G ≤ nonnegativeMulCut C D ∈ᴮ roundedCutCarrier B ∧
      G ≤ checkedCut 0 ⊆ᴮ nonnegativeMulCut C D ∧ G ≤ nonnegativeMulCut C D ⊆ᴮ checkedCut 1 := by
  let U := nonnegativeMulCut C D
  have h₁ : G ≤ U ⊆ᴮ checkedCut 1 := by
    simpa only [U,one_mul] using nonnegativeMulCut_le_checked zero_le_one zero_le_one hC hD
  refine ⟨?_,?_,h₁⟩
  · change G ≤ U ∈ᴮ roundedCutCarrier B
    rw [roundedCutCarrier_mem]
    unfold roundedCutValue
    refine le_inf (le_inf (le_inf (le_inf (le_top.trans (cutName_subset _)) ?_) ?_) ?_) ?_
    · apply le_iSup_of_le (-1)
      change G ≤ rationalTag (-1) ∈ᴮ nonnegativeMulCut C D
      rw [nonnegativeMulCut_mem,if_pos (by norm_num)]
      exact le_top
    · apply le_iSup_of_le 1
      rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
      have h := bSet.mem_of_mem_subset (inf_le_left.trans h₁)
        (inf_le_right : G ⊓ (rationalTag 1 ∈ᴮ U) ≤ rationalTag 1 ∈ᴮ U)
      simpa only [checkedCut_mem,if_neg (lt_irrefl (1:ℚ))] using h
    · apply le_iInf
      rintro ⟨⟨p,q⟩,hpq⟩
      rw [← deduction]
      simp only [U,nonnegativeMulCut_mem]
      by_cases hp : p < 0
      · rw [if_pos hp]
        exact le_top
      have hq := not_lt_of_ge ((le_of_not_gt hp).trans hpq.le)
      simp only [if_neg hp,if_neg hq,inf_iSup_eq']
      exact iSup_le fun ab => le_iSup_of_le ⟨ab.val,ab.property.1,ab.property.2.1,
        hpq.trans ab.property.2.2⟩ inf_le_right
    · apply le_iInf
      intro q
      rw [← deduction]
      by_cases hq : q < 0
      · obtain ⟨p,hqp,hp⟩ := exists_between hq
        exact le_iSup_of_le (⟨p,hqp⟩ : {p : ℚ // q < p}) (by
          change _ ≤ rationalTag p ∈ᴮ nonnegativeMulCut C D
          simp only [nonnegativeMulCut_mem,if_pos hp]
          exact le_top)
      simp only [U,nonnegativeMulCut_mem,if_neg hq,inf_iSup_eq']
      apply iSup_le
      intro ab
      obtain ⟨p,hqp,hp⟩ := exists_between ab.property.2.2
      apply le_iSup_of_le (⟨p,hqp⟩ : {p : ℚ // q < p})
      rw [if_neg (not_lt_of_ge ((le_of_not_gt hq).trans hqp.le))]
      exact le_iSup_of_le ⟨ab.val,ab.property.1,ab.property.2.1,hp⟩ inf_le_right
  · apply cutSubset_of_checked (C := checkedCut 0) (le_top.trans (cutName_subset _))
    intro q
    change G ⊓ (rationalTag q ∈ᴮ checkedCut 0) ≤ rationalTag q ∈ᴮ nonnegativeMulCut C D
    simp only [checkedCut_mem,nonnegativeMulCut_mem]
    by_cases hq : q < 0
    · simp only [if_pos hq]
      exact le_top
    · simp only [if_neg hq,inf_bot_eq,bot_le]

/-- Product masses can be squeezed by checked bounds on the second
factor while the first factor remains a fully named internal mass. -/
theorem nonnegativeMulCut_squeeze_second {G : B} {C D : bSet B} {a b : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) (hC₀ : G ≤ checkedCut 0 ⊆ᴮ C)
    (hD₀ : G ≤ checkedCut a ⊆ᴮ D) (hD₁ : G ≤ D ⊆ᴮ checkedCut b) :
    (G ≤ scaleCut a C ⊆ᴮ nonnegativeMulCut C D) ∧
      (G ≤ nonnegativeMulCut C D ⊆ᴮ scaleCut b C) := by
  have hLo : G ≤ nonnegativeMulCut C (checkedCut a) ⊆ᴮ nonnegativeMulCut C D :=
    nonnegativeMulCut_mono bSet.subset_self hD₀
  exact ⟨bSet.bv_rw'' (ϕ := fun x => x ⊆ᴮ nonnegativeMulCut C D)
    (nonnegativeMulCut_checked_right a ha hC hC₀) hLo bSet.B_ext_subset_left,
    bSet.bv_rw'' (nonnegativeMulCut_checked_right b hb hC hC₀)
      (nonnegativeMulCut_mono bSet.subset_self hD₁) bSet.B_ext_subset_right⟩

#print axioms nonnegativeMulCut_checked_right
#print axioms nonnegativeMulCut_le_checked
#print axioms nonnegativeMulCut_unit
#print axioms nonnegativeMulCut_squeeze_second
end A4CH

