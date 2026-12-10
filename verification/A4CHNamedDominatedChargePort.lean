import A4CHNamedHahnCountableSlack

/-! A finite named charge dominated by an actual countably additive
reference law acquires countable additivity from that law. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem cut_le_checked_of_notmem {G : B} {M : bSet B} (d : ℚ)
    (hM : G ≤ M ∈ᴮ roundedCutCarrier B) :
    G ⊓ (rationalTag d ∈ᴮ M)ᶜ ≤ M ⊆ᴮ checkedCut d := by
  let D := G ⊓ (rationalTag d ∈ᴮ M)ᶜ
  apply cutSubset_of_checked (roundedCut_subset (inf_le_left.trans hM : D ≤ M ∈ᴮ roundedCutCarrier B))
  intro q
  rw [checkedCut_mem]
  by_cases hq : q < d
  · rw [if_pos hq]
    exact le_top
  rw [if_neg hq]
  have hAt : D ⊓ (rationalTag q ∈ᴮ M) ≤ rationalTag d ∈ᴮ M := by
    rcases (le_of_not_gt hq).eq_or_lt with he | hlt
    · rw [he]
      exact inf_le_right
    · exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (cut_down hM hlt)
  exact (le_inf hAt (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le

private theorem cut_mem_of_not_le_checked {G : B} {M : bSet B} (d : ℚ)
    (hM : G ≤ M ∈ᴮ roundedCutCarrier B) (h : G ≤ (M ⊆ᴮ checkedCut d)ᶜ) :
    G ≤ rationalTag d ∈ᴮ M := by
  rw [← compl_compl (rationalTag d ∈ᴮ M),le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  exact (le_inf (cut_le_checked_of_notmem d hM) (inf_le_left.trans h)).trans inf_compl_eq_bot.le

theorem namedChargeRemainder_sigma {D : B} {X σ : bSet B} (E : ℕ → bSet B) (n : ℕ)
    (hS : D ≤ sigmaFamilyValue X σ) (hE : ∀ n, D ≤ E n ∈ᴮ σ) :
    D ≤ namedChargeRemainder E n ∈ᴮ σ :=
  namedIndexedUnion_sigma _ hS (fun j => hE (n+j))

/-- Exact countable prefix additivity forces the reference law's tails
to become arbitrarily small on Boolean bands. -/
theorem NamedCountablyAdditiveCutCharge.tails_small {G D : B} {X σ : bSet B} {law : bSet B → bSet B}
    (hL : NamedCountablyAdditiveCutCharge G σ law) (hDG : D ≤ G)
    (hS : G ≤ sigmaFamilyValue X σ) (E : ℕ → bSet B)
    (hE : ∀ n, D ≤ E n ∈ᴮ σ)
    (hDisj : ∀ i j, i ≠ j → D ≤ namedDisjointValue (E i) (E j)) (δ : ℚ) (hδ : 0 < δ) :
    D ≤ ⨆ n : ℕ, law (namedChargeRemainder E n) ⊆ᴮ checkedCut δ := by
  rw [← compl_compl (⨆ n : ℕ, law (namedChargeRemainder E n) ⊆ᴮ checkedCut δ),
    le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  let R n := namedChargeRemainder E n
  let P n := namedChargePrefix E n
  let W := namedIndexedUnion E
  let A := D ⊓ (⨆ n : ℕ, law (R n) ⊆ᴮ checkedCut δ)ᶜ
  change A ≤ ⊥
  have hAD : A ≤ D := inf_le_left
  have hW : A ≤ W ∈ᴮ σ := hAD.trans (namedIndexedUnion_sigma E (hDG.trans hS) hE)
  have hP (n : ℕ) : A ≤ P n ∈ᴮ σ :=
    hAD.trans (namedChargePrefix_sigma E n (hDG.trans hS) hE)
  have hR (n : ℕ) : A ≤ R n ∈ᴮ σ :=
    hAD.trans (namedChargeRemainder_sigma E n (hDG.trans hS) hE)
  have hAG := hAD.trans hDG
  have hGt (n : ℕ) : A ≤ rationalTag δ ∈ᴮ law (R n) :=
    cut_mem_of_not_le_checked δ ((le_inf hAG (hR n)).trans (hL.typed (R n)))
      (inf_le_right.trans (compl_le_compl (le_iSup (fun n => law (R n) ⊆ᴮ checkedCut δ) n)))
  have hTotal : A ≤ law W =ᴮ countableCutSup (fun n => law (P n)) :=
    hAD.trans (hL.addCountable D E hDG hE hDisj)
  have hShift (q : ℚ) : A ⊓ (rationalTag q ∈ᴮ law W) ≤ rationalTag (q+δ/2) ∈ᴮ law W := by
    have hLower := bSet.mem_congr bSet.bv_refl (inf_le_left.trans hTotal)
      (inf_le_right : A ⊓ (rationalTag q ∈ᴮ law W) ≤ rationalTag q ∈ᴮ law W)
    rw [countableCutSup_mem] at hLower
    refine (le_inf inf_le_left hLower).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro n
    have hs : A ≤ addCut (law (P n)) (law (R n)) =ᴮ law W :=
      hL.toNamedBoundedCutCharge.add_of_union hAG (hP n) (hR n)
        (hAD.trans (namedChargePrefix_remainder_disjoint E n hDisj))
        (le_top.trans (namedChargePrefix_remainder_union E n))
    have hx : A ⊓ (rationalTag q ∈ᴮ law (P n)) ≤
        rationalTag (q+δ/2) ∈ᴮ addCut (law (P n)) (law (R n)) := by
      rw [addCut_mem]
      exact le_iSup_of_le ⟨(q,δ),by dsimp; linarith⟩ (le_inf inf_le_right (inf_le_left.trans (hGt n)))
    exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans hs) hx
  have hByNat (k : ℕ) : A ≤ rationalTag (-1+(k:ℚ)*(δ/2)) ∈ᴮ law W := by
    induction k with
    | zero =>
      exact bSet.mem_of_mem_subset ((le_inf hAG hW).trans (hL.nonnegative W)) (by rw [checkedCut_mem]; norm_num)
    | succ k ih =>
      have hx := (le_inf le_rfl ih).trans (hShift (-1+(k:ℚ)*(δ/2)))
      have he : -1 + ((k+1 : ℕ) : ℚ)*(δ/2) = -1+(k:ℚ)*(δ/2)+δ/2 := by
        push_cast
        ring
      rwa [he]
  obtain ⟨k,hk⟩ := exists_nat_gt ((4:ℚ)/δ)
  have hNo : 1 ≤ -1+(k:ℚ)*(δ/2) := by linarith [(div_lt_iff₀ hδ).mp hk]
  have hImpossible := bSet.mem_of_mem_subset ((le_inf hAG hW).trans (hL.bounded W)) (hByNat k)
  simpa only [checkedCut_mem,if_neg (not_lt_of_ge hNo)] using hImpossible

/-- A bounded finitely additive model charge dominated by a
countably additive reference probability is itself countably additive. -/
theorem NamedBoundedCutCharge.countablyAdditive_of_dominated {G : B} {X σ : bSet B}
    {charge law : bSet B → bSet B}
    (hC : NamedBoundedCutCharge G σ charge) (hL : NamedCountablyAdditiveCutCharge G σ law)
    (hS : G ≤ sigmaFamilyValue X σ)
    (hDom : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ charge U ⊆ᴮ law U) :
    NamedCountablyAdditiveCutCharge G σ charge := by
  have hEmpty : G ≤ (∅ : bSet B) ∈ᴮ σ :=
    hS.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  refine ⟨hC,?_,?_,?_⟩
  · have hUp : G ≤ charge (∅ : bSet B) ⊆ᴮ law (∅ : bSet B) :=
      (le_inf le_rfl hEmpty).trans (hDom _)
    exact bSet.subset_ext (bSet.bv_rw'' hL.zero hUp bSet.B_ext_subset_right)
      ((le_inf le_rfl hEmpty).trans (hC.nonnegative _))
  · intro U V
    let D := G ⊓ ((U ∈ᴮ σ) ⊓ (V ∈ᴮ σ)) ⊓ (U ⊆ᴮ V)
    have hDG : D ≤ G := inf_le_left.trans inf_le_left
    have hDU : D ≤ U ∈ᴮ σ := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hDV : D ≤ V ∈ᴮ σ := inf_le_left.trans (inf_le_right.trans inf_le_right)
    let Z := namedRelativeComplement V U
    have hDZ : D ≤ Z ∈ᴮ σ := namedEventDifference_sigma (hDG.trans hS) hDV hDU
    have hEq : D ≤ addCut (charge Z) (charge U) =ᴮ charge V :=
      hC.add_of_union hDG hDZ hDU (namedEventDifference_disjoint D V U)
        (namedEventDifference_union_of_subset inf_le_right)
    have hUp := le_addCut_of_nonnegative ((le_inf hDG hDU).trans (hC.typed U))
      ((le_inf hDG hDZ).trans (hC.nonnegative Z))
    exact bSet.bv_rw'' (bSet.bv_trans (le_top.trans (addCut_comm _ _)) hEq) hUp bSet.B_ext_subset_right
  · intro D E hDG hE hDisj
    exact namedCharge_countable_additive_of_law_tails D σ charge law E hDisj (namedIndexedUnion_sigma E (hDG.trans hS) hE)
      (fun n => namedChargePrefix_sigma E n (hDG.trans hS) hE)
      (fun n => namedChargeRemainder_sigma E n (hDG.trans hS) hE)
      (fun U => (inf_le_inf_right _ hDG).trans (hC.typed U))
      (fun U => (inf_le_inf_right _ hDG).trans (hC.nonnegative U))
      (fun U => (inf_le_inf_right _ hDG).trans (hDom U))
      (fun U V => (inf_le_inf_right _ hDG).trans (hC.ext U V))
      (fun U V => (inf_le_inf_right _ (inf_le_inf_right _ hDG)).trans (hC.add U V))
      (hL.tails_small hDG hS E hE hDisj)

#print axioms NamedCountablyAdditiveCutCharge.tails_small
#print axioms NamedBoundedCutCharge.countablyAdditive_of_dominated
end A4CH

