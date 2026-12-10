import A4CHNamedProbabilityGraphRepresentation
import A4CHNamedMeasureContinuity
import A4CHNamedHahnScale

/-! The actual normalized probability graph concentrated at one named
point, on any named sigma family containing that point in its carrier. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedDiracCutMass (x U : bSet B) : bSet B :=
  cutName (fun q => if q < 0 then ⊤ else if q < 1 then x ∈ᴮ U else ⊥)

theorem namedDiracCutMass_mem (x U : bSet B) (q : ℚ) :
    (rationalTag q ∈ᴮ namedDiracCutMass x U) = if q < 0 then ⊤ else if q < 1 then x ∈ᴮ U else ⊥ :=
  cutName_mem _ _

theorem namedDiracCutMass_true {D : B} {x U : bSet B} (h : D ≤ x ∈ᴮ U) :
    D ≤ namedDiracCutMass x U =ᴮ checkedCut 1 := by
  apply namedCut_eq_of_checked_mem (C := namedDiracCutMass x U) (D := checkedCut 1)
    (le_top.trans (cutName_subset _)) (le_top.trans (cutName_subset _))
  intro q
  rw [namedDiracCutMass_mem,checkedCut_mem]
  by_cases hn : q < 0
  · rw [if_pos hn,if_pos (hn.trans zero_lt_one)]
  · rw [if_neg hn]
    split
    · rw [inf_eq_left.mpr h,inf_top_eq]
    · rfl

theorem namedDiracCutMass_false {D : B} {x U : bSet B} (h : D ≤ (x ∈ᴮ U)ᶜ) :
    D ≤ namedDiracCutMass x U =ᴮ checkedCut 0 := by
  apply namedCut_eq_of_checked_mem (C := namedDiracCutMass x U) (D := checkedCut 0)
    (le_top.trans (cutName_subset _)) (le_top.trans (cutName_subset _))
  intro q
  rw [namedDiracCutMass_mem,checkedCut_mem]
  by_cases hn : q < 0
  · rw [if_pos hn,if_pos hn]
  · rw [if_neg hn,if_neg hn]
    split
    · rw [inf_bot_eq]
      exact bot_unique ((le_inf inf_le_right (inf_le_left.trans h)).trans inf_compl_eq_bot.le)
    · rfl

theorem namedDiracCutMass_typed (x U : bSet B) :
    (⊤ : B) ≤ namedDiracCutMass x U ∈ᴮ roundedCutCarrier B := by
  rw [← sup_compl_eq_top (x := x ∈ᴮ U)]
  exact sup_le (bSet.mem_congr (bSet.bv_symm (namedDiracCutMass_true le_rfl)) bSet.bv_refl
      (le_top.trans (checkedCut_typed 1)))
    (bSet.mem_congr (bSet.bv_symm (namedDiracCutMass_false le_rfl)) bSet.bv_refl
      (le_top.trans (checkedCut_typed 0)))

theorem namedDiracCutMass_unit (x U : bSet B) :
    (⊤ : B) ≤ (checkedCut 0 ⊆ᴮ namedDiracCutMass x U) ⊓ (namedDiracCutMass x U ⊆ᴮ checkedCut 1) := by
  rw [← sup_compl_eq_top (x := x ∈ᴮ U)]
  apply sup_le
  · have h := namedDiracCutMass_true (x := x) (U := U) le_rfl
    exact le_inf (bSet.bv_rw'' (bSet.bv_symm h) (le_top.trans (namedCheckedCut_mono 0 1 zero_le_one))
      bSet.B_ext_subset_right) (bSet.bv_rw'' (ϕ := fun C => C ⊆ᴮ checkedCut 1) (bSet.bv_symm h) bSet.subset_self bSet.B_ext_subset_left)
  · have h := namedDiracCutMass_false (x := x) (U := U) le_rfl
    exact le_inf (bSet.bv_rw'' (bSet.bv_symm h) bSet.subset_self bSet.B_ext_subset_right)
      (bSet.bv_rw'' (bSet.bv_symm h) (le_top.trans (namedCheckedCut_mono 0 1 zero_le_one)) bSet.B_ext_subset_left)

theorem namedDiracCutMass_congr {D : B} (x : bSet B) {U V : bSet B} (h : D ≤ U =ᴮ V) :
    D ≤ namedDiracCutMass x U =ᴮ namedDiracCutMass x V := by
  apply namedCut_eq_of_checked_mem (C := namedDiracCutMass x U) (D := namedDiracCutMass x V)
    (le_top.trans (cutName_subset _)) (le_top.trans (cutName_subset _))
  intro q
  rw [namedDiracCutMass_mem,namedDiracCutMass_mem]
  by_cases hq : q < 0
  · rw [if_pos hq,if_pos hq]
  · simp only [if_neg hq]
    split
    · exact le_antisymm (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) inf_le_right))
        (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans h)) inf_le_right))
    · rfl

set_option maxHeartbeats 900000 in
theorem namedDiracCutMass_disjointAdd {D : B} (x U V : bSet B) (hD : D ≤ namedDisjointValue U V) :
    D ≤ addCut (namedDiracCutMass x U) (namedDiracCutMass x V) =ᴮ namedDiracCutMass x (namedUnion₂ U V) := by
  let u := x ∈ᴮ U
  let v := x ∈ᴮ V
  have hSplit : D = (D ⊓ u) ⊔ (D ⊓ uᶜ ⊓ v) ⊔ (D ⊓ uᶜ ⊓ vᶜ) := by
    rw [sup_assoc,← inf_sup_left,sup_compl_eq_top,inf_top_eq,← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  have huv : D ⊓ u ≤ vᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    exact (le_inf (inf_le_left.trans (inf_le_left.trans (hD.trans (iInf_le _ x))))
      (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).trans bv_imp_elim
  rw [hSplit]
  apply sup_le
  · apply sup_le
    · have h := addCut_congr (namedDiracCutMass_true (x := x) (U := U) inf_le_right)
        (namedDiracCutMass_false (x := x) (U := V) huv)
      exact bSet.bv_trans h (bSet.bv_trans
        (le_top.trans ((addCut_checked (B := B) 1 0).trans_eq (by rw [add_zero])))
        (bSet.bv_symm (namedDiracCutMass_true (x := x) (U := namedUnion₂ U V)
          (by rw [namedUnion₂_mem]; exact inf_le_right.trans le_sup_left))))
    · have h := addCut_congr (Γ := D ⊓ uᶜ ⊓ v) (namedDiracCutMass_false (x := x) (U := U) (inf_le_left.trans inf_le_right))
        (namedDiracCutMass_true (x := x) (U := V) inf_le_right)
      exact bSet.bv_trans h (bSet.bv_trans
        (le_top.trans ((addCut_checked (B := B) 0 1).trans_eq (by rw [zero_add])))
        (bSet.bv_symm (namedDiracCutMass_true (x := x) (U := namedUnion₂ U V)
          (by rw [namedUnion₂_mem]; exact inf_le_right.trans le_sup_right))))
  · have h := addCut_congr (Γ := D ⊓ uᶜ ⊓ vᶜ) (namedDiracCutMass_false (x := x) (U := U) (inf_le_left.trans inf_le_right))
      (namedDiracCutMass_false (x := x) (U := V) inf_le_right)
    exact bSet.bv_trans h (bSet.bv_trans
      (le_top.trans ((addCut_checked (B := B) 0 0).trans_eq (by rw [zero_add])))
      (bSet.bv_symm (namedDiracCutMass_false (x := x) (U := namedUnion₂ U V)
        (by rw [namedUnion₂_mem,compl_sup]; exact le_inf (inf_le_left.trans inf_le_right) inf_le_right))))

theorem namedDiracCutMass_finite {G : B} {Z σ : bSet B}
    (hσ : G ≤ sigmaFamilyValue Z σ) (x : bSet B) :
    NamedFiniteCutLaw G Z σ (namedDiracCutMass x) := by
  refine ⟨hσ,fun U => le_top.trans (namedDiracCutMass_typed x U),
    fun U => le_top.trans ((namedDiracCutMass_unit x U).trans inf_le_left),
    fun U => le_top.trans ((namedDiracCutMass_unit x U).trans inf_le_right),
    fun U V => namedDiracCutMass_congr x inf_le_right, ?_, fun U V => namedDiracCutMass_disjointAdd x U V inf_le_right⟩
  exact namedDiracCutMass_false (x := x) (U := ∅)
    (le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr (bSet.bot_of_mem_empty inf_le_right)))

set_option maxHeartbeats 900000 in
theorem namedDiracCutMass_countable {G : B} {Z σ : bSet B}
    (hσ : G ≤ sigmaFamilyValue Z σ) (x : bSet B) :
    NamedCountablyAdditiveCutCharge G σ (namedDiracCutMass x) := by
  apply (namedDiracCutMass_finite hσ x).toNamedCountablyAdditiveCutCharge
  intro D E _ _ _
  apply namedCut_eq_of_checked_mem (C := namedDiracCutMass x (namedIndexedUnion E))
    (D := countableCutSup (fun n => namedDiracCutMass x (namedChargePrefix E n)))
    (le_top.trans (cutName_subset _)) (le_top.trans (cutName_subset _))
  intro q
  simp only [countableCutSup_mem,namedDiracCutMass_mem]
  by_cases hq : q < 0
  · simp only [if_pos hq,iSup_const]
  · simp only [if_neg hq]
    by_cases hr : q < 1
    · simp only [if_pos hr,namedIndexedUnion_mem,namedChargePrefix_mem]
      apply congrArg (D ⊓ ·)
      exact le_antisymm (iSup_le (fun i => le_iSup_of_le (i+1)
        (le_iSup (fun j : Fin (i+1) => x ∈ᴮ E j.val) ⟨i,Nat.lt_succ_self i⟩)))
        (iSup_le fun n => iSup_le fun i => le_iSup (fun k => x ∈ᴮ E k) i.val)
    · simp only [if_neg hr,iSup_const]

theorem namedDiracProbability_exists {G : B} {Z σ : bSet B}
    (hσ : G ≤ sigmaFamilyValue Z σ) (x : bSet B) (hx : G ≤ x ∈ᴮ Z) :
    ∃ graph nulls : bSet B, ∃ law : NamedProbabilityCutReading G Z σ graph nulls,
      (∀ U, law.mass U = namedDiracCutMass x U) ∧ NamedProbabilityCutGraph G Z σ graph nulls := by
  let μ := namedDiracCutMass x
  have hf := namedDiracCutMass_finite hσ x
  have hc := namedDiracCutMass_countable hσ x
  have h1 := namedDiracCutMass_true hx
  let graph := namedProbabilityGraphOfMass G σ μ
  let nulls := namedProbabilityZeroFamily σ graph
  have hg := namedProbabilityGraphOfMass_is_probability hf hc h1
  -- Use the very same evaluator, rather than selecting a second graph reading.
  refine ⟨graph,nulls,⟨μ,hf,hc,?_,h1,?_⟩,fun _ => rfl,hg⟩
  · exact namedProbabilityGraphOfMass_lookup hf
  · intro U
    exact (le_inf inf_le_left (namedProbabilityGraphOfMass_lookup hf U)).trans (hg.null_iff U (μ U))

#print axioms namedDiracProbability_exists

end A4CH
