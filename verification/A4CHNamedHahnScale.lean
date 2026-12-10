import A4CHNamedHahnCountableSlack

/-! Positive checked scaling of actual named bounded/countably additive
charges, including preservation of their exact countable cut sums. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedScaleCut_mono {G : B} {C D : bSet B} (a : ℚ) (ha : 0 < a)
    (h : G ≤ C ⊆ᴮ D) :
    G ≤ scaleCut a C ⊆ᴮ scaleCut a D := by
  have hs : G ≤ scaleCut a C ⊆ᴮ modelRationalNameCarrier B := by
    rw [scaleCut,if_pos ha]
    exact le_top.trans (cutName_subset _)
  apply cutSubset_of_checked hs
  intro q
  rw [scaleCut_mem ha,scaleCut_mem ha]
  exact bSet.mem_of_mem_subset (inf_le_left.trans h) inf_le_right

theorem namedCheckedCut_mono (a b : ℚ) (hab : a ≤ b) : (⊤ : B) ≤ checkedCut a ⊆ᴮ checkedCut b := by
  apply cutSubset_of_checked (C := checkedCut a) (cutName_subset _)
  intro q
  rw [checkedCut_mem,checkedCut_mem]
  by_cases hq : q < a
  · rw [if_pos hq,if_pos (hq.trans_le hab)]
    exact le_top
  · rw [if_neg hq,inf_bot_eq]
    exact bot_le

theorem scaleCut_countableCutSup (a : ℚ) (ha : 0 < a) (C : ℕ → bSet B) :
    (⊤ : B) ≤ scaleCut a (countableCutSup C) =ᴮ countableCutSup (fun n => scaleCut a (C n)) := by
  have hs : (⊤ : B) ≤ scaleCut a (countableCutSup C) ⊆ᴮ modelRationalNameCarrier B := by
    rw [scaleCut,if_pos ha]
    exact cutName_subset _
  apply namedCut_eq_of_checked_mem (C := scaleCut a (countableCutSup C))
    (D := countableCutSup fun n => scaleCut a (C n)) hs (cutName_subset _)
  intro q
  rw [scaleCut_mem ha,countableCutSup_mem,countableCutSup_mem]
  simp only [scaleCut_mem ha]

/-- Scaling a bounded named measure by a factor in (0,1] preserves all
its measure operations on the same named sigma algebra. -/
theorem NamedCountablyAdditiveCutCharge.scale {G : B} {σ : bSet B} {C : bSet B → bSet B}
    (h : NamedCountablyAdditiveCutCharge G σ C) (a : ℚ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    NamedCountablyAdditiveCutCharge G σ (fun U => scaleCut a (C U)) := by
  have hChecked (r : ℚ) : (⊤ : B) ≤ scaleCut a (checkedCut r) =ᴮ checkedCut (a*r) :=
    scaleCut_checked a r ha.le
  have hZero : (⊤ : B) ≤ scaleCut a (checkedCut 0) =ᴮ checkedCut 0 := by
    simpa only [mul_zero] using hChecked 0
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro U
    exact scaleCut_typed a (h.typed U)
  · intro U
    have hUp : G ⊓ (U ∈ᴮ σ) ≤ scaleCut a (checkedCut 0) ⊆ᴮ scaleCut a (C U) :=
      namedScaleCut_mono a ha (h.nonnegative U)
    exact bSet.bv_rw'' (ϕ := fun L => L ⊆ᴮ scaleCut a (C U)) (le_top.trans hZero) hUp
      bSet.B_ext_subset_left
  · intro U
    have hEq : (⊤ : B) ≤ scaleCut a (checkedCut 1) =ᴮ checkedCut a := by
      simpa only [mul_one] using hChecked 1
    have hUp : G ⊓ (U ∈ᴮ σ) ≤ scaleCut a (C U) ⊆ᴮ checkedCut a :=
      bSet.bv_rw'' (le_top.trans hEq) (namedScaleCut_mono a ha (h.bounded U)) bSet.B_ext_subset_right
    exact (le_inf hUp (le_top.trans (namedCheckedCut_mono a 1 ha₁))).trans bSet.subset_trans
  · intro U V
    exact scaleCut_congr a (h.ext U V)
  · intro U V
    exact bSet.bv_trans (bSet.bv_symm (le_top.trans (scaleCut_add_positive a ha _ _)))
      (scaleCut_congr a (h.add U V))
  · exact bSet.bv_trans (scaleCut_congr a h.zero) (le_top.trans hZero)
  · intro U V
    exact namedScaleCut_mono a ha (h.monotone U V)
  · intro D E hDG hE hDisj
    exact bSet.bv_trans (scaleCut_congr a (h.addCountable D E hDG hE hDisj))
      (le_top.trans (scaleCut_countableCutSup a ha _))

#print axioms NamedCountablyAdditiveCutCharge.scale
end A4CH

