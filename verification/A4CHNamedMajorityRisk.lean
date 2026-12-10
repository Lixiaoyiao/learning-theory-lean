import A4CHNamedFailureMassBound
import A4CHNamedCutAlgebra
import A4CHNamedFiniteCutLaw
import A4CHNamedHahnEventOps

/-! The two-times majority bound for named choices. Actual measurable
success may exceed the high-score event and may differ on a null set. -/

open Lattice A4Borel A4BooleanReal
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem NamedFiniteCutLaw.mono {Γ : B} {X S A C : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ X S μ) (hA : Γ ≤ A ∈ᴮ S) (hC : Γ ≤ C ∈ᴮ S)
    (hSub : Γ ≤ A ⊆ᴮ C) : Γ ≤ μ A ⊆ᴮ μ C := by
  let D := namedRelativeComplement C A
  have hD := namedEventDifference_sigma hμ.sigma hC hA
  have hAdd : Γ ≤ addCut (μ D) (μ A) =ᴮ μ C := bSet.bv_trans
    ((le_inf (le_inf le_rfl (le_inf hD hA)) (namedEventDifference_disjoint Γ C A)).trans (hμ.disjointAdd D A))
    ((le_inf le_rfl (namedEventDifference_union_of_subset hSub)).trans (hμ.congr _ _))
  have hPos := le_addCut_of_nonnegative ((le_inf le_rfl hA).trans (hμ.typed A))
    ((le_inf le_rfl hD).trans (hμ.nonnegative D))
  exact bSet.bv_rw'' (bSet.bv_trans (le_top.trans (addCut_comm (μ A) (μ D))) hAdd) hPos bSet.B_ext_subset_right

/-- For an actual success event which misses the strict-majority set only
inside a null event, its named failure probability is at most twice
the defect in total coherent charge. -/
theorem namedMajorityFailure_cutBound {Γ : B} {X S H P E : bSet B}
    {μ ν : bSet B → bSet B} (c : ℚ)
    (hμ : NamedFiniteCutLaw Γ X S μ) (hν : NamedFiniteCutLaw Γ X S ν)
    (hH : Γ ≤ H ∈ᴮ S) (hP : Γ ≤ P ∈ᴮ S) (hE : Γ ≤ E ∈ᴮ S)
    (hOne : Γ ≤ μ X =ᴮ checkedCut 1)
    (hNull : Γ ≤ μ E =ᴮ checkedCut 0)
    (hMiss : Γ ≤ namedRelativeComplement H P ⊆ᴮ E)
    (hCharge : Γ ≤ checkedCut c ⊆ᴮ ν X)
    (hHalf : Γ ≤ ν (namedRelativeComplement X H) ⊆ᴮ scaleCut (1/2) (μ (namedRelativeComplement X H)))
    (hDom : Γ ≤ ν H ⊆ᴮ μ H) :
    Γ ≤ μ (namedRelativeComplement X P) ⊆ᴮ checkedCut (2*(1-c)) := by
  let D := namedRelativeComplement H P
  let Good := H
  let Low := namedRelativeComplement X H
  let Fail := namedRelativeComplement X P
  let All := namedUnion₂ Low D
  have hD : Γ ≤ D ∈ᴮ S := namedEventDifference_sigma hμ.sigma hH hP
  have hLow : Γ ≤ Low ∈ᴮ S := namedRelativeComplement_sigma hμ.sigma hH
  have hFail : Γ ≤ Fail ∈ᴮ S := namedRelativeComplement_sigma hμ.sigma hP
  have hAll : Γ ≤ All ∈ᴮ S := namedUnion₂_sigma hμ.sigma hLow hD
  have hD0 : Γ ≤ μ D =ᴮ checkedCut 0 := by
    apply bSet.subset_ext
    · exact bSet.bv_rw'' hNull (hμ.mono hD hE hMiss) bSet.B_ext_subset_right
    · exact (le_inf le_rfl hD).trans (hμ.nonnegative D)
  have hLD : Γ ≤ namedDisjointValue Low D := by
    apply le_iInf
    intro x
    rw [← deduction,namedRelativeComplement_mem,namedRelativeComplement_mem]
    exact (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
      (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans_eq inf_compl_eq_bot
  have hAllLow : Γ ≤ μ All =ᴮ μ Low := by
    have hAdd := (le_inf (le_inf le_rfl (le_inf hLow hD)) hLD).trans (hμ.disjointAdd Low D)
    exact bSet.bv_trans (bSet.bv_symm hAdd) (bSet.bv_trans (addCut_congr bSet.bv_refl hD0)
      (addCut_zero_right ((le_inf le_rfl hLow).trans (hμ.typed Low))))
  have hFailSub : Γ ≤ Fail ⊆ᴮ All := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedUnion₂_mem,namedRelativeComplement_mem,namedRelativeComplement_mem,namedRelativeComplement_mem]
    let Δ := Γ ⊓ ((x ∈ᴮ X) ⊓ (x ∈ᴮ P)ᶜ)
    let e := x ∈ᴮ H
    have he : Δ = (Δ ⊓ e) ⊔ (Δ ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
    change Δ ≤ _
    rw [he]
    exact sup_le ((le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans le_sup_right)
      ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left)) inf_le_right).trans le_sup_left)
  have hFailLow : Γ ≤ μ Fail ⊆ᴮ μ Low :=
    bSet.bv_rw'' hAllLow (hμ.mono hFail hAll hFailSub) bSet.B_ext_subset_right
  have hGoodSub : Γ ≤ Good ⊆ᴮ X := sigmaEvent_subset hμ.sigma hH
  have hSplit := namedEventDifference_union_of_subset hGoodSub
  have hDisj := namedEventDifference_disjoint Γ X H
  have hAddμ : Γ ≤ addCut (μ Low) (μ Good) =ᴮ checkedCut 1 :=
    bSet.bv_trans ((le_inf (le_inf le_rfl (le_inf hLow hH)) hDisj).trans (hμ.disjointAdd Low Good))
      (bSet.bv_trans ((le_inf le_rfl hSplit).trans (hμ.congr _ _)) hOne)
  have hAddν : Γ ≤ addCut (ν Low) (ν Good) =ᴮ ν X :=
    bSet.bv_trans ((le_inf (le_inf le_rfl (le_inf hLow hH)) hDisj).trans (hν.disjointAdd Low Good))
      ((le_inf le_rfl hSplit).trans (hν.congr _ _))
  have hBound := namedFailureMass_le_checked_of_dominated_charge (θ := 1/2) (c := c)
    (by norm_num) (by norm_num) ((le_inf le_rfl hLow).trans (hμ.typed Low))
    hAddμ hAddν hHalf hDom hCharge
  have he : (1-c)/(1-(1/2 : ℚ)) = 2*(1-c) := by ring
  exact bSet.subset_trans' hFailLow (by simpa only [he] using hBound)

#print axioms namedMajorityFailure_cutBound

end A4CH

