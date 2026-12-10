import A4CHNamedMajorityRisk

/-! Convert the named majority failure bound to a lower cut on the
actual joint mass of the high-score set. -/

open Lattice A4Borel A4BooleanReal
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem successCut_of_failureUpper {Γ : B} {P F : bSet B} {q : ℚ}
    (hP : Γ ≤ P ∈ᴮ roundedCutCarrier B)
    (hSum : Γ ≤ addCut F P =ᴮ checkedCut 1) (hFail : Γ ≤ F ⊆ᴮ checkedCut q) :
    Γ ≤ checkedCut (1-q) ⊆ᴮ P := by
  apply cutSubset_of_checked (le_top.trans (cutName_subset _))
  intro r
  change Γ ⊓ (rationalTag r ∈ᴮ checkedCut (1-q)) ≤ rationalTag r ∈ᴮ P
  rw [checkedCut_mem]
  by_cases hr : r < 1-q
  · rw [if_pos hr,inf_top_eq]
    have hIn : Γ ≤ rationalTag (q+r) ∈ᴮ addCut F P :=
      bSet.mem_congr bSet.bv_refl (bSet.bv_symm hSum)
        (by rw [checkedCut_mem,if_pos (show q+r<1 by linarith)]; exact le_top)
    refine (le_inf le_rfl hIn).trans ?_
    rw [addCut_mem,inf_iSup_eq']
    apply iSup_le
    intro ab
    obtain ⟨⟨a,b⟩,hab⟩ := ab
    let Δ := Γ ⊓ ((rationalTag a ∈ᴮ F) ⊓ (rationalTag b ∈ᴮ P))
    have ha : Δ ≤ rationalTag a ∈ᴮ checkedCut q := bSet.mem_of_mem_subset
      (inf_le_left.trans hFail) (inf_le_right.trans inf_le_left)
    by_cases h : a < q
    · have hb : r < b := by change q+r < a+b at hab; linarith
      exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (cut_down hP hb)
    · rw [checkedCut_mem,if_neg h] at ha
      exact ha.trans bot_le
  · rw [if_neg hr,inf_bot_eq]
    exact bot_le

/-- Sufficient total coherent charge gives a lower bound on the joint
measure of its actual strict-majority support. -/
theorem namedMajorityHigh_massLower {Γ : B} {X σ H : bSet B}
    {μ ν : bSet B → bSet B} (c : ℚ)
    (hμ : NamedFiniteCutLaw Γ X σ μ) (hν : NamedFiniteCutLaw Γ X σ ν)
    (hH : Γ ≤ H ∈ᴮ σ) (hOne : Γ ≤ μ X =ᴮ checkedCut 1)
    (hCharge : Γ ≤ checkedCut c ⊆ᴮ ν X)
    (hHalf : Γ ≤ ν (namedRelativeComplement X H) ⊆ᴮ scaleCut (1/2) (μ (namedRelativeComplement X H)))
    (hDom : Γ ≤ ν H ⊆ᴮ μ H) :
    Γ ≤ checkedCut (1-2*(1-c)) ⊆ᴮ μ H := by
  let Low := namedRelativeComplement X H
  have hLow := namedRelativeComplement_sigma hμ.sigma hH
  have hHS := sigmaEvent_subset hμ.sigma hH
  have hUnion := namedEventDifference_union_of_subset hHS
  have hSum : Γ ≤ addCut (μ Low) (μ H) =ᴮ checkedCut 1 := bSet.bv_trans
    ((le_inf (le_inf le_rfl (le_inf hLow hH)) (namedEventDifference_disjoint Γ X H)).trans
      (hμ.disjointAdd Low H))
    (bSet.bv_trans ((le_inf le_rfl hUnion).trans (hμ.congr _ _)) hOne)
  have hEmp : Γ ≤ (∅ : bSet B) ∈ᴮ σ := hμ.sigma.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hMiss : Γ ≤ namedRelativeComplement H H ⊆ᴮ (∅ : bSet B) := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedRelativeComplement_mem,inf_compl_eq_bot,inf_bot_eq]
    exact bot_le
  exact successCut_of_failureUpper ((le_inf le_rfl hH).trans (hμ.typed _)) hSum
    (namedMajorityFailure_cutBound c hμ hν hH hH hEmp hOne hμ.empty hMiss hCharge hHalf hDom)

#print axioms successCut_of_failureUpper
#print axioms namedMajorityHigh_massLower

end A4CH


