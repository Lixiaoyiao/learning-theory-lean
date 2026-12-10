import A4CHNamedReferenceGraph
import A4CHNamedCompletion

/-! Finite named probability operations determine every null patch. -/

open A4Borel A4CodedNull A4BooleanReal Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem NamedFiniteCutLaw.eq_of_agreesOff {Γ : B} {X σ P Q N : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ X σ μ) (hP : Γ ≤ P ∈ᴮ σ) (hQ : Γ ≤ Q ∈ᴮ σ) (hN : Γ ≤ N ∈ᴮ σ)
    (hZero : Γ ≤ μ N =ᴮ checkedCut 0) (hAgrees : Γ ≤ namedAgreesOff P Q N) :
    Γ ≤ μ P =ᴮ μ Q := by
  have step (P Q : bSet B) (hP : Γ ≤ P ∈ᴮ σ) (hQ : Γ ≤ Q ∈ᴮ σ)
      (hAgrees : Γ ≤ namedAgreesOff P Q N) : Γ ≤ μ P ⊆ᴮ μ Q := by
    let D := namedRelativeComplement P Q
    let H := namedEventIntersection P Q
    have hD := namedEventDifference_sigma hμ.sigma hP hQ
    have hH := namedEventIntersection_sigma hμ.sigma hP hQ
    have hSub : Γ ≤ D ⊆ᴮ N := by
      rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,← compl_compl (x ∈ᴮ N)]
      apply le_compl_iff_disjoint_right.mpr
      apply disjoint_iff_inf_le.mpr
      rw [show (x ∈ᴮ D) = (x ∈ᴮ P) ⊓ (x ∈ᴮ Q)ᶜ from namedRelativeComplement_mem ..]
      let Δ := (Γ ⊓ ((x ∈ᴮ P) ⊓ (x ∈ᴮ Q)ᶜ)) ⊓ (x ∈ᴮ N)ᶜ
      have hpq : Δ ≤ (x ∈ᴮ P) ⟹ (x ∈ᴮ Q) :=
        ((le_inf (inf_le_left.trans (inf_le_left.trans (hAgrees.trans (iInf_le _ x)))) inf_le_right).trans
          bv_imp_elim).trans biimp_mp
      have hq : Δ ≤ x ∈ᴮ Q := (le_inf hpq (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans bv_imp_elim
      exact (le_inf hq (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans_eq inf_compl_eq_bot
    have hD0 : Γ ≤ μ D =ᴮ checkedCut 0 := bSet.subset_ext
      (bSet.bv_rw'' hZero (hμ.mono hD hN hSub) bSet.B_ext_subset_right)
      ((le_inf le_rfl hD).trans (hμ.nonnegative _))
    have hHP : Γ ≤ H ⊆ᴮ P := by
      rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,namedEventIntersection_mem]
      exact inf_le_right.trans inf_le_left
    have hHQ : Γ ≤ H ⊆ᴮ Q := by
      rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,namedEventIntersection_mem]
      exact inf_le_right.trans inf_le_right
    have hGH : Γ ≤ namedRelativeComplement P H =ᴮ D := by
      apply namedSet_eq_of_pointwise_iff
      intro x
      rw [namedRelativeComplement_mem,namedRelativeComplement_mem,namedEventIntersection_mem,
        compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
    have hDis := namedEventDifference_disjoint Γ P H
    have hUnion := namedEventDifference_union_of_subset hHP
    have hD' := namedEventDifference_sigma hμ.sigma hP hH
    have hSplit : Γ ≤ addCut (μ (namedRelativeComplement P H)) (μ H) =ᴮ μ P :=
      bSet.bv_trans ((le_inf (le_inf le_rfl (le_inf hD' hH)) hDis).trans (hμ.disjointAdd _ _))
        ((le_inf le_rfl hUnion).trans (hμ.congr _ _))
    have hEq : Γ ≤ μ P =ᴮ μ H :=
      bSet.bv_trans (bSet.bv_symm hSplit) (bSet.bv_trans
        (addCut_congr (bSet.bv_trans ((le_inf le_rfl hGH).trans (hμ.congr _ _)) hD0) bSet.bv_refl)
        (addCut_zero_left ((le_inf le_rfl hH).trans (hμ.typed H))))
    have hHQ' : Γ ≤ μ H ⊆ᴮ μ Q := hμ.mono hH hQ hHQ
    exact bSet.bv_rw'' (bSet.bv_symm hEq) hHQ' (bSet.B_ext_subset_left (y := μ Q))
  apply bSet.subset_ext (step P Q hP hQ hAgrees)
  apply step Q P hQ hP
  apply le_iInf
  intro x
  rw [← deduction]
  have h := (le_inf (inf_le_left.trans (hAgrees.trans (iInf_le _ x))) inf_le_right).trans bv_imp_elim
  exact le_inf (h.trans biimp_mpr) (h.trans biimp_mp)

#print axioms NamedFiniteCutLaw.eq_of_agreesOff

/-- A named null exception to containment does not change measure order. -/
theorem NamedFiniteCutLaw.mono_ae {Γ : B} {X σ P Q N : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ X σ μ) (hP : Γ ≤ P ∈ᴮ σ) (hQ : Γ ≤ Q ∈ᴮ σ) (hN : Γ ≤ N ∈ᴮ σ)
    (hZero : Γ ≤ μ N =ᴮ checkedCut 0)
    (hMiss : Γ ≤ namedRelativeComplement P Q ⊆ᴮ N) :
    Γ ≤ μ P ⊆ᴮ μ Q := by
  let U := namedUnion₂ P Q
  have hU := namedUnion₂_sigma hμ.sigma hP hQ
  have hSub : Γ ≤ P ⊆ᴮ U := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedUnion₂_mem]
    exact inf_le_right.trans le_sup_left
  have hEq : Γ ≤ namedAgreesOff U Q N := by
    apply le_iInf
    intro x
    rw [← deduction,namedUnion₂_mem]
    apply le_inf
    · rw [← deduction,inf_sup_left]
      apply sup_le _ (inf_le_right : (Γ ⊓ (x ∈ᴮ N)ᶜ) ⊓ (x ∈ᴮ Q) ≤ x ∈ᴮ Q)
      let Δ := (Γ ⊓ (x ∈ᴮ N)ᶜ) ⊓ (x ∈ᴮ P)
      rw [← compl_compl (x ∈ᴮ Q),le_compl_iff_disjoint_right,disjoint_iff_inf_le]
      let Θ := Δ ⊓ (x ∈ᴮ Q)ᶜ
      have hD : Θ ≤ x ∈ᴮ namedRelativeComplement P Q := by
        rw [namedRelativeComplement_mem]
        exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
      have hNX : Θ ≤ x ∈ᴮ N := bSet.mem_of_mem_subset
        (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hMiss))) hD
      have hNNX : Θ ≤ (x ∈ᴮ N)ᶜ := inf_le_left.trans (inf_le_left.trans inf_le_right)
      have hh : Θ ≤ ⊥ := (le_inf hNX hNNX).trans_eq inf_compl_eq_bot
      simpa only [compl_compl] using hh
    · rw [← deduction]
      exact inf_le_right.trans le_sup_right
  have hEq' := hμ.eq_of_agreesOff hU hQ hN hZero hEq
  have hUP : Γ ≤ μ P ⊆ᴮ μ U := hμ.mono hP hU hSub
  exact bSet.bv_rw'' hEq' hUP bSet.B_ext_subset_right

#print axioms NamedFiniteCutLaw.mono_ae
end A4CH




