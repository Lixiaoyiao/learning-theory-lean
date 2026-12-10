import A4CHNamedScoreRefinement
import A4CHNamedMajorityRisk

/-! A pointwise comparison of named test-first scores integrates as a
comparison of their finite lower and upper training sums. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {Γ : B} {S σ : bSet B}
variable {I J : Type} [Fintype I] [Fintype J]

set_option maxHeartbeats 2000000 in
/-- On the common mesh, a piece whose lower score exceeds its upper
Bayes score can occur only in the named null exception. -/
theorem weightedScoreGrid_lower_le_upper
    (f : I ⊕ J → NamedUnitTrainingScore Γ S σ) (w : I → ℚ) (v : J → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    {μ : bSet B → bSet B} (hμ : NamedFiniteCutLaw Γ S σ μ) (N : bSet B)
    (hN : Γ ≤ N ∈ᴮ σ) (hZero : Γ ≤ μ N =ᴮ checkedCut 0)
    (hPoint : ∀ s, (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ N)ᶜ ≤
      finiteWeightedCut w (fun i => (f (.inl i)).value s) ⊆ᴮ finiteWeightedCut v (fun j => (f (.inr j)).value s))
    (m : ℕ) (hm : 0 < m) :
    Γ ≤ finiteWeightedCut w (fun i => namedScoreGridSum (f (.inl i)) μ m (fun j => cutMeshValue m j.val)) ⊆ᴮ
      finiteWeightedCut v (fun i => namedScoreGridSum (f (.inr i)) μ m (fun j => cutMeshValue m (j.val+1))) := by
  let K := (I ⊕ J) → Fin (m+1)
  letI : Fintype K := @Pi.instFintype (I ⊕ J) (fun _ => Fin (m+1)) bSet.decidable_eq_𝔹 inferInstance inferInstance
  let A (k : K) := commonScoreCell f m k
  let M (k : K) := μ (A k)
  let C (i : I) (k : K) := cutMeshValue m (k (.inl i)).val
  let D (j : J) (k : K) := cutMeshValue m ((k (.inr j)).val+1)
  have hA (k : K) : Γ ≤ A k ∈ᴮ σ := commonScoreCell_measurable f hμ.sigma m k
  have hC (i : I) (k : K) : 0 ≤ C i k := (cutMeshValue_bounds m (k (.inl i)) hm).1
  have hD (j : J) (k : K) : 0 ≤ D j k := by unfold D cutMeshValue; positivity
  have hEach (k : K) : (∑ i, w i * C i k) ≤ (∑ j, v j * D j k) ∨ Γ ≤ M k =ᴮ checkedCut 0 := by
    by_cases h : (∑ i, w i * C i k) ≤ (∑ j, v j * D j k)
    · exact Or.inl h
    · apply Or.inr
      have hSub : Γ ≤ A k ⊆ᴮ N := by
        rw [bSet.subset_unfold']
        apply le_iInf
        intro s
        rw [← deduction,← compl_compl (s ∈ᴮ N)]
        apply le_compl_iff_disjoint_right.mpr
        apply disjoint_iff_inf_le.mpr
        let Ξ := (Γ ⊓ (s ∈ᴮ A k)) ⊓ (s ∈ᴮ N)ᶜ
        have hΓ : Ξ ≤ Γ := inf_le_left.trans inf_le_left
        have hMem : Ξ ≤ (s ∈ᴮ S) ⊓ ⨅ t, s ∈ᴮ (f t).meshCell m (k t).val :=
          (inf_le_left.trans (inf_le_right : Γ ⊓ (s ∈ᴮ A k) ≤ s ∈ᴮ A k)).trans_eq (commonScoreCell_mem f m k s)
        have hS : Ξ ≤ s ∈ᴮ S := hMem.trans inf_le_left
        have hAt (t : I ⊕ J) : Ξ ≤ (checkedCut (cutMeshValue m (k t).val) ⊆ᴮ (f t).value s) ⊓
            (checkedCut (cutMeshValue m ((k t).val+1)) ⊆ᴮ (f t).value s)ᶜ :=
          (f t).meshCell_at m _ s hΓ (hMem.trans (inf_le_right.trans (iInf_le _ t)))
        have hlo (i : I) : Ξ ≤ checkedCut (C i k) ⊆ᴮ (f (.inl i)).value s := (hAt (.inl i)).trans inf_le_left
        have hhi (j : J) : Ξ ≤ (f (.inr j)).value s ⊆ᴮ checkedCut (D j k) :=
          (le_inf (le_inf hΓ hS) ((hAt (.inr j)).trans inf_le_right)).trans
            (cut_upper_on_not_lower ((f (.inr j)).typed s) (D j k))
        have hL := finiteWeightedCut_mono w _ _ hlo
        have hR := finiteWeightedCut_mono v _ _ hhi
        have hP := (le_inf (le_inf hΓ hS) (inf_le_right : Ξ ≤ (s ∈ᴮ N)ᶜ)).trans (hPoint s)
        have hLR := bSet.subset_trans' hL (bSet.subset_trans' hP hR)
        have hChecked : Ξ ≤ checkedCut (∑ i, w i * C i k) ⊆ᴮ checkedCut (∑ j, v j * D j k) :=
          bSet.bv_rw'' (le_top.trans (finiteWeightedCut_checked v (fun j => D j k) hv))
            (bSet.bv_rw'' (le_top.trans (finiteWeightedCut_checked w (fun i => C i k) hw)) hLR bSet.B_ext_subset_left)
            bSet.B_ext_subset_right
        exact hChecked.trans_eq ((checkedCut_subset_checked _ _).trans (if_neg h))
      have hZ := bSet.bv_rw'' hZero (hμ.mono (hA k) hN hSub) bSet.B_ext_subset_right
      exact bSet.subset_ext hZ ((le_inf le_rfl (hA k)).trans (hμ.nonnegative (A k)))
  have hCompare := nestedWeightedCut_le_of_coefficients w v C D M hw hv hC hD
    (fun k => (le_inf le_rfl (hA k)).trans (hμ.typed _))
    (fun k => (le_inf le_rfl (hA k)).trans (hμ.nonnegative _)) hEach
  have hL' : Γ ≤ finiteWeightedCut w (fun i => namedScoreGridSum (f (.inl i)) μ m (fun j => cutMeshValue m j.val)) =ᴮ
      nestedWeightedCut w C M := by
    apply finiteWeightedCut_congr
    intro i
    exact namedScoreGridSum_common f hμ m hm (.inl i) _ (fun j => (cutMeshValue_bounds m j hm).1)
  have hR' : Γ ≤ finiteWeightedCut v (fun i => namedScoreGridSum (f (.inr i)) μ m (fun j => cutMeshValue m (j.val+1))) =ᴮ
      nestedWeightedCut v D M := by
    apply finiteWeightedCut_congr
    intro j
    exact namedScoreGridSum_common f hμ m hm (.inr j) (fun k => cutMeshValue m (k.val+1))
      (fun k => by unfold cutMeshValue; positivity)
  exact bSet.bv_rw'' (bSet.bv_symm hR') (bSet.bv_rw'' (bSet.bv_symm hL') hCompare bSet.B_ext_subset_left) bSet.B_ext_subset_right

#print axioms weightedScoreGrid_lower_le_upper

end A4CH
