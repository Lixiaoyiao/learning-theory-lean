import A4CHNamedBayesOuterMesh

/-! A same-mesh comparison with no extra discretization error. -/

open A4BooleanReal A4CodedNull Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {Γ : B} {S σ : bSet B}

/-- The lower training sums preserve an almost-everywhere comparison, on
the same mesh. Rows with a reversed pair of floor values form a null cell. -/
theorem namedScoreGridSum_lower_mono_ae (f g : NamedUnitTrainingScore Γ S σ)
    {μ : bSet B → bSet B} (hμ : NamedFiniteCutLaw Γ S σ μ)
    (N : bSet B) (hN : Γ ≤ N ∈ᴮ σ) (hZero : Γ ≤ μ N =ᴮ checkedCut 0)
    (hPoint : ∀ s, (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ N)ᶜ ≤ f.value s ⊆ᴮ g.value s)
    (m : ℕ) (hm : 0 < m) :
    Γ ≤ namedScoreGridSum f μ m (fun j => cutMeshValue m j.val) ⊆ᴮ
      namedScoreGridSum g μ m (fun j => cutMeshValue m j.val) := by
  let F : Bool → NamedUnitTrainingScore Γ S σ := fun b => if b then g else f
  let K := Bool → Fin (m+1)
  letI : Fintype K := @Pi.instFintype Bool (fun _ => Fin (m+1)) bSet.decidable_eq_𝔹 inferInstance inferInstance
  let A (k : K) := commonScoreCell F m k
  let M (k : K) := μ (A k)
  let w (j : Fin (m+1)) := cutMeshValue m j.val
  have hw (j : Fin (m+1)) : 0 ≤ w j := (cutMeshValue_bounds m j hm).1
  have hA (k : K) : Γ ≤ A k ∈ᴮ σ := commonScoreCell_measurable F hμ.sigma m k
  have hEach (k : K) : Γ ≤ scaleCut (w (k false)) (M k) ⊆ᴮ scaleCut (w (k true)) (M k) := by
    by_cases h : (k false).val ≤ (k true).val
    · refine scaleCut_coeff_le_of_nonnegative ((le_inf le_rfl (hA k)).trans (hμ.typed _))
        ((le_inf le_rfl (hA k)).trans (hμ.nonnegative _)) (hw _) ?_
      unfold w cutMeshValue
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    · have hSub : Γ ≤ A k ⊆ᴮ N := by
        rw [bSet.subset_unfold']
        apply le_iInf
        intro s
        rw [← deduction,← compl_compl (s ∈ᴮ N)]
        apply le_compl_iff_disjoint_right.mpr
        apply disjoint_iff_inf_le.mpr
        let Ξ := (Γ ⊓ (s ∈ᴮ A k)) ⊓ (s ∈ᴮ N)ᶜ
        have hΓ : Ξ ≤ Γ := inf_le_left.trans inf_le_left
        have hMem : Ξ ≤ (s ∈ᴮ S) ⊓ ⨅ t, s ∈ᴮ (F t).meshCell m (k t).val :=
          (inf_le_left.trans (inf_le_right : Γ ⊓ (s ∈ᴮ A k) ≤ s ∈ᴮ A k)).trans_eq (commonScoreCell_mem F m k s)
        have hAt (t : Bool) : Ξ ≤ (checkedCut (w (k t)) ⊆ᴮ (F t).value s) ⊓
            (checkedCut (cutMeshValue m ((k t).val+1)) ⊆ᴮ (F t).value s)ᶜ :=
          (F t).meshCell_at m _ s hΓ (hMem.trans (inf_le_right.trans (iInf_le _ t)))
        have hlo : Ξ ≤ checkedCut (w (k false)) ⊆ᴮ f.value s := by
          simpa only [F,Bool.false_eq_true,if_false] using (hAt false).trans inf_le_left
        have hhi : Ξ ≤ (checkedCut (cutMeshValue m ((k true).val+1)) ⊆ᴮ g.value s)ᶜ := by
          simpa only [F,if_true] using (hAt true).trans inf_le_right
        have hP := (le_inf (le_inf hΓ (hMem.trans inf_le_left))
          (inf_le_right : Ξ ≤ (s ∈ᴮ N)ᶜ)).trans (hPoint s)
        have hLe : cutMeshValue m ((k true).val+1) ≤ w (k false) := by
          unfold w cutMeshValue
          exact div_le_div_of_nonneg_right (by exact_mod_cast (show (k true).val+1 ≤ (k false).val by omega))
            (by positivity)
        have hStart : Ξ ≤ checkedCut (cutMeshValue m ((k true).val+1)) ⊆ᴮ checkedCut (w (k false)) := by
          rw [checkedCut_subset_checked,if_pos hLe]
          exact le_top
        exact (le_inf (bSet.subset_trans' hStart (bSet.subset_trans' hlo hP)) hhi).trans inf_compl_eq_bot.le
      have hZ := bSet.bv_rw'' hZero (hμ.mono (hA k) hN hSub) bSet.B_ext_subset_right
      have he : Γ ≤ M k =ᴮ checkedCut 0 :=
        bSet.subset_ext hZ ((le_inf le_rfl (hA k)).trans (hμ.nonnegative _))
      exact bSet.bv_rw'' (bSet.bv_trans (scaleCut_congr _ he)
        (bSet.bv_trans (le_top.trans (by simpa only [mul_zero] using scaleCut_checked (B := B) _ 0 (hw (k false))))
          (bSet.bv_symm (bSet.bv_trans (scaleCut_congr _ he)
            (le_top.trans (by simpa only [mul_zero] using scaleCut_checked (B := B) _ 0 (hw (k true))))))))
        bSet.subset_self bSet.B_ext_subset_right
  have hCompare : Γ ≤ finiteWeightedCut (fun k : K => w (k false)) M ⊆ᴮ
      finiteWeightedCut (fun k : K => w (k true)) M :=
    finiteCutSum_mono _ _ _ (fun i => hEach ((Fintype.equivFin K).symm i))
  have hL : Γ ≤ namedScoreGridSum f μ m w =ᴮ finiteWeightedCut (fun k : K => w (k false)) M := by
    simpa only [F,Bool.false_eq_true,if_false,M,A] using namedScoreGridSum_common F hμ m hm false w hw
  have hR : Γ ≤ namedScoreGridSum g μ m w =ᴮ finiteWeightedCut (fun k : K => w (k true)) M := by
    simpa only [F,if_true,M,A] using namedScoreGridSum_common F hμ m hm true w hw
  exact bSet.bv_rw'' (bSet.bv_symm hR) (bSet.bv_rw'' (bSet.bv_symm hL) hCompare bSet.B_ext_subset_left) bSet.B_ext_subset_right

/-- The upper Fubini mesh for the joint high-score event gives exactly
one mesh of slack in the computed lower sum of learner success. -/
theorem namedScoreGrid_accuracy_of_high {H : bSet B} (f g : NamedUnitTrainingScore Γ S σ)
    {μ : bSet B → bSet B} (hμ : NamedFiniteCutLaw Γ S σ μ) (hOne : Γ ≤ μ S =ᴮ checkedCut 1)
    (N : bSet B) (hN : Γ ≤ N ∈ᴮ σ) (hZero : Γ ≤ μ N =ᴮ checkedCut 0)
    (hPoint : ∀ s, (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ N)ᶜ ≤ f.value s ⊆ᴮ g.value s)
    (m : ℕ) (hm : 0 < m) (a : ℚ) (hHigh : Γ ≤ checkedCut a ⊆ᴮ H)
    (hFubini : Γ ≤ H ⊆ᴮ namedScoreGridSum f μ m (fun j => cutMeshValue m (j.val+1))) :
    Γ ≤ checkedCut a ⊆ᴮ addCut (namedScoreGridSum g μ m (fun j => cutMeshValue m j.val))
      (checkedCut (1/(m:ℚ))) := by
  have hComp := namedScoreGridSum_lower_mono_ae f g hμ N hN hZero hPoint m hm
  have hEq := namedScoreGridSum_upper_eq_add_lower f hμ hOne m hm
  exact bSet.subset_trans' hHigh (bSet.subset_trans'
    (bSet.bv_rw'' hEq hFubini bSet.B_ext_subset_right) (addCut_subset_mono hComp bSet.subset_self))

#print axioms namedScoreGridSum_lower_mono_ae
#print axioms namedScoreGrid_accuracy_of_high

end A4CH

