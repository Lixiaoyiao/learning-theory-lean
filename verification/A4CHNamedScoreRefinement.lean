import A4CHNamedScoreMesh
import A4CHFiniteCutOrder

/-! Finite refinement of all named training scores at one rational mesh,
and exact summation of the refined probabilities. -/

open A4BooleanReal A4Borel A4CodedNull Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {Γ : B} {S σ : bSet B}
variable {F : Type} [Fintype F]

def commonScoreCell (f : F → NamedUnitTrainingScore Γ S σ) (m : ℕ) (j : F → Fin (m+1)) : bSet B :=
  namedFiniteBooleanCell S (fun i => (f i).meshCell m (j i).val) (fun _ => true)

omit [Fintype F] in
theorem commonScoreCell_mem (f : F → NamedUnitTrainingScore Γ S σ) (m : ℕ) (j : F → Fin (m+1)) (s : bSet B) :
    (s ∈ᴮ commonScoreCell f m j) = (s ∈ᴮ S) ⊓ ⨅ i, s ∈ᴮ (f i).meshCell m (j i).val := by
  simp only [commonScoreCell,namedFiniteBooleanCell_mem,if_true]

theorem commonScoreCell_measurable (f : F → NamedUnitTrainingScore Γ S σ) (hσ : Γ ≤ sigmaFamilyValue S σ)
    (m : ℕ) (j : F → Fin (m+1)) : Γ ≤ commonScoreCell f m j ∈ᴮ σ :=
  namedFiniteBooleanCell_sigma _ _ hσ (fun i => (f i).meshCell_measurable hσ m (j i).val)

theorem commonScoreCell_cover (f : F → NamedUnitTrainingScore Γ S σ) (m : ℕ) (hm : 0 < m) (s : bSet B) :
    Γ ⊓ (s ∈ᴮ S) ≤ ⨆ j : F → Fin (m+1), s ∈ᴮ commonScoreCell f m j := by
  let e := Fintype.equivFin F
  let g (i : Fin (Fintype.card F)) (j : Fin (m+1)) := (s ∈ᴮ (f (e.symm i)).meshCell m j.val)
  have hCov := (le_iInf fun i => (f (e.symm i)).meshCell_cover m hm s).trans (finite_choice_cover g)
  refine (le_inf le_rfl hCov).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro j
  apply le_iSup_of_le (j ∘ e)
  rw [commonScoreCell_mem]
  refine le_inf (inf_le_left.trans inf_le_right) (le_iInf fun i => ?_)
  have hi : (Γ ⊓ (s ∈ᴮ S)) ⊓ (⨅ k, g k (j k)) ≤ g (e i) (j (e i)) :=
    inf_le_right.trans (iInf_le (fun k => g k (j k)) (e i))
  simpa only [g,Function.comp_apply,Equiv.symm_apply_apply] using hi

omit [Fintype F] in
theorem commonScoreCell_disjoint (f : F → NamedUnitTrainingScore Γ S σ) (m : ℕ) (hm : 0 < m)
    {j k : F → Fin (m+1)} (hne : j ≠ k) :
    Γ ≤ namedDisjointValue (commonScoreCell f m j) (commonScoreCell f m k) := by
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => hne (funext h))
  apply le_iInf
  intro s
  rw [← deduction,commonScoreCell_mem,commonScoreCell_mem]
  have hD := ((f i).meshCell_disjoint m hm (fun h => hi (Fin.ext h))).trans (iInf_le _ s)
  exact (le_inf (inf_le_left.trans hD) (le_inf
    (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans (iInf_le (fun t => s ∈ᴮ (f t).meshCell m (j t).val) i))))
    (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (iInf_le (fun t => s ∈ᴮ (f t).meshCell m (k t).val) i)))))).trans bv_imp_elim

private theorem namedIndexedUnion_selected_mem {I : Type} (E : I → bSet B) (P : I → Prop) [DecidablePred P] (s : bSet B) :
    (s ∈ᴮ namedIndexedUnion (fun i => if P i then E i else ∅)) = ⨆ i, if P i then (s ∈ᴮ E i) else ⊥ := by
  rw [namedIndexedUnion_mem]
  apply iSup_congr
  intro i
  by_cases h : P i
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]
    exact le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le

theorem meshCell_eq_common_union (f : F → NamedUnitTrainingScore Γ S σ) (m : ℕ) (hm : 0 < m)
    (i : F) (j : Fin (m+1)) :
    Γ ≤ (f i).meshCell m j.val =ᴮ namedIndexedUnion (fun k : F → Fin (m+1) =>
      if k i = j then commonScoreCell f m k else ∅) := by
  apply namedSet_eq_of_pointwise_iff
  intro s
  rw [namedIndexedUnion_selected_mem]
  apply le_antisymm
  · let D := Γ ⊓ (s ∈ᴮ (f i).meshCell m j.val)
    have hs : D ≤ s ∈ᴮ S := bSet.mem_of_mem_subset (le_top.trans ((f i).meshCell_subset m j.val)) inf_le_right
    refine le_inf inf_le_left ?_
    refine (le_inf le_rfl ((le_inf inf_le_left hs).trans (commonScoreCell_cover f m hm s))).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro k
    by_cases hk : k i = j
    · exact le_iSup_of_le k (by rw [if_pos hk]; exact inf_le_right)
    · have hDis := ((f i).meshCell_disjoint m hm (fun h => hk (Fin.ext h.symm))).trans (iInf_le _ s)
      have hCell : (s ∈ᴮ commonScoreCell f m k) ≤ s ∈ᴮ (f i).meshCell m (k i).val :=
        (commonScoreCell_mem f m k s).le.trans (inf_le_right.trans (iInf_le _ i))
      let E := D ⊓ (s ∈ᴮ commonScoreCell f m k)
      have h1 : E ≤ s ∈ᴮ (f i).meshCell m j.val := inf_le_left.trans inf_le_right
      exact ((le_inf (inf_le_left.trans (inf_le_left.trans hDis)) (le_inf h1 (inf_le_right.trans hCell))).trans bv_imp_elim).trans bot_le
  · refine le_inf inf_le_left ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro k
    by_cases hk : k i = j
    · rw [if_pos hk,← hk]
      exact inf_le_right.trans ((commonScoreCell_mem f m k s).le.trans (inf_le_right.trans (iInf_le _ i)))
    · rw [if_neg hk,inf_bot_eq]
      exact bot_le

def namedScoreGridSum (f : NamedUnitTrainingScore Γ S σ) (μ : bSet B → bSet B)
    (m : ℕ) (w : Fin (m+1) → ℚ) : bSet B :=
  finiteWeightedCut w (fun j => μ (f.meshCell m j.val))

/-- A coordinate grid sum is exactly its corresponding weighted sum on
the common measurable training partition. -/
theorem namedScoreGridSum_common (f : F → NamedUnitTrainingScore Γ S σ)
    {μ : bSet B → bSet B} (hμ : NamedFiniteCutLaw Γ S σ μ) (m : ℕ) (hm : 0 < m)
    (i : F) (w : Fin (m+1) → ℚ) (hw : ∀ j, 0 ≤ w j) :
    Γ ≤ namedScoreGridSum (f i) μ m w =ᴮ finiteWeightedCut (fun k : F → Fin (m+1) => w (k i))
      (fun k => μ (commonScoreCell f m k)) := by
  let M (k : F → Fin (m+1)) := μ (commonScoreCell f m k)
  let W (j : Fin (m+1)) (k : F → Fin (m+1)) : ℚ := if k i = j then 1 else 0
  have hM (k : F → Fin (m+1)) : Γ ≤ M k ∈ᴮ roundedCutCarrier B :=
    (le_inf le_rfl (commonScoreCell_measurable f hμ.sigma m k)).trans (hμ.typed _)
  have hCell (j : Fin (m+1)) : Γ ≤ μ ((f i).meshCell m j.val) =ᴮ finiteWeightedCut (W j) M := by
    refine bSet.bv_trans ((le_inf le_rfl (meshCell_eq_common_union f m hm i j)).trans (hμ.congr _ _)) ?_
    have hh := namedFiniteCutLaw_union_mask hμ (commonScoreCell f m) (fun k => decide (k i = j))
      (commonScoreCell_measurable f hμ.sigma m) (fun _ _ h => commonScoreCell_disjoint f m hm h)
    simpa only [W,M,decide_eq_true_eq] using hh
  have hWeight (k : F → Fin (m+1)) : (∑ j, w j * W j k) = w (k i) := by
    rw [Finset.sum_eq_single (k i)]
    · simp [W]
    · intro j _ hne
      simp [W,Ne.symm hne]
    · simp
  refine bSet.bv_trans (finiteWeightedCut_congr w _ _ hCell) ?_
  have h := finiteWeightedCut_compose w W M hw (fun _ _ => by unfold W; split_ifs <;> norm_num) hM
  exact h.trans_eq (by congr 2; funext k; exact hWeight k)

#print axioms commonScoreCell_cover
#print axioms namedScoreGridSum_common

end A4CH
