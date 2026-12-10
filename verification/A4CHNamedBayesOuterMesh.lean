import A4CHNamedScoreGridComparison

/-! The precise mesh slack between lower and upper test-first training
sums, and the finite-prior comparison with actual joint Bayes masses. -/

open A4BooleanReal A4CodedNull Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {Γ : B} {S σ : bSet B}

private theorem weightedSum_of_scaled {F : Type} [Fintype F] (w : F → ℚ)
    (A : F → bSet B) (hA : ∀ i, Γ ≤ A i ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteWeightedCut (fun _ : F => 1) (fun i => scaleCut (w i) (A i)) =ᴮ finiteWeightedCut w A :=
  finiteCutSum_congr _ _ _ (fun _ => scaleCut_one (scaleCut_typed _ (hA _)))

theorem finiteWeightedCut_add_coefficients {F : Type} [Fintype F] (w v : F → ℚ)
    (A : F → bSet B) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hA : ∀ i, Γ ≤ A i ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteWeightedCut (fun i => w i + v i) A =ᴮ addCut (finiteWeightedCut w A) (finiteWeightedCut v A) := by
  have h1 := bSet.bv_symm (weightedSum_of_scaled (fun i => w i + v i) A hA)
  have h2 := finiteWeightedCut_congr (fun _ : F => (1:ℚ)) _ _
    (fun i => scaleCut_add_scalar (w i) (v i) (hw i) (hv i) (hA i))
  have h3 := finiteWeightedCut_add (fun _ : F => (1:ℚ)) (fun i => scaleCut (w i) (A i)) (fun i => scaleCut (v i) (A i))
    (fun _ => zero_le_one) (fun i => scaleCut_typed _ (hA i)) (fun i => scaleCut_typed _ (hA i))
  exact bSet.bv_trans h1 (bSet.bv_trans h2 (bSet.bv_trans h3
    (addCut_congr (weightedSum_of_scaled w A hA) (weightedSum_of_scaled v A hA))))

private theorem scaleCut_finiteCutSum (δ : ℚ) (hδ : 0 ≤ δ) (n : ℕ) (A : Fin n → bSet B) :
    (⊤ : B) ≤ scaleCut δ (finiteCutSum n A) =ᴮ finiteCutSum n (fun i => scaleCut δ (A i)) := by
  induction n with
  | zero => simpa only [finiteCutSum,mul_zero] using scaleCut_checked (B := B) δ 0 hδ
  | succ n ih =>
    exact bSet.bv_trans (scaleCut_add_nonneg δ hδ _ _) (addCut_congr bSet.bv_refl (ih (A ∘ Fin.succ)))

private theorem scaleCut_finiteWeightedCut {F : Type} [Fintype F] (δ : ℚ) (hδ : 0 ≤ δ)
    (w : F → ℚ) (hw : ∀ i, 0 ≤ w i) (A : F → bSet B) :
    (⊤ : B) ≤ scaleCut δ (finiteWeightedCut w A) =ᴮ finiteWeightedCut (fun i => δ * w i) A := by
  exact bSet.bv_trans (scaleCut_finiteCutSum δ hδ _ _)
    (finiteCutSum_congr _ _ _ (fun i => scaleCut_mul δ _ hδ (hw ((Fintype.equivFin F).symm i)) _))

theorem namedScoreGridSum_unit (f : NamedUnitTrainingScore Γ S σ) {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ S σ μ) (hOne : Γ ≤ μ S =ᴮ checkedCut 1)
    (m : ℕ) (hm : 0 < m) :
    Γ ≤ namedScoreGridSum f μ m (fun _ => 1) =ᴮ checkedCut 1 := by
  let E (j : Fin (m+1)) := f.meshCell m j.val
  let U := namedIndexedUnion (fun j => if true then E j else ∅)
  have hEq : Γ ≤ U =ᴮ S := by
    apply namedSet_eq_of_pointwise_iff
    intro s
    unfold U
    simp only [if_true,namedIndexedUnion_mem]
    apply le_antisymm
    · exact le_inf inf_le_left (inf_le_right.trans (iSup_le fun j =>
        bSet.mem_of_mem_subset (le_top.trans (f.meshCell_subset m j.val)) le_rfl))
    · exact le_inf inf_le_left (f.meshCell_cover m hm s)
  have h := namedFiniteCutLaw_union_mask hμ E (fun _ => true)
    (fun j => f.meshCell_measurable hμ.sigma m j.val)
    (fun j k h => f.meshCell_disjoint m hm (fun he => h (Fin.ext he)))
  exact bSet.bv_trans (bSet.bv_symm h)
    (bSet.bv_trans ((le_inf le_rfl hEq).trans (hμ.congr _ _)) hOne)

theorem namedScoreGridSum_upper_eq_add_lower (f : NamedUnitTrainingScore Γ S σ) {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ S σ μ) (hOne : Γ ≤ μ S =ᴮ checkedCut 1) (m : ℕ) (hm : 0 < m) :
    Γ ≤ namedScoreGridSum f μ m (fun j => cutMeshValue m (j.val+1)) =ᴮ
      addCut (namedScoreGridSum f μ m (fun j => cutMeshValue m j.val)) (checkedCut (1/(m:ℚ))) := by
  let δ : ℚ := 1/(m:ℚ)
  let W (j : Fin (m+1)) := cutMeshValue m j.val
  let A (j : Fin (m+1)) := μ (f.meshCell m j.val)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hA (j : Fin (m+1)) : Γ ≤ A j ∈ᴮ roundedCutCarrier B :=
    (le_inf le_rfl (f.meshCell_measurable hμ.sigma m j.val)).trans (hμ.typed _)
  have hU : namedScoreGridSum f μ m (fun j => cutMeshValue m (j.val+1)) =
      finiteWeightedCut (fun j => W j + δ) A := by
    unfold namedScoreGridSum W δ A
    congr 1
    funext j
    exact cutMeshValue_succ m j.val
  have hD : Γ ≤ finiteWeightedCut (fun _ => δ) A =ᴮ checkedCut δ := by
    have h1 := scaleCut_finiteWeightedCut δ hδ (fun _ : Fin (m+1) => 1) (fun _ => zero_le_one) A
    simp only [mul_one] at h1
    exact bSet.bv_trans (bSet.bv_symm (le_top.trans h1))
      (bSet.bv_trans (scaleCut_congr δ (namedScoreGridSum_unit f hμ hOne m hm))
        (le_top.trans (by simpa only [mul_one] using (scaleCut_checked (B := B) δ 1 hδ))))
  rw [hU]
  exact bSet.bv_trans (finiteWeightedCut_add_coefficients W (fun _ => δ) A
    (fun j => (cutMeshValue_bounds m j hm).1) (fun _ => hδ) hA)
    (addCut_congr bSet.bv_refl hD)

variable {I J : Type} [Fintype I] [Fintype J]

set_option maxHeartbeats 1200000 in
/-- Integrate the comparison of actual score sections on the lower grid.
The Fubini input is only the lower-step bound for each named Borel Bayes
cell under the joint law. -/
theorem weightedScoreGrid_lower_le_Bayes_add_error
    (f : I ⊕ J → NamedUnitTrainingScore Γ S σ) (w : I → ℚ) (v : J → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    {μ : bSet B → bSet B} (hμ : NamedFiniteCutLaw Γ S σ μ) (hOne : Γ ≤ μ S =ᴮ checkedCut 1)
    (N : bSet B) (hN : Γ ≤ N ∈ᴮ σ) (hZero : Γ ≤ μ N =ᴮ checkedCut 0)
    (hPoint : ∀ s, (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ N)ᶜ ≤
      finiteWeightedCut w (fun i => (f (.inl i)).value s) ⊆ᴮ finiteWeightedCut v (fun j => (f (.inr j)).value s))
    (m : ℕ) (hm : 0 < m) (jointMass : J → bSet B)
    (hFubini : ∀ j, Γ ≤ namedScoreGridSum (f (.inr j)) μ m (fun k => cutMeshValue m k.val) ⊆ᴮ jointMass j) :
    Γ ≤ finiteWeightedCut w (fun i => namedScoreGridSum (f (.inl i)) μ m (fun j => cutMeshValue m j.val)) ⊆ᴮ
      addCut (finiteWeightedCut v jointMass) (checkedCut ((∑ j, v j)/(m:ℚ))) := by
  let δ : ℚ := 1/(m:ℚ)
  let L (j : J) := namedScoreGridSum (f (.inr j)) μ m (fun k => cutMeshValue m k.val)
  let U (j : J) := namedScoreGridSum (f (.inr j)) μ m (fun k => cutMeshValue m (k.val+1))
  let D (_ : J) : bSet B := checkedCut δ
  have hU (j : J) : Γ ≤ U j =ᴮ addCut (L j) (D j) :=
    namedScoreGridSum_upper_eq_add_lower _ hμ hOne m hm
  have hTyped (j : J) : Γ ≤ L j ∈ᴮ roundedCutCarrier B :=
    finiteWeightedCut_typed _ _ (fun k => (le_inf le_rfl ((f (.inr j)).meshCell_measurable hμ.sigma m k.val)).trans (hμ.typed _))
  have hD : Γ ≤ finiteWeightedCut v D =ᴮ checkedCut ((∑ j, v j)/(m:ℚ)) := by
    have he : (∑ j, v j * δ) = (∑ j, v j)/(m:ℚ) := by
      rw [← Finset.sum_mul]
      unfold δ
      ring
    rw [← he]
    exact le_top.trans (finiteWeightedCut_checked v (fun _ : J => δ) hv)
  have he : Γ ≤ finiteWeightedCut v U =ᴮ addCut (finiteWeightedCut v L) (checkedCut ((∑ j, v j)/(m:ℚ))) :=
    bSet.bv_trans (finiteWeightedCut_congr v _ _ hU)
      (bSet.bv_trans (finiteWeightedCut_add v L D hv hTyped (fun _ => le_top.trans (checkedCut_typed δ)))
        (addCut_congr bSet.bv_refl hD))
  have h := weightedScoreGrid_lower_le_upper f w v hw hv hμ N hN hZero hPoint m hm
  exact bSet.subset_trans' (bSet.bv_rw'' he h bSet.B_ext_subset_right)
    (addCut_subset_mono (finiteWeightedCut_mono v L jointMass hFubini) bSet.subset_self)

#print axioms namedScoreGridSum_upper_eq_add_lower
#print axioms weightedScoreGrid_lower_le_Bayes_add_error

end A4CH
