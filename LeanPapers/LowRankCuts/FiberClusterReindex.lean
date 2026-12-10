import LeanPapers.LowRankCuts.FiberMaskBound

/-! Reordering the cluster polynomial after splitting exceptional and regular clusters. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {J K I V : Type*} [Fintype J] [Fintype K] [Fintype I] [Fintype V]
  [DecidableEq I] [DecidableEq V]

theorem clusterTruncation_reindex (e : J ≃ K) (u : K → ℝ) (ℓ : ℕ) :
    clusterTruncation (u ∘ e) ℓ = clusterTruncation u ℓ := by
  unfold clusterTruncation
  simp only [Finset.sum_filter, Finset.powerset_univ]
  rw [← e.finsetCongr.sum_comp (fun S : Finset K => if S.card ≤ ℓ then ∏ i ∈ S, -u i else 0)]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Equiv.finsetCongr_apply, Finset.card_map, Finset.prod_map, Equiv.toEmbedding_apply, Function.comp_apply]

theorem fiberClusterApproximant_transport (e : J ≃ K) (ℓ : ℕ) (a₀ : ℝ)
    (P : Cube I → ℝ) (Q : Cube V → ℝ) (a : J → Cube I → ℝ) (b : K → Cube V → ℝ)
    (x : Cube I) (y : Cube V) (hP : P x = Q y)
    (h : ∀ j, realWalshExpansion (a j) x = realWalshExpansion (b (e j)) y) :
    fiberClusterApproximant ℓ a₀ P a x = fiberClusterApproximant ℓ a₀ Q b y := by
  unfold fiberClusterApproximant clusterSlice trimmedClusterSubsets
  rw [hP]
  congr 2
  apply congrArg (Q y * ·)
  have he : (fun j => realWalshExpansion (a j) x) = (fun k => realWalshExpansion (b k) y) ∘ e :=
    funext h
  exact (congrArg (fun u => clusterTruncation u ℓ) he).trans (clusterTruncation_reindex e _ ℓ)

/-- Exceptional clusters come first in the sum-indexed grid expansion. -/
def splitClusterIndex (regular : J → Prop) : {i // ¬regular i} ⊕ {i // regular i} ≃ J :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl regular)

omit [Fintype J] in
@[simp] theorem splitClusterIndex_inl (regular : J → Prop) (i : {j // ¬regular j}) :
    splitClusterIndex regular (.inl i) = i.val := rfl

omit [Fintype J] in
@[simp] theorem splitClusterIndex_inr (regular : J → Prop) (i : {j // regular j}) :
    splitClusterIndex regular (.inr i) = i.val := rfl

theorem splitClusterIndex_card (regular : J → Prop) :
    Fintype.card {i // ¬regular i} + Fintype.card {i // regular i} = Fintype.card J := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (splitClusterIndex regular)

end
end LeanPapers.LowRankCuts
