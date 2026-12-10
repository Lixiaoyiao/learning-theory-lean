import LeanPapers.DirectSums.DSCrossRank

/-!
# Product threshold for bounded list-DS dimension

This proves the combinatorial tensorization behind the PAC list result.
A width is admissible exactly when the corresponding rank dimension is
finite. The external characterization of PAC learnability by that
criterion is a separate statement.
-/

namespace LeanPapers.DirectSums.DS

universe u v w z
variable {X : Type u} {Y : Type v} {Z : Type w} {L : Type z}

def FiniteRank (F : Set (X → Y)) (k : ℕ) : Prop :=
  ∃ d, AtMost F k d

/-- Least positive rank at which the list-DS dimension is finite. -/
def ExactListDSWidth (F : Set (X → Y)) (k : ℕ) : Prop :=
  0 < k ∧ FiniteRank F k ∧ ∀ j, 0 < j → j < k → ¬FiniteRank F j

theorem hasDim_of_not_finiteRank {F : Set (X → Y)} {k : ℕ} (h : ¬FiniteRank F k) (n : ℕ) :
    HasDim F k n := by
  by_contra hfail
  apply h
  refine ⟨n,?_⟩
  intro m hm
  by_contra! hn
  exact hfail (hm.lowerLength (by omega))

theorem FiniteRank.product {F : Set (X → Y)} {G : Set (Z → L)} {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hF : FiniteRank F k) (hG : FiniteRank G l) :
    FiniteRank (DS.product F G) (k*l) := by
  obtain ⟨a,hF⟩ := hF
  obtain ⟨b,hG⟩ := hG
  refine ⟨(k*l+1)*(a+b),?_⟩
  intro n hn
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have h := crossRank_product_count hk hl (le_refl (k*l)) hF hG hn
    have hcoef : k*l+1-k*l = 1 := by omega
    rw [hcoef,mul_one] at h
    exact h.le

/-- Independent products multiply the least rank with finite DS dimension. -/
theorem ExactListDSWidth.product {F : Set (X → Y)} {G : Set (Z → L)} {k l : ℕ}
    (hF : ExactListDSWidth F k) (hG : ExactListDSWidth G l)
    (x : X) (z : Z) {f : X → Y} {g : Z → L} (hf : f ∈ F) (hg : g ∈ G) :
    ExactListDSWidth (DS.product F G) (k*l) := by
  refine ⟨Nat.mul_pos hF.1 hG.1,FiniteRank.product hF.1 hG.1 hF.2.1 hG.2.1,?_⟩
  intro q hq hql hProd
  obtain ⟨d,hd⟩ := hProd
  have hk := hF.1
  have hl := hG.1
  by_cases hk1 : k = 1
  · apply hG.2.2 q hq
    · simpa [hk1] using hql
    · exact ⟨d,fun m h => hd m (h.productRight x hf)⟩
  by_cases hl1 : l = 1
  · apply hF.2.2 q hq
    · simpa [hl1] using hql
    · exact ⟨d,fun m h => hd m (h.productLeft z hg)⟩
  have hu := hasDim_of_not_finiteRank (hF.2.2 (k-1) (by omega) (by omega)) (d+1)
  have hv := hasDim_of_not_finiteRank (hG.2.2 (l-1) (by omega) (by omega)) (d+1)
  have bound : q+1 ≤ (k-1+1)*(l-1+1) := by
    rw [show k-1+1 = k by omega,show l-1+1 = l by omega]
    omega
  have := hd _ (hu.align hv bound)
  omega

end LeanPapers.DirectSums.DS
