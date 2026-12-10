import LeanPapers.LowRankCuts.TribesTruncationError
import Mathlib.Data.Nat.Choose.Bounds

/-! Disjoint Tribes has a low-degree occurrence approximation with polynomial
rank at every coordinate cut, for fixed accuracy and balance. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical Matrix
noncomputable section

private def leftSelectedBlocks {I J : Type*} {m w : ℕ}
    (layout : I ⊕ J ≃ Fin m × Fin w) (S : Finset (Fin m)) (x : Cube I) : Prop :=
  ∀ i, (layout (.inl i)).1 ∈ S → x i = true

private def rightSelectedBlocks {I J : Type*} {m w : ℕ}
    (layout : I ⊕ J ≃ Fin m × Fin w) (S : Finset (Fin m)) (y : Cube J) : Prop :=
  ∀ j, (layout (.inr j)).1 ∈ S → y j = true

private theorem selectedBlocks_iff {I J : Type*} {m w : ℕ}
    (layout : I ⊕ J ≃ Fin m × Fin w) (S : Finset (Fin m)) (x : Cube I) (y : Cube J) :
    (∀ b ∈ S, tribesRow (joinCube layout x y) b = fun _ => true) ↔
      leftSelectedBlocks layout S x ∧ rightSelectedBlocks layout S y := by
  constructor
  · intro h
    constructor
    · intro i hi
      have he := congrFun (h (layout (.inl i)).1 hi) (layout (.inl i)).2
      change joinCube layout x y (layout (.inl i)) = true at he
      simpa [joinCube] using he
    · intro j hj
      have he := congrFun (h (layout (.inr j)).1 hj) (layout (.inr j)).2
      change joinCube layout x y (layout (.inr j)) = true at he
      simpa [joinCube] using he
  · rintro ⟨hl, hr⟩ b hb
    funext j
    change joinCube layout x y (b,j) = true
    cases h : layout.symm (b,j) with
    | inl i =>
      have hi : layout (.inl i) = (b,j) := by rw [← h, layout.apply_symm_apply]
      have hs : (layout (.inl i)).1 ∈ S := by rwa [hi]
      simpa only [joinCube, h, Sum.elim_inl] using hl i hs
    | inr i =>
      have hi : layout (.inr i) = (b,j) := by rw [← h, layout.apply_symm_apply]
      have hs : (layout (.inr i)).1 ∈ S := by rwa [hi]
      simpa only [joinCube, h, Sum.elim_inr] using hr i hs

private theorem tribesTerm_separates {I J : Type*} {m w : ℕ}
    (layout : I ⊕ J ≃ Fin m × Fin w) (S : Finset (Fin m)) (x : Cube I) (y : Cube J) :
    (∏ i ∈ S, -tribesBlockIndicator (tribesRow (joinCube layout x y) i)) =
      (-1:ℝ)^S.card * indicator (leftSelectedBlocks layout S) x * indicator (rightSelectedBlocks layout S) y := by
  classical
  by_cases h : ∀ b ∈ S, tribesRow (joinCube layout x y) b = fun _ => true
  · obtain ⟨hl,hr⟩ := (selectedBlocks_iff layout S x y).mp h
    simp only [indicator, hl, hr, if_true, mul_one]
    have hp : (∏ i ∈ S, -tribesBlockIndicator (tribesRow (joinCube layout x y) i)) =
        ∏ _i ∈ S, (-1:ℝ) := Finset.prod_congr rfl (fun i hi => by simp [tribesBlockIndicator, h i hi])
    rw [hp, Finset.prod_const]
  · have hex : ∃ b ∈ S, tribesRow (joinCube layout x y) b ≠ (fun _ => true) := by
      by_contra hn
      push Not at hn
      exact h hn
    obtain ⟨i, hi, hno⟩ := hex
    have hz : -tribesBlockIndicator (tribesRow (joinCube layout x y) i) = 0 := by simp [tribesBlockIndicator, hno]
    rw [Finset.prod_eq_zero hi hz]
    by_cases hl : leftSelectedBlocks layout S x
    · have hr : ¬ rightSelectedBlocks layout S y := fun hh => h ((selectedBlocks_iff layout S x y).mpr ⟨hl,hh⟩)
      simp [indicator, hr]
    · simp [indicator, hl]

theorem tribesOccurrenceTruncation_cutRank {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {m w : ℕ}
    (layout : I ⊕ J ≃ Fin m × Fin w) (k : ℕ) :
    cutRank (unfoldCut layout (tribesOccurrenceTruncation k)) ≤
      1+((Finset.univ : Finset (Fin m)).powerset.filter (fun S => S.card ≤ k)).card := by
  classical
  let F := (Finset.univ : Finset (Fin m)).powerset.filter (fun S => S.card ≤ k)
  let L (a : Option ↥F) (x : Cube I) : ℝ := match a with
    | none => 1
    | some S => -2*(-1:ℝ)^S.val.card * indicator (leftSelectedBlocks layout S.val) x
  let U (a : Option ↥F) (y : Cube J) : ℝ := match a with
    | none => 1
    | some S => indicator (rightSelectedBlocks layout S.val) y
  have h : (unfoldCut layout (tribesOccurrenceTruncation k)).rank ≤ Fintype.card (Option ↥F) := by
    apply rank_le_index _ L U
    intro x y
    rw [Fintype.sum_option]
    simp only [unfoldCut, tribesOccurrenceTruncation, degreeTruncatedProduct, L, U, mul_one]
    rw [← Finset.sum_attach F]
    rw [Finset.mul_sum]
    simp_rw [tribesTerm_separates layout, mul_assoc]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.attach_eq_univ]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simpa only [cutRank, Fintype.card_option, Fintype.card_coe, Nat.add_comm] using h

private theorem tribes_smallSubsets_poly (m k : ℕ) :
    ((Finset.univ : Finset (Fin m)).powerset.filter (fun S => S.card ≤ k)).card ≤
      (k+1)*(m+1)^k := by
  classical
  let X := (Finset.univ : Finset (Fin m))
  let small := X.powerset.filter (fun S => S.card ≤ k)
  let family (j : ℕ) := X.powersetCard j
  have hs : small ⊆ (Finset.range (k+1)).biUnion family := by
    intro U h
    have hcard := (Finset.mem_filter.mp h).2
    exact Finset.mem_biUnion.mpr ⟨U.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  calc
    _ ≤ _ := (Finset.card_le_card hs).trans Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (k+1), (m+1)^k := by
      apply Finset.sum_le_sum
      intro j hj
      have hk : j ≤ k := by have h := Finset.mem_range.mp hj; omega
      change (X.powersetCard j).card ≤ _
      simp only [X, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc
        _ ≤ m^j := Nat.choose_le_pow m j
        _ ≤ (m+1)^j := Nat.pow_le_pow_left (Nat.le_succ _) _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hk
    _ = _ := by simp

theorem tribesOccurrenceTruncation_all_cuts_polynomial {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {m w : ℕ}
    (layout : I ⊕ J ≃ Fin m × Fin w) (k : ℕ) :
    cutRank (unfoldCut layout (tribesOccurrenceTruncation k)) ≤ 1+(k+1)*(m+1)^k :=
  (tribesOccurrenceTruncation_cutRank layout k).trans (Nat.add_le_add_left (tribes_smallSubsets_poly m k) 1)

/-- Fixed squared accuracy and fixed upper occupancy give one truncation order
working for every width, block count, and coordinate cut. -/
theorem balancedTribes_fixed_accuracy_low_rank {C ζ : ℝ} (hζ : 0 < ζ) :
    ∃ k : ℕ, ∀ (m w : ℕ), (m:ℝ)*tribesBlockProbability w ≤ C →
      l2Sq (fun x : Cube (Fin m × Fin w) => tribesSigned x-tribesOccurrenceTruncation k x) ≤ ζ ∧
      ∀ (a b : ℕ) (layout : Fin a ⊕ Fin b ≃ Fin m × Fin w),
        cutRank (unfoldCut layout (tribesOccurrenceTruncation k)) ≤ 1+(k+1)*(m+1)^k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4*Real.exp (7*C)/ζ) (by norm_num : (1:ℝ) < 2)
  refine ⟨k, fun m w hC => ⟨?_, fun _ _ layout => tribesOccurrenceTruncation_all_cuts_polynomial layout k⟩⟩
  apply (tribesOccurrenceTruncation_squared_loss m w k hC).trans
  apply (div_le_iff₀ (by positivity)).mpr
  have ht := (div_lt_iff₀ hζ).mp hk
  have hp : (2:ℝ)^k ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  calc
    _ ≤ (2:ℝ)^k * ζ := ht.le
    _ ≤ (2:ℝ)^(k+1)*ζ := mul_le_mul_of_nonneg_right hp hζ.le
    _ = _ := mul_comm _ _

end
end LeanPapers.LowRankCuts
