import LeanPapers.LowRankCuts.TribesInterleavingCube
import LeanPapers.LowRankCuts.TribesUnsignedFourier

/-! The interleaving obstruction for an arbitrary cut of the original Tribes cube. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix Classical
noncomputable section

variable {L R : Type*} [Fintype L] [Fintype R] {m w : ℕ}

private def sideBlockWidth {T : Type*} [Fintype T] (b : T → Fin m) (i : Fin m) : ℕ :=
  Fintype.card {x : T // b x = i}

/-- Counts of left-half variables from each native block. -/
def tribesLeftWidth (layout : L ⊕ R ≃ Fin m × Fin w) : Fin m → ℕ :=
  sideBlockWidth (fun l => (layout (.inl l)).1)

/-- Counts of right-half variables from each native block. -/
def tribesRightWidth (layout : L ⊕ R ≃ Fin m × Fin w) : Fin m → ℕ :=
  sideBlockWidth (fun r => (layout (.inr r)).1)

/-- Exactly the native blocks split by this cut. -/
def tribesLayoutSplit (layout : L ⊕ R ≃ Fin m × Fin w) : Finset (Fin m) :=
  partitionedTribesSplit (tribesLeftWidth layout) (tribesRightWidth layout)

theorem tribesLeftWidth_add_rightWidth (layout : L ⊕ R ≃ Fin m × Fin w) (i : Fin m) :
    tribesLeftWidth layout i + tribesRightWidth layout i = w := by
  let e : {x : Fin m × Fin w // x.1 = i} ≃ Fin w :=
    ⟨fun x => x.val.2, fun j => ⟨(i,j),rfl⟩,
      fun x => Subtype.ext (Prod.ext x.property.symm rfl), fun _ => rfl⟩
  let equiv :
      ({l : L // (layout (.inl l)).1 = i} ⊕ {r : R // (layout (.inr r)).1 = i}) ≃ Fin w :=
    (Equiv.subtypeSum (p := fun x : L ⊕ R => (layout x).1 = i)).symm.trans
      ((layout.subtypeEquivOfSubtype (p := fun x : Fin m × Fin w => x.1 = i)).trans e)
  simpa only [tribesLeftWidth,tribesRightWidth,sideBlockWidth,Fintype.card_sum,Fintype.card_fin] using
    Fintype.card_congr equiv

private def cubeSideEquiv {T : Type*} [Fintype T] (b : T → Fin m) :
    Cube T ≃ TribesBlockSide (sideBlockWidth b) :=
  (Equiv.arrowCongr (Equiv.sigmaFiberEquiv b).symm (Equiv.refl Bool)).trans <|
    (Equiv.piCurry (β := fun i => {t : T // b t = i}) (fun _ _ => Bool)).trans <|
      Equiv.piCongrRight (fun i => Equiv.arrowCongr (Fintype.equivFin {t : T // b t = i})
        (Equiv.refl Bool))

private def leftBlocksEquiv (layout : L ⊕ R ≃ Fin m × Fin w) :
    Cube L ≃ TribesBlockSide (tribesLeftWidth layout) :=
  cubeSideEquiv (fun l => (layout (.inl l)).1)

private def rightBlocksEquiv (layout : L ⊕ R ≃ Fin m × Fin w) :
    Cube R ≃ TribesBlockSide (tribesRightWidth layout) :=
  cubeSideEquiv (fun r => (layout (.inr r)).1)

private theorem joinedBlock_active_iff (layout : L ⊕ R ≃ Fin m × Fin w)
    (x : Cube L) (y : Cube R) (i : Fin m) :
    tribesRow (joinCube layout x y) i = (fun _ => true) ↔
      leftBlocksEquiv layout x i = (fun _ => true) ∧
      rightBlocksEquiv layout y i = (fun _ => true) := by
  constructor
  · intro h
    constructor
    · funext j
      let a := (Fintype.equivFin {l : L // (layout (.inl l)).1 = i}).symm j
      have he : (i,(layout (.inl a.val)).2) = layout (.inl a.val) := Prod.ext a.property.symm rfl
      have ha := congrFun h (layout (.inl a.val)).2
      change joinCube layout x y (i,(layout (.inl a.val)).2) = true at ha
      rw [he] at ha
      change x a.val = true
      simpa [joinCube] using ha
    · funext j
      let a := (Fintype.equivFin {r : R // (layout (.inr r)).1 = i}).symm j
      have he : (i,(layout (.inr a.val)).2) = layout (.inr a.val) := Prod.ext a.property.symm rfl
      have ha := congrFun h (layout (.inr a.val)).2
      change joinCube layout x y (i,(layout (.inr a.val)).2) = true at ha
      rw [he] at ha
      change y a.val = true
      simpa [joinCube] using ha
  · rintro ⟨hl,hr⟩
    funext j
    change joinCube layout x y (i,j) = true
    cases h : layout.symm (i,j) with
    | inl a =>
      have he : layout (.inl a) = (i,j) := by rw [←h,layout.apply_symm_apply]
      let qa : {l : L // (layout (.inl l)).1 = i} := ⟨a,congrArg Prod.fst he⟩
      have hh := congrFun hl (Fintype.equivFin _ qa)
      change x ((Fintype.equivFin _).symm (Fintype.equivFin _ qa)).val = true at hh
      rw [Equiv.symm_apply_apply] at hh
      simpa [joinCube,h,qa] using hh
    | inr a =>
      have he : layout (.inr a) = (i,j) := by rw [←h,layout.apply_symm_apply]
      let qa : {r : R // (layout (.inr r)).1 = i} := ⟨a,congrArg Prod.fst he⟩
      have hh := congrFun hr (Fintype.equivFin _ qa)
      change y ((Fintype.equivFin _).symm (Fintype.equivFin _ qa)).val = true at hh
      rw [Equiv.symm_apply_apply] at hh
      simpa [joinCube,h,qa] using hh

private theorem unsignedComplement_product (x : Cube (Fin m × Fin w)) :
    tribesUnsignedComplement x = ∏ i, (1-tribesBlockIndicator (tribesRow x i)) := by
  by_cases h : ∃ i, tribesRow x i = fun _ => true
  · rw [tribesUnsignedComplement,tribesSigned,if_pos h]
    obtain ⟨i,hi⟩ := h
    have hz : 1-tribesBlockIndicator (tribesRow x i) = 0 := by simp [tribesBlockIndicator,hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    ring
  · rw [tribesUnsignedComplement,tribesSigned,if_neg h]
    push Not at h
    simp [tribesBlockIndicator,h]

theorem partitionedTribesComplement_layout (layout : L ⊕ R ≃ Fin m × Fin w)
    (x : Cube L) (y : Cube R) :
    tribesUnsignedComplement (joinCube layout x y) =
      partitionedTribesComplement (tribesLeftWidth layout) (tribesRightWidth layout)
        (leftBlocksEquiv layout x,rightBlocksEquiv layout y) := by
  rw [unsignedComplement_product,partitionedTribesComplement]
  apply Finset.prod_congr rfl
  intro i _
  have he := joinedBlock_active_iff layout x y i
  by_cases hl : leftBlocksEquiv layout x i = (fun _ => true) <;>
    by_cases hr : rightBlocksEquiv layout y i = (fun _ => true) <;>
    simp [tribesBlockIndicator,he,hl,hr]

/-- The F.1 rank tail for the complement of Tribes at an arbitrary cut,
with its actual split-block count and uniform squared loss. -/
theorem tribesUnsignedComplement_layout_rank_tail [DecidableEq L] [DecidableEq R]
    (layout : L ⊕ R ≃ Fin m × Fin w) (j : ℕ) (hw : 2 ≤ w) {C : ℝ}
    (hC : (m:ℝ)*tribesBlockProbability w ≤ C) (A : Matrix (Cube L) (Cube R) ℝ) :
    Real.exp (-11*C)*(tribesBlockProbability w/4)^j*
      (((tribesLayoutSplit layout).card.choose j:ℝ)-(cutRank A:ℝ)) ≤
      l2Sq (fun z : Cube L × Cube R => tribesUnsignedComplement (joinCube layout z.1 z.2)-A z.1 z.2) := by
  letI : DecidableEq (Fin m) := Classical.decEq _
  let p := tribesBlockProbability w
  let l := tribesLeftWidth layout
  let r := tribesRightWidth layout
  let eL := leftBlocksEquiv layout
  let eR := rightBlocksEquiv layout
  let B := Matrix.reindex eL eR A
  have hp₁ : p ≤ 1/4 := by
    have h : (2:ℝ)^2 ≤ (2:ℝ)^w := pow_le_pow_right₀ (by norm_num) hw
    norm_num at h
    unfold p tribesBlockProbability
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  have he (i : Fin m) : tribesBlockProbability (l i)*tribesBlockProbability (r i) = p := by
    rw [←tribesBlockProbability_add]
    exact congrArg tribesBlockProbability (tribesLeftWidth_add_rightWidth layout i)
  have hC' : (Fintype.card (Fin m):ℝ)*p ≤ C := by simpa only [Fintype.card_fin] using hC
  have hA : cutRank B = cutRank A := Matrix.rank_reindex eL eR A
  have h := partitionedTribesComplement_rank_tail l r j (tribesBlockProbability_pos _) hp₁ hC' he B
  rw [hA] at h
  apply h.trans_eq
  let f (z : TribesBlockSide l × TribesBlockSide r) :=
    (partitionedTribesComplement l r z-B z.1 z.2)^2
  change average f = _
  rw [←average_equiv (eL.prodCongr eR) f]
  unfold l2Sq
  congr 1
  funext z
  change (partitionedTribesComplement l r (eL z.1,eR z.2)-B (eL z.1) (eR z.2))^2 = _
  rw [←partitionedTribesComplement_layout layout z.1 z.2]
  simp [B,Matrix.reindex_apply]

end
end LeanPapers.LowRankCuts
