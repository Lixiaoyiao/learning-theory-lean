import LeanPapers.DirectSums.OrderedSeedRamsey

/-! Moving a distinguished query inside a whole unused ordered block. -/

namespace LeanPapers.DirectSums.Lists

namespace CompressionGrid

abbrev Positions (d p : ℕ) := Fin ((d+1)*p)

def blockPosition {d p : ℕ} (b : Fin (d+1)) (i : Fin p) : Positions d p :=
  ⟨b.val*p+i.val,by
    have h := Nat.mul_le_mul_right p (Nat.succ_le_of_lt b.isLt)
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left i.isLt _).trans_le h⟩

def blockIndex {d p : ℕ} (hp : 0 < p) (x : Positions d p) : Fin (d+1) :=
  ⟨x.val/p,(Nat.div_lt_iff_lt_mul hp).mpr x.isLt⟩

def periodicLabel {d p : ℕ} (hp : 0 < p) (x : Positions d p) : Fin p :=
  ⟨x.val%p,Nat.mod_lt _ hp⟩

theorem blockIndex_position {d p : ℕ} (hp : 0 < p) (b : Fin (d+1)) (i : Fin p) :
    blockIndex hp (blockPosition b i) = b := by
  apply Fin.ext
  change (b.val*p+i.val)/p = b.val
  rw [mul_comm b.val p,Nat.mul_add_div hp,Nat.div_eq_of_lt i.isLt,Nat.add_zero]

theorem periodicLabel_position {d p : ℕ} (hp : 0 < p) (b : Fin (d+1)) (i : Fin p) :
    periodicLabel hp (blockPosition b i) = i := by
  apply Fin.ext
  change (b.val*p+i.val)%p = i.val
  rw [Nat.mul_add_mod_of_lt i.isLt]

private theorem block_mono {d p : ℕ} (hp : 0 < p) :
    Monotone (blockIndex (d := d) hp) :=
  fun _ _ h => Nat.div_le_div_right h

private theorem lt_iff_lt_block_of_ne {d p : ℕ} (hp : 0 < p) {x y : Positions d p}
    (hne : blockIndex hp x ≠ blockIndex hp y) :
    x < y ↔ blockIndex hp x < blockIndex hp y := by
  constructor
  · exact fun h => lt_of_le_of_ne (block_mono hp h.le) hne
  · exact fun h => lt_of_not_ge (fun hh => h.not_ge (block_mono hp hh))

/-- There is an entire unused block. Each query position in that block
can be inserted at the same relative rank with all saved positions
remaining fixed. -/
theorem exists_shiftable_query {d p : ℕ} (hp : 0 < p)
    (R : Finset (Positions d p)) (hR : R.card ≤ d) :
    ∃ (b : Fin (d+1)) (n : ℕ) (p' : Fin p → (Fin n ↪o Positions d p)) (q : Fin n),
      n ≤ d+1 ∧
      (∀ i, p' i q = blockPosition b i) ∧
      (∀ x ∈ R, ∃ j, ∀ i, p' i j = x) := by
  classical
  let J := R.image (blockIndex hp)
  have hJ : J.card ≤ d := Finset.card_image_le.trans hR
  have hMissing : ∃ b : Fin (d+1), b ∉ J := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h,Finset.card_univ,Fintype.card_fin] at hJ
    omega
  obtain ⟨b,hb⟩ := hMissing
  have hoff (x : Positions d p) (hx : x ∈ R) : blockIndex hp x ≠ b :=
    fun he => hb (he ▸ Finset.mem_image_of_mem _ hx)
  let anchor := blockPosition b ⟨0,hp⟩
  have hAnchor : blockIndex hp anchor = b := blockIndex_position hp b _
  have hnot : anchor ∉ R := fun h => hoff _ h hAnchor
  let support := insert anchor R
  let n := support.card
  let order := support.orderEmbOfFin (show support.card = n from rfl)
  have hmem (i : Fin n) : order i ∈ support := support.orderEmbOfFin_mem rfl i
  have hsource (x : Positions d p) (hx : x ∈ support) : ∃ i, order i = x := by
    have hf : x ∈ Finset.univ.image order := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hx
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hf
    exact ⟨i,he⟩
  let move (i : Fin p) (j : Fin n) := if order j = anchor then blockPosition b i else order j
  have hkeep (i : Fin p) {j : Fin n} (h : order j ≠ anchor) : move i j = order j := if_neg h
  have hmove (i : Fin p) {j : Fin n} (h : order j = anchor) : move i j = blockPosition b i := if_pos h
  have hOld {j : Fin n} (h : order j ≠ anchor) : order j ∈ R :=
    (Finset.mem_insert.mp (hmem j)).resolve_left h
  have hm (i : Fin p) : StrictMono (move i) := by
    intro j k hjk
    have h := order.strictMono hjk
    by_cases hj : order j = anchor
    · have hk : order k ≠ anchor := fun hk => h.ne (hj.trans hk.symm)
      rw [hmove i hj,hkeep i hk]
      have hneq : blockIndex hp (order j) ≠ blockIndex hp (order k) := by
        rw [hj,hAnchor]
        exact (hoff _ (hOld hk)).symm
      have hOldLt := (lt_iff_lt_block_of_ne hp hneq).mp h
      have hNew : blockIndex hp (blockPosition b i) < blockIndex hp (order k) := by
        simpa only [hj,hAnchor,blockIndex_position] using hOldLt
      exact (lt_iff_lt_block_of_ne hp hNew.ne).mpr hNew
    · rw [hkeep i hj]
      by_cases hk : order k = anchor
      · rw [hmove i hk]
        have hneq : blockIndex hp (order j) ≠ blockIndex hp (order k) := by
          rw [hk,hAnchor]
          exact hoff _ (hOld hj)
        have hOldLt := (lt_iff_lt_block_of_ne hp hneq).mp h
        have hNew : blockIndex hp (order j) < blockIndex hp (blockPosition b i) := by
          simpa only [hk,hAnchor,blockIndex_position] using hOldLt
        exact (lt_iff_lt_block_of_ne hp hNew.ne).mpr hNew
      · rw [hkeep i hk]
        exact h
  let φ (i : Fin p) : Fin n ↪o Positions d p :=
    ⟨⟨move i,(hm i).injective⟩,fun {_ _} => (hm i).le_iff_le⟩
  obtain ⟨q,hq⟩ := hsource anchor (Finset.mem_insert_self _ _)
  refine ⟨b,n,φ,q,(Finset.card_insert_le ..).trans (Nat.succ_le_succ hR),fun i => hmove i hq,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := hsource x (Finset.mem_insert_of_mem hx)
  exact ⟨j,fun i => (hkeep i (fun h => hnot (by rw [← h,hj]; exact hx))).trans hj⟩

end CompressionGrid

end LeanPapers.DirectSums.Lists
