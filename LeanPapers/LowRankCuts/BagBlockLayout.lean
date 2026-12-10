import LeanPapers.LowRankCuts.BagOrdering

/-! Constructing a contiguous variable order from the selected bags. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I]

private def numberOfEarlier (key : I → ℕ) (x : I) : ℕ :=
  (Finset.univ.filter (fun y => key y < key x)).card

private theorem numberOfEarlier_lt (key : I → ℕ) {x y : I} (h : key x < key y) :
    numberOfEarlier key x < numberOfEarlier key y := by
  unfold numberOfEarlier
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro z hz
    have hh := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hh.1, hh.2.trans h⟩
  · intro he
    have hh : x ∈ Finset.univ.filter (fun z => key z < key y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [← he] at hh
    exact (lt_irrefl _ (Finset.mem_filter.mp hh).2).elim

private theorem numberOfEarlier_bound (key : I → ℕ) (x : I) : numberOfEarlier key x < Fintype.card I := by
  change (Finset.univ.filter (fun y => key y < key x)).card < Finset.univ.card
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
  intro he
  have hx : x ∈ (Finset.univ : Finset I) := Finset.mem_univ _
  rw [← he] at hx
  exact lt_irrefl _ (Finset.mem_filter.mp hx).2

private theorem exists_sort_by_key (key : I → ℕ) (hkey : Function.Injective key) :
    ∃ order : I ≃ Fin (Fintype.card I), ∀ x y, key x < key y → (order x).1 < (order y).1 := by
  let rank (x : I) : Fin (Fintype.card I) := ⟨numberOfEarlier key x, numberOfEarlier_bound key x⟩
  have hinj : Function.Injective rank := by
    intro x y h
    have he : numberOfEarlier key x = numberOfEarlier key y := congrArg Fin.val h
    apply hkey
    apply le_antisymm
    · exact le_of_not_gt (fun hn => (numberOfEarlier_lt key hn).ne he.symm)
    · exact le_of_not_gt (fun hn => (numberOfEarlier_lt key hn).ne he)
  have hb : Function.Bijective rank := (Fintype.bijective_iff_injective_and_card rank).mpr ⟨hinj, by simp⟩
  exact ⟨Equiv.ofBijective rank hb, fun _ _ h => numberOfEarlier_lt key h⟩

/-- A deterministic order by block number and original index places each
disjoint bag union in an interval, with all other variables at the end. -/
theorem exists_contiguous_block_order {B : Type*} [Fintype B] (block : B → Finset I)
    (hdisj : ∀ b b', b ≠ b' → Disjoint (block b) (block b')) :
    ∃ order : I ≃ Fin (Fintype.card I),
      (∀ b, contiguousBlock (fun x => (order x).val) (block b)) ∧
      ∀ x y, (∃ b, x ∈ block b) → (¬ ∃ b, y ∈ block b) → (order x).val < (order y).val := by
  let eB := Fintype.equivFin B
  let eI := Fintype.equivFin I
  let g (x : I) : ℕ := if hx : ∃ b, x ∈ block b then (eB hx.choose).val else Fintype.card B
  have hg (x : I) (b : B) : g x = (eB b).val ↔ x ∈ block b := by
    by_cases hx : ∃ b, x ∈ block b
    · have he : ∀ hb : x ∈ block b, hx.choose = b := by
        intro hb
        by_contra hn
        exact Finset.disjoint_left.mp (hdisj hx.choose b hn) hx.choose_spec hb
      simp only [g, dif_pos hx]
      constructor
      · intro h
        have hh : hx.choose = b := eB.injective (Fin.ext h)
        simpa only [hh] using hx.choose_spec
      · intro hb
        rw [he hb]
    · simp only [g, dif_neg hx]
      exact ⟨fun h => ((eB b).isLt.ne h.symm).elim, fun h => (hx ⟨b,h⟩).elim⟩
  let N := Fintype.card I + 1
  let key (x : I) := g x * N + (eI x).val
  have hkey (x y : I) (h : g x < g y) : key x < key y := by
    have hix : (eI x).val < N := Nat.lt_succ_of_lt (eI x).isLt
    calc
      _ < g x*N+N := Nat.add_lt_add_left hix _
      _ = (g x+1)*N := by ring
      _ ≤ g y*N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
      _ ≤ _ := Nat.le_add_right _ _
  have hi : Function.Injective key := by
    intro x y h
    have he : g x = g y := by
      apply le_antisymm
      · exact le_of_not_gt (fun hg => (hkey y x hg).ne h.symm)
      · exact le_of_not_gt (fun hg => (hkey x y hg).ne h)
    change g x*N+(eI x).val = g y*N+(eI y).val at h
    rw [he] at h
    exact eI.injective (Fin.ext (Nat.add_left_cancel h))
  obtain ⟨order, horder⟩ := exists_sort_by_key key hi
  have hgroup (x y : I) (h : g x < g y) : (order x).val < (order y).val :=
    horder x y (hkey x y h)
  refine ⟨order, ?_, ?_⟩
  · intro b u hu v hv x hux hxv
    have hgu := (hg u b).mpr hu
    have hgv := (hg v b).mpr hv
    apply (hg x b).mp
    apply le_antisymm
    · rw [← hgv]
      exact le_of_not_gt (fun hn => (not_lt_of_ge hxv) (hgroup v x hn))
    · rw [← hgu]
      exact le_of_not_gt (fun hn => (not_lt_of_ge hux) (hgroup x u hn))
  · intro x y hx hy
    obtain ⟨b, hb⟩ := hx
    have he := (hg x b).mpr hb
    apply hgroup
    rw [he]
    simpa only [g, dif_neg hy] using (eB b).isLt

end
end LeanPapers.LowRankCuts
