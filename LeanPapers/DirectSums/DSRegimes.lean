import LeanPapers.DirectSums.DSCrossRank

/-! Attainment of high cross-rank bounds and elementary label-cap regimes. -/

namespace LeanPapers.DirectSums.DS

/-- Independent active inputs with one extra constant anchor. -/
def anchoredBox (a s : ℕ) : Set (Fin a ⊕ Unit → ℕ) :=
  box (Sum.elim (fun _ : Fin a => s) (fun _ : Unit => 1))

theorem anchoredBox_exact (a s q : ℕ) (hq : 0 < q) (hs : q + 1 ≤ s) :
    Exact (anchoredBox a s) q a := by
  classical
  have hpos : 0 < s := by omega
  constructor
  · exact box_witness _ (fun x => by cases x <;> simp [hpos])
      (⟨Sum.inl, Sum.inl_injective⟩ : Fin a ↪ (Fin a ⊕ Unit))
      (fun _ => hs)
  · intro n h
    obtain ⟨x, rows, hc, hrep⟩ := h
    have hi (i : Fin n) : ∃ j, x i = Sum.inl j := by
      have hcap := hasDim_box_inputCap hc hrep i
      cases hx : x i with
      | inl j => exact ⟨j, rfl⟩
      | inr j =>
        simp only [hx, Sum.elim_inr] at hcap
        omega
    choose y hy using hi
    have hj : Function.Injective y := fun i j eq =>
      x.injective (by rw [hy i, hy j, eq])
    simpa using Fintype.card_le_of_injective y hj

theorem anchoredBox_slice_witness (a s q : ℕ) (hq : 0 < q) (hs : q + 1 ≤ s) :
    HasDim (slice (anchoredBox a s) (.inr ()) 0) q a := by
  apply (anchoredBox_exact a s q hq hs).1.mono
  intro f hf
  have ha : f (.inr ()) < 1 := hf (.inr ())
  exact ⟨hf, by omega⟩

/-- In the high-output regime, the strict bound yields the exact universal
integer upper bound `a+b`. -/
theorem crossRank_high_upper {X Y Z L : Type*} {F : Set (X → Y)} {G : Set (Z → L)}
    {k l q a b : ℕ} (hk : 0 < k) (hl : 0 < l) (hkl : k*l ≤ q)
    (hF : AtMost F k a) (hG : AtMost G l b)
    (hbig : k*l*(a+b+1) ≤ q+1) :
    AtMost (product F G) q (a+b) := by
  by_cases h : 0 < a+b
  · intro m hm
    have hlt := crossRank_product_strict_upper hk hl hkl hF hG h hm
    by_contra hnot
    have hge : a+b+1 ≤ m := by omega
    have hcompare : (q+1)*(a+b) ≤ (a+b+1)*(q+1-k*l) := by
      rw [Nat.mul_sub]
      apply Nat.le_sub_of_add_le
      calc
        (q+1)*(a+b) + (a+b+1)*(k*l) ≤ (q+1)*(a+b) + (q+1) :=
          Nat.add_le_add_left (by simpa [Nat.mul_comm] using hbig) _
        _ = (a+b+1)*(q+1) := by ring
    exact (not_le_of_gt hlt) (hcompare.trans (Nat.mul_le_mul_right _ hge))
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a
    subst b
    simpa using crossRank_product_zero hk hl hkl hF hG

/-- Independent active directions with constant anchors attain `a+b`
in the same high-output regime. -/
theorem crossRank_high_attained {k l q a b : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k*l ≤ q) (hbig : k*l*(a+b+1) ≤ q+1) :
    Exact (anchoredBox a (q+1)) k a ∧ Exact (anchoredBox b (q+1)) l b ∧
      Exact (product (anchoredBox a (q+1)) (anchoredBox b (q+1))) q (a+b) := by
  have hK : k ≤ q := calc
    k = k * 1 := (Nat.mul_one k).symm
    _ ≤ k * l := Nat.mul_le_mul_left k (by omega)
    _ ≤ q := hkl
  have hL : l ≤ q := calc
    l = 1 * l := (Nat.one_mul l).symm
    _ ≤ k * l := Nat.mul_le_mul_right l (by omega)
    _ ≤ q := hkl
  have hQ : 0 < q := hk.trans_le hK
  have hA := anchoredBox_exact a (q+1) k hk (Nat.succ_le_succ hK)
  have hB := anchoredBox_exact b (q+1) l hl (Nat.succ_le_succ hL)
  refine ⟨hA, hB, ?_, crossRank_high_upper hk hl hkl hA.2 hB.2 hbig⟩
  exact (anchoredBox_slice_witness a (q+1) q hQ le_rfl).anchored_product (by omega)
    (anchoredBox_slice_witness b (q+1) q hQ le_rfl)

/-- If the target fiber size exceeds the product of the label caps, no
positive-dimensional witness can exist. -/
theorem product_zero_of_labelCaps {X Y Z L : Type*} {F : Set (X → Y)} {G : Set (Z → L)}
    {A B q : ℕ} (hF : LabelCap F A) (hG : LabelCap G B)
    (hAB : A * B < q + 1) : AtMost (product F G) q 0 := by
  classical
  intro m hm
  cases m with
  | zero => exact le_rfl
  | succ n =>
    obtain ⟨x, rows, hc, hrep⟩ := hm
    let i : Fin (n+1) := 0
    obtain ⟨T, hT, hFt⟩ := hF (x i).1
    obtain ⟨S, hS, hGs⟩ := hG (x i).2
    obtain ⟨v, hv⟩ := hc.nonempty
    obtain ⟨e, he, hrows⟩ := hc.fiber v hv i
    let values (j : Fin (q+1)) := e j i
    have hin (j : Fin (q+1)) : values j ∈ T ×ˢ S := by
      obtain ⟨_, ⟨f, hf, g, hg, rfl⟩, hrepr⟩ := hrep (e j) (hrows j).1
      rw [show values j = (f (x i).1, g (x i).2) from hrepr i]
      exact Finset.mem_product.mpr ⟨hFt f hf, hGs g hg⟩
    let inj (j : Fin (q+1)) : ↥(T ×ˢ S) := ⟨values j, hin j⟩
    have hi : Function.Injective inj := by
      intro j j' h
      apply he
      exact fiber_coord_inj (hrows j).2 (hrows j').2 (congrArg Subtype.val h)
    have hc := Fintype.card_le_of_injective inj hi
    have hlimit : q+1 ≤ T.card * S.card := by simpa using hc
    exact False.elim ((not_lt_of_ge (hlimit.trans (Nat.mul_le_mul hT hS))) hAB)

end LeanPapers.DirectSums.DS

