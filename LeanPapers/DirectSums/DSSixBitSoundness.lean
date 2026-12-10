import LeanPapers.DirectSums.DSSixCircuits
import LeanPapers.DirectSums.DSMixedTagGeometry

/-! Relate six-coordinate Boolean checks to the actual finite trace. -/

namespace LeanPapers.DirectSums.DS

def packBits {n : ℕ} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem getLsbD_packBits {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (packBits f).getLsbD i = f i := by
  unfold packBits
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]

def decodeSix (i : Fin 64) (j : Fin 6) : Bool := i.val.testBit j

theorem decodeSix_pack (w : Fin 6 → Bool) : decodeSix (packBits w).toFin = w := by
  funext i
  exact getLsbD_packBits w i

theorem decodeSix_injective : Function.Injective decodeSix := by
  intro a b h
  have hh : BitVec.ofFin (w := 6) a = BitVec.ofFin (w := 6) b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact congrFun h ⟨i,hi⟩
  exact congrArg BitVec.toFin hh

noncomputable def sixTraceMask (W : Finset (Fin 6 → Bool)) : BitVec 64 :=
  packBits (fun i => decide (decodeSix i ∈ W))

theorem sixTraceMask_bit {W : Finset (Fin 6 → Bool)} (i : Fin 64) :
    (sixTraceMask W).getLsbD i = true ↔ decodeSix i ∈ W := by
  unfold sixTraceMask
  simp only [getLsbD_packBits,decide_eq_true_eq]

theorem sixTraceMask_ne_zero {W : Finset (Fin 6 → Bool)} (hW : W.Nonempty) : sixTraceMask W ≠ 0#64 := by
  obtain ⟨w,hw⟩ := hW
  let i : Fin 64 := (packBits w).toFin
  have hi : (sixTraceMask W).getLsbD i = true := (sixTraceMask_bit i).mpr (decodeSix_pack w ▸ hw)
  intro he
  rw [he] at hi
  simp at hi

def sixFlip (w : Fin 6 → Bool) (j : Fin 6) : Fin 6 → Bool := Function.update w j (!(w j))

private def sixIndexFlip (i : Fin 64) (j : Fin 6) : Fin 64 :=
  (BitVec.ofFin (w := 6) i ^^^ BitVec.ofNat 6 (2^j.val)).toFin

private theorem decodeSix_indexFlip (i : Fin 64) (j : Fin 6) :
    decodeSix (sixIndexFlip i j) = sixFlip (decodeSix i) j := by
  funext k
  change (BitVec.ofFin (w := 6) i ^^^ BitVec.ofNat 6 (2^j.val)).getLsbD k = _
  rw [BitVec.getLsbD_xor,BitVec.getLsbD_ofNat,Nat.testBit_two_pow]
  by_cases h : k = j
  · subst k
    cases hv : decodeSix i j <;> simp [sixFlip,decodeSix] at hv ⊢
  · have hn : k.val ≠ j.val := fun he => h (Fin.ext he)
    simp [sixFlip,Function.update_of_ne h, Ne.symm hn, decodeSix]

private def swapLower (j : Fin 6) : BitVec 64 :=
  match j.val with
  | 0 => 0x5555555555555555#64
  | 1 => 0x3333333333333333#64
  | 2 => 0x0f0f0f0f0f0f0f0f#64
  | 3 => 0x00ff00ff00ff00ff#64
  | 4 => 0x0000ffff0000ffff#64
  | _ => 0x00000000ffffffff#64

private theorem sixSwap_formula (j : Fin 6) (v : BitVec 64) :
    sixSwap j v = sixSwapMask (2^j.val) (swapLower j) v := by fin_cases j <;> rfl

set_option maxRecDepth 4000 in
private theorem swapLow_arithmetic : ∀ (j : Fin 6) (i : Fin 64),
    let d := 2^j.val
    (swapLower j).getLsbD i = !(decodeSix i j) ∧
    (!decide (i.val < d) && (swapLower j).getLsbD (i.val-d)) = decodeSix i j ∧
    (sixIndexFlip i j).val = (if decodeSix i j then i.val-d else i.val+d) := by decide

theorem sixSwap_bit (j : Fin 6) (v : BitVec 64) (i : Fin 64) :
    (sixSwap j v).getLsbD i = v.getLsbD (sixIndexFlip i j) := by
  rw [sixSwap_formula]
  unfold sixSwapMask
  simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or,
    i.isLt,decide_true,Bool.true_and]
  obtain ⟨h₁,h₂,h₃⟩ := swapLow_arithmetic j i
  let off := 2^j.val
  have he : (!decide (i.val<off) && (v.getLsbD (i.val-off) && (swapLower j).getLsbD (i.val-off))) =
      ((!decide (i.val<off) && (swapLower j).getLsbD (i.val-off)) && v.getLsbD (i.val-off)) := by ac_rfl
  dsimp only [off] at he
  rw [he,h₁,h₂,h₃]
  cases decodeSix i j
  · simp [Nat.add_comm]
  · simp only [Bool.true_and,Bool.not_true,Bool.and_false,Bool.or_false,if_true]

theorem sixSwap_trace_bit (j : Fin 6) (W : Finset (Fin 6 → Bool)) (i : Fin 64) :
    (sixSwap j (sixTraceMask W)).getLsbD i = true ↔ sixFlip (decodeSix i) j ∈ W := by
  rw [sixSwap_bit,sixTraceMask_bit,decodeSix_indexFlip]

theorem mem_activeDirections_iff_sixFlip {W : Finset (Fin 6 → Bool)} {w : Fin 6 → Bool} {j : Fin 6}
    (hw : w ∈ W) :
    j ∈ activeDirections W w ↔ sixFlip w j ∈ W := by
  rw [mem_activeDirections_iff_neighbor hw]
  constructor
  · rintro ⟨v,hv,hne,hOff⟩
    have h : v = sixFlip w j := by
      funext i
      by_cases hij : i = j
      · subst i
        cases hw : w j <;> cases hb : v j <;> simp [sixFlip, hw, hb] at hne ⊢
      · exact (hOff i hij).trans (Function.update_of_ne hij _ _).symm
    exact h ▸ hv
  · intro h
    refine ⟨_,h,?_,fun i hi => Function.update_of_ne hi _ _⟩
    cases hb : w j <;> simp [sixFlip,hb]

private def sixTestThree (a : Fin 6 → Bool) : Bool :=
  ((a 0 && a 1 && a 2) ||
    ((a 0 && a 1 && a 3) ||
    ((a 0 && a 1 && a 4) ||
    ((a 0 && a 1 && a 5) ||
    ((a 0 && a 2 && a 3) ||
    ((a 0 && a 2 && a 4) ||
    ((a 0 && a 2 && a 5) ||
    ((a 0 && a 3 && a 4) ||
    ((a 0 && a 3 && a 5) ||
    ((a 0 && a 4 && a 5) ||
    ((a 1 && a 2 && a 3) ||
    ((a 1 && a 2 && a 4) ||
    ((a 1 && a 2 && a 5) ||
    ((a 1 && a 3 && a 4) ||
    ((a 1 && a 3 && a 5) ||
    ((a 1 && a 4 && a 5) ||
    ((a 2 && a 3 && a 4) ||
    ((a 2 && a 3 && a 5) ||
    ((a 2 && a 4 && a 5) ||
    ((a 3 && a 4 && a 5) ||
    false))))))))))))))))))))

private theorem sixTestThree_card : ∀ (a : Fin 6 → Bool), sixTestThree a = true ↔
    3 ≤ (Finset.univ.filter (fun j => a j = true)).card := by decide

theorem sixAtLeastThree_trace_bit (W : Finset (Fin 6 → Bool)) (i : Fin 64) (hi : decodeSix i ∈ W) :
    (sixAtLeastThree (sixTraceMask W)).getLsbD i = true ↔ 3 ≤ (activeDirections W (decodeSix i)).card := by
  simp only [sixAtLeastThree,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_zero]
  change sixTestThree (fun j => (sixSwap j (sixTraceMask W)).getLsbD i) = true ↔ _
  rw [sixTestThree_card]
  have e : (Finset.univ.filter (fun j => (sixSwap j (sixTraceMask W)).getLsbD i = true)) =
      activeDirections W (decodeSix i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,sixSwap_trace_bit,mem_activeDirections_iff_sixFlip hi]
  rw [e]

theorem sixTraceMask_atLeastThree (W : Finset (Fin 6 → Bool))
    (h : ∀ w ∈ W, 3 ≤ (activeDirections W w).card) :
    sixTraceMask W &&& sixAtLeastThree (sixTraceMask W) = sixTraceMask W := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 64 := ⟨j,hj⟩
  change (sixTraceMask W &&& sixAtLeastThree (sixTraceMask W)).getLsbD i = (sixTraceMask W).getLsbD i
  cases hw : (sixTraceMask W).getLsbD i with
  | false => simp only [BitVec.getLsbD_and,hw,Bool.false_and]
  | true =>
    have he := (sixTraceMask_bit i).mp hw
    simp only [BitVec.getLsbD_and,hw,Bool.true_and,(sixAtLeastThree_trace_bit W i he).mpr (h _ he)]

private def sixTestFour (a : Fin 6 → Bool) : Bool :=
  ((a 0 && a 1 && a 2 && a 3) ||
    ((a 0 && a 1 && a 2 && a 4) ||
    ((a 0 && a 1 && a 2 && a 5) ||
    ((a 0 && a 1 && a 3 && a 4) ||
    ((a 0 && a 1 && a 3 && a 5) ||
    ((a 0 && a 1 && a 4 && a 5) ||
    ((a 0 && a 2 && a 3 && a 4) ||
    ((a 0 && a 2 && a 3 && a 5) ||
    ((a 0 && a 2 && a 4 && a 5) ||
    ((a 0 && a 3 && a 4 && a 5) ||
    ((a 1 && a 2 && a 3 && a 4) ||
    ((a 1 && a 2 && a 3 && a 5) ||
    ((a 1 && a 2 && a 4 && a 5) ||
    ((a 1 && a 3 && a 4 && a 5) ||
    ((a 2 && a 3 && a 4 && a 5) ||
    false)))))))))))))))

private theorem sixTestFour_card : ∀ (a : Fin 6 → Bool), sixTestFour a = true ↔
    4 ≤ (Finset.univ.filter (fun j => a j = true)).card := by decide

theorem sixAtLeastFour_trace_bit (W : Finset (Fin 6 → Bool)) (i : Fin 64) (hi : decodeSix i ∈ W) :
    (sixAtLeastFour (sixTraceMask W)).getLsbD i = true ↔ 4 ≤ (activeDirections W (decodeSix i)).card := by
  simp only [sixAtLeastFour,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_zero]
  change sixTestFour (fun j => (sixSwap j (sixTraceMask W)).getLsbD i) = true ↔ _
  rw [sixTestFour_card]
  have e : (Finset.univ.filter (fun j => (sixSwap j (sixTraceMask W)).getLsbD i = true)) =
      activeDirections W (decodeSix i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,sixSwap_trace_bit,mem_activeDirections_iff_sixFlip hi]
  rw [e]

theorem sixTraceMask_atLeastFour (W : Finset (Fin 6 → Bool))
    (h : ∀ w ∈ W, 4 ≤ (activeDirections W w).card) :
    sixTraceMask W &&& sixAtLeastFour (sixTraceMask W) = sixTraceMask W := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 64 := ⟨j,hj⟩
  change (sixTraceMask W &&& sixAtLeastFour (sixTraceMask W)).getLsbD i = (sixTraceMask W).getLsbD i
  cases hw : (sixTraceMask W).getLsbD i with
  | false => simp only [BitVec.getLsbD_and,hw,Bool.false_and]
  | true =>
    have he := (sixTraceMask_bit i).mp hw
    simp only [BitVec.getLsbD_and,hw,Bool.true_and,(sixAtLeastFour_trace_bit W i he).mpr (h _ he)]

end LeanPapers.DirectSums.DS
