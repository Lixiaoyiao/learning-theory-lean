import LeanPapers.LowRankCuts.BinarySweepSchedule

/-! Compute the terminal dimension from the prepared spectral rank cap,
and compose the exact prefix and terminal/boost schedule constructors. -/

namespace LeanPapers.LowRankCuts

private def binaryRetainedStep (W : ℕ) (cap current : BinaryWord W) : BinaryWork (BinaryWord W) :=
  let doubled : BinaryWord (W+1) := (false,current)
  let cmp := binarySub (W+1) doubled (binaryZeroExtend W cap) false
  let next := binaryMux cmp.value.2 W (binaryPopHigh W doubled).1 cap
  ⟨next.value,cmp.gates+next.gates⟩

private theorem binaryRetainedStep_spec (W : ℕ) (cap current : BinaryWord W) :
    let out := binaryRetainedStep W cap current
    binaryValue W out.value = min (2*binaryValue W current) (binaryValue W cap) ∧
      out.gates = 7*(W+1)+4*W := by
  let doubled : BinaryWord (W+1) := (false,current)
  let cmp := binarySub (W+1) doubled (binaryZeroExtend W cap) false
  let next := binaryMux cmp.value.2 W (binaryPopHigh W doubled).1 cap
  have hd : binaryValue (W+1) doubled = 2*binaryValue W current := by
    change 0+2*binaryValue W current = _
    exact Nat.zero_add _
  have hCmp : cmp.value.2 = true ↔ 2*binaryValue W current < binaryValue W cap := by
    rw [← hd,← binaryZeroExtend_value W cap]
    exact binarySub_borrow_iff _ _ _
  have hMux := binaryMux_spec cmp.value.2 W (binaryPopHigh W doubled).1 cap
  refine ⟨?_,?_⟩
  · change binaryValue W next.value = _
    rw [show next.value = _ from hMux.1]
    by_cases h : 2*binaryValue W current < binaryValue W cap
    · rw [if_pos (hCmp.mpr h),min_eq_left h.le,binaryPopHigh_mod,hd]
      exact Nat.mod_eq_of_lt (h.trans (binaryValue_lt W cap))
    · rw [if_neg (fun hc => h (hCmp.mp hc)),min_eq_right (le_of_not_gt h)]
  · change cmp.gates+next.gates = _
    rw [show cmp.gates = _ from (binarySub_spec _ _ _ _).2,show next.gates = _ from hMux.2]

/-- The exact retained prefix dimensions use saturating doubling with a
single extra bit for the comparison, so a small cap never requires a
register sized to store an uncapped exponential. -/
def binaryRetainedDimension (W : ℕ) (cap : BinaryWord W) : ℕ → BinaryWork (BinaryWord W)
  | 0 => ⟨binaryEncode W 1,0⟩
  | j+1 =>
    let prev := binaryRetainedDimension W cap j
    let next := binaryRetainedStep W cap prev.value
    ⟨next.value,prev.gates+next.gates⟩

theorem binaryRetainedDimension_spec (W : ℕ) (cap : BinaryWord W)
    (hcap : 0 < binaryValue W cap) (j : ℕ) :
    let out := binaryRetainedDimension W cap j
    binaryValue W out.value = retainedDimension (binaryValue W cap) j ∧
      out.gates = j*(7*(W+1)+4*W) := by
  induction j with
  | zero =>
    exact ⟨binaryEncode_value W 1 ((Nat.succ_le_of_lt hcap).trans_lt (binaryValue_lt W cap)),by simp [binaryRetainedDimension]⟩
  | succ j ih =>
    let prev := binaryRetainedDimension W cap j
    let next := binaryRetainedStep W cap prev.value
    obtain ⟨hv,hg⟩ := ih
    obtain ⟨hn,hng⟩ := binaryRetainedStep_spec W cap prev.value
    refine ⟨?_,?_⟩
    · change binaryValue W next.value = _
      rw [show binaryValue W next.value = _ from hn,hv,retainedDimension]
    · change prev.gates+next.gates = _
      rw [show prev.gates = _ from hg,show next.gates = _ from hng]
      ring

def binaryTerminalDimension (W : ℕ) (cap : BinaryWord W) (j : ℕ) : BinaryWork (BinaryWord (W+1)) :=
  let out := binaryRetainedDimension W cap j
  ⟨(false,out.value),out.gates⟩

theorem binaryTerminalDimension_spec (W : ℕ) (cap : BinaryWord W)
    (hcap : 0 < binaryValue W cap) (j : ℕ) :
    let out := binaryTerminalDimension W cap j
    binaryValue (W+1) out.value = 2*retainedDimension (binaryValue W cap) j ∧
      out.gates = j*(7*(W+1)+4*W) := by
  obtain ⟨hv,hg⟩ := binaryRetainedDimension_spec W cap hcap j
  refine ⟨?_,hg⟩
  change 0+2*binaryValue W (binaryRetainedDimension W cap j).value = _
  rw [hv,zero_add]


end LeanPapers.LowRankCuts
