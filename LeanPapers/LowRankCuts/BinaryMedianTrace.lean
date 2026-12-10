import LeanPapers.LowRankCuts.BinaryRetention

/-! Fixed-width block means followed by the learner's exact median sort. -/

namespace LeanPapers.LowRankCuts

def binaryMedian {w : ℕ} (xs : List (BinaryFraction w)) : BinaryWork (BinaryFraction w) :=
  let sorted := binaryMergeSort id xs
  ⟨sorted.value.getD (xs.length / 2) (binaryFractionZero w), sorted.gates⟩

theorem binaryMedian_spec {w : ℕ} (xs : List (BinaryFraction w)) (hw : 0 < w)
    (hv : ∀ x ∈ xs, x.Valid) :
    (binaryMedian xs).value.Valid ∧
      (binaryMedian xs).value.interpret = median 0 (xs.map BinaryFraction.interpret) ∧
      (binaryMedian xs).gates ≤ xs.length ^ 2 * (binaryComparisonGateBound w + 1) := by
  obtain ⟨hz, hzero⟩ := binaryFractionZero_spec hw
  let fallback := binaryFractionZero w
  let cmp (a b : BinaryFraction w) := !(binaryFractionLt b a).value
  let sort := workMergeSort cmp xs
  let vals := xs.mergeSort cmp
  have hc (a b : BinaryFraction w) (ha : a ∈ xs) (hb : b ∈ xs) :
      cmp a b = decide (a.interpret ≤ b.interpret) := by
    have h := (binaryFractionLt_spec b a (hv b hb) (hv a ha)).1
    apply Bool.eq_iff_iff.mpr
    change (! (binaryFractionLt b a).value) = true ↔ _
    rw [Bool.not_eq_true', ← Bool.not_eq_true, h, not_lt, decide_eq_true_iff]
  have hsort : sort.value = vals := (workMergeSort_spec cmp xs).1
  have hvalue : (binaryMedian xs).value = vals.getD (xs.length / 2) fallback := by
    change sort.value.getD _ _ = _
    rw [hsort]
  have hs (y : BinaryFraction w) (hy : y ∈ vals) : y.Valid := hv y (List.mem_mergeSort.mp hy)
  constructor
  · rw [hvalue, List.getD_eq_getElem?_getD]
    cases h : vals[xs.length / 2]? with
    | none => exact hzero
    | some y => exact hs y (List.mem_of_getElem? h)
  · constructor
    · have hm : vals.map BinaryFraction.interpret =
          (xs.map BinaryFraction.interpret).mergeSort (fun a b => decide (a ≤ b)) :=
        List.map_mergeSort (fun a ha b hb => hc a b ha hb)
      rw [hvalue, median, List.length_map, ← hm, ← hz, List.getD_map]
    · exact Nat.mul_le_mul_right _ (workMergeSort_spec cmp xs).2

def binaryMean {Ω : Type*} (n : ℕ) (f : Ω → BinaryFraction n)
    (m : ℕ) (data : Samples Ω m) : BinaryWork (BinaryFraction n) :=
  let run := binaryReplay (sampleMeanTrace n f m data) []
  ⟨(run.value.bind (readBinaryScalar · 0)).getD (binaryFractionZero n), run.gates⟩

def binaryMedianOfMeans {Ω : Type*} (n : ℕ) (f : Ω → BinaryFraction n)
    (m b : ℕ) (z : Samples (Samples Ω m) b) : BinaryWork (BinaryFraction n) :=
  let blocks := sampleValues (binaryMean n f m) b z
  let median := binaryMedian (blocks.map BinaryWork.value)
  ⟨median.value, (blocks.map BinaryWork.gates).sum + median.gates⟩

theorem binaryMedianOfMeans_spec {Ω : Type*} (n : ℕ) (f : Ω → BinaryFraction n)
    (hf : ∀ x, (f x).Valid) {m : ℕ} (hm : 0 < m) (b : ℕ) (z : Samples (Samples Ω m) b)
    {D : ℤ} (hD : 0 < D) {p e : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f x).interpret) (hmag : ∀ x, |(f x).interpret| ≤ (2 : ℚ) ^ e)
    (hw : p + (unsignedBits m + e) + 1 ≤ n) :
    (binaryMedianOfMeans n f m b z).value.Valid ∧
      (binaryMedianOfMeans n f m b z).value.interpret =
        rationalMedianOfMeans (fun x => (f x).interpret) m b z ∧
      (binaryMedianOfMeans n f m b z).gates ≤
        b * ((2 * m + 3) * registerInstructionGateBound n) +
          b ^ 2 * (binaryComparisonGateBound n + 1) := by
  let g := fun x => (f x).interpret
  let blocks := sampleValues (binaryMean n f m) b z
  have hB (data : Samples Ω m) :
      (binaryMean n f m data).value.Valid ∧
      (binaryMean n f m data).value.interpret = rationalSampleMean g m data ∧
      (binaryMean n f m data).gates ≤ (2 * m + 3) * registerInstructionGateBound n := by
    obtain ⟨x, rest, hx, hv, he, hg⟩ := binaryReplay_sampleMean n f hf m hm data hD hcap hclear hmag hw
    have hv' : (binaryMean n f m data).value = x := by
      simp only [binaryMean, hx, Option.bind_some, readBinaryScalar]
      rfl
    exact ⟨hv' ▸ hv, (congrArg BinaryFraction.interpret hv').trans he, hg⟩
  have hb (b : ℕ) (z : Samples (Samples Ω m) b) :
      let L := sampleValues (binaryMean n f m) b z
      (∀ d ∈ L, d.value.Valid) ∧ L.map (fun d => d.value.interpret) =
        sampleValues (rationalSampleMean g m) b z ∧
        (L.map BinaryWork.gates).sum ≤ b * ((2 * m + 3) * registerInstructionGateBound n) := by
    induction b with
    | zero => simp [sampleValues]
    | succ b ih =>
      obtain ⟨hv, he, hg⟩ := hB z.1
      obtain ⟨hvs, hes, hgs⟩ := ih z.2
      simp only [sampleValues, List.mem_cons, List.map_cons, he, hes, List.sum_cons, Nat.succ_mul]
      refine ⟨fun d h => h.elim (fun hh => hh ▸ hv) (hvs d), trivial, ?_⟩
      exact (Nat.add_le_add hg hgs).trans_eq (by ring)
  obtain ⟨hvalid, hval, hcost⟩ := hb b z
  obtain ⟨hv, he, hg⟩ := binaryMedian_spec (blocks.map BinaryWork.value) (by omega)
    (fun x hx => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      exact hvalid d hd)
  refine ⟨hv, ?_, ?_⟩
  · change (binaryMedian (blocks.map BinaryWork.value)).value.interpret = rationalMedianOfMeans g m b z
    rw [he, List.map_map]
    exact congrArg (median 0) hval
  · have hlen : blocks.length = b := sampleValues_length _ _ _
    rw [List.length_map, hlen] at hg
    exact Nat.add_le_add hcost hg

end LeanPapers.LowRankCuts
