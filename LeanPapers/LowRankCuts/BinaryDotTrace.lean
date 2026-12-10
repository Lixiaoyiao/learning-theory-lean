import LeanPapers.LowRankCuts.BinarySampleTrace

/-! A checked binary trace for contractions used in learner matrix updates. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

def dotProductTrace {Ω : Type*} (n : ℕ) (a b : Ω → BinaryFraction n) :
    (m : ℕ) → Samples Ω m → List (RegisterInstruction n)
  | 0, _ => [.load (binaryFractionZero n)]
  | k + 1, z => dotProductTrace n a b k z.2 ++
    [.load (a z.1), .load (b z.1), .arithmetic .mul 1 0, .arithmetic .add 0 3]

theorem dotProductTrace_length {Ω : Type*} (n : ℕ) (a b : Ω → BinaryFraction n)
    (m : ℕ) (z : Samples Ω m) : (dotProductTrace n a b m z).length = 4 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dotProductTrace, List.length_append, ih, List.length_cons, List.length_nil]
    omega

theorem dotProductTrace_reference {Ω : Type*} (n : ℕ) (a b : Ω → BinaryFraction n)
    (ha : ∀ x, (a x).Valid) (hb : ∀ x, (b x).Valid) (m : ℕ) (z : Samples Ω m)
    {D E : ℤ} (hD : 0 < D) (hE : 0 < E) {p q u v : ℕ}
    (hDp : D ≤ (2 : ℤ) ^ p) (hEq : E ≤ (2 : ℤ) ^ q)
    (hac : ∀ x, ClearsDenominator D (a x).interpret) (hbc : ∀ x, ClearsDenominator E (b x).interpret)
    (ham : ∀ x, |(a x).interpret| ≤ (2 : ℚ) ^ u)
    (hbm : ∀ x, |(b x).interpret| ≤ (2 : ℚ) ^ v)
    (hn : p + q + (unsignedBits m + (u + v)) + 1 ≤ n) :
    ∃ rest, rationalReplay (dotProductTrace n a b m z) [] =
      some (.scalar (rationalSampleSum (fun x => (a x).interpret * (b x).interpret) m z) :: rest) ∧
      traceFits (dotProductTrace n a b m z) [] := by
  let g (x : Ω) := (a x).interpret * (b x).interpret
  have hproduct : D * E ≤ (2 : ℤ) ^ (p + q) := by
    rw [pow_add]
    exact mul_le_mul hDp hEq hE.le (by positivity)
  have hgc (x) : ClearsDenominator (D * E) (g x) := (hac x).mul (hbc x)
  have hgm (x) : |g x| ≤ (2 : ℚ) ^ (u + v) := by
    unfold g
    rw [abs_mul, pow_add]
    exact mul_le_mul (ham x) (hbm x) (abs_nonneg _) (by positivity)
  induction m with
  | zero =>
    change ∃ rest, rationalReplay (sampleSumTrace n (fun _ : Ω => binaryFractionZero n) 0 z) [] =
      some (.scalar 0 :: rest) ∧ traceFits (sampleSumTrace n (fun _ : Ω => binaryFractionZero n) 0 z) []
    have hx : 0 < n := by omega
    obtain ⟨hv, hp⟩ := binaryFractionZero_spec hx
    have hstep : rationalRegisterStep (.load (binaryFractionZero n)) [] = some (.scalar 0) := by
      simp only [rationalRegisterStep, if_pos hp, hv]
    have hfit : RationalWordFits n (0 : ℚ) := by
      have hh : (1 : ℕ) < 2 ^ n := one_lt_pow₀ (by decide) hx.ne'
      exact ⟨Nat.zero_lt_of_lt hh, hh⟩
    refine ⟨[], ?_, ⟨.scalar 0, hstep, hfit, trivial⟩⟩
    simp only [sampleSumTrace, rationalReplay, hstep]
    rfl
  | succ m ih =>
    have hbits : unsignedBits m ≤ unsignedBits (m + 1) := unsignedBits_mono (Nat.le_succ m)
    obtain ⟨rest, href, htrace⟩ := ih z.2 (by omega)
    let total := rationalSampleSum g m z.2
    let regs := RationalCell.scalar total :: rest
    have href' : rationalReplay (dotProductTrace n a b m z.2) [] = some regs := href
    let x := (a z.1).interpret
    let y := (b z.1).interpret
    let tail : List (RegisterInstruction n) :=
      [.load (a z.1), .load (b z.1), .arithmetic .mul 1 0, .arithmetic .add 0 3]
    have hloadA : rationalRegisterStep (.load (a z.1)) regs = some (.scalar x) := by
      simp only [rationalRegisterStep, if_pos (ha z.1), x]
    have hloadB : rationalRegisterStep (.load (b z.1)) (.scalar x :: regs) = some (.scalar y) := by
      simp only [rationalRegisterStep, if_pos (hb z.1), y]
    have hmul : rationalRegisterStep (RegisterInstruction.arithmetic (n := n) .mul 1 0)
        (.scalar y :: .scalar x :: regs) = some (.scalar (x * y)) := rfl
    have hadd : rationalRegisterStep (RegisterInstruction.arithmetic (n := n) .add 0 3)
        (.scalar (x * y) :: .scalar y :: .scalar x :: regs) = some (.scalar (x * y + total)) := rfl
    have hfitA : RationalWordFits n x :=
      (rationalEncodingBound_of_common_den hD hDp (hac z.1) (ham z.1)).wordFits_of_le (by omega) (by omega)
    have hfitB : RationalWordFits n y :=
      (rationalEncodingBound_of_common_den hE hEq (hbc z.1) (hbm z.1)).wordFits_of_le (by omega) (by omega)
    have hfitC : RationalWordFits n (x * y) :=
      (rationalEncodingBound_of_common_den (mul_pos hD hE) hproduct (hgc z.1) (hgm z.1)).wordFits_of_le
        (by omega) (by omega)
    have hfitS : RationalWordFits n (x * y + total) :=
      (rationalSampleSum_encoding g (m + 1) z (mul_pos hD hE) hproduct hgc hgm).wordFits_of_le (by omega) hn
    have htail : traceFits tail regs := ⟨.scalar x, hloadA, hfitA, .scalar y, hloadB, hfitB,
      .scalar (x * y), hmul, hfitC, .scalar (x * y + total), hadd, hfitS, trivial⟩
    refine ⟨.scalar (x * y) :: .scalar y :: .scalar x :: regs, ?_,
      traceFits_append _ tail [] regs htrace href' htail⟩
    change rationalReplay (dotProductTrace n a b m z.2 ++ tail) [] = _
    rw [rationalReplay_append, href', Option.bind_some]
    simp only [tail, rationalReplay, hloadA]
    change rationalReplay ([.load (b z.1), .arithmetic .mul 1 0, .arithmetic .add 0 3] :
      List (RegisterInstruction n)) (.scalar x :: regs) = _
    simp only [rationalReplay, hloadB]
    rfl

theorem binaryReplay_dotProduct {Ω : Type*} (n : ℕ) (a b : Ω → BinaryFraction n)
    (ha : ∀ x, (a x).Valid) (hb : ∀ x, (b x).Valid) (m : ℕ) (z : Samples Ω m)
    {D E : ℤ} (hD : 0 < D) (hE : 0 < E) {p q u v : ℕ}
    (hDp : D ≤ (2 : ℤ) ^ p) (hEq : E ≤ (2 : ℤ) ^ q)
    (hac : ∀ x, ClearsDenominator D (a x).interpret) (hbc : ∀ x, ClearsDenominator E (b x).interpret)
    (ham : ∀ x, |(a x).interpret| ≤ (2 : ℚ) ^ u) (hbm : ∀ x, |(b x).interpret| ≤ (2 : ℚ) ^ v)
    (hn : p + q + (unsignedBits m + (u + v)) + 1 ≤ n) :
    let run := binaryReplay (dotProductTrace n a b m z) []
    ∃ answer : BinaryFraction n, ∃ rest : List (BinaryCell n),
      run.value = some (.scalar answer :: rest) ∧ answer.Valid ∧
        answer.interpret = rationalSampleSum (fun x => (a x).interpret * (b x).interpret) m z ∧
        run.gates ≤ (4 * m + 1) * registerInstructionGateBound n := by
  obtain ⟨rest, href, hfit⟩ := dotProductTrace_reference n a b ha hb m z hD hE hDp hEq hac hbc ham hbm hn
  simpa only [dotProductTrace_length] using binaryReplay_scalar _ _ rest href hfit

def mapSamples {X Y : Type*} (f : X → Y) : (m : ℕ) → Samples X m → Samples Y m
  | 0, _ => PUnit.unit
  | m + 1, z => (f z.1, mapSamples f m z.2)

theorem rationalSampleSum_mapSamples {X Y : Type*} (f : Y → ℚ) (g : X → Y) (m : ℕ) (z : Samples X m) :
    rationalSampleSum f m (mapSamples g m z) = rationalSampleSum (f ∘ g) m z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rationalSampleSum, mapSamples, ih, Function.comp_apply]

def finiteCoordinateTape : (m : ℕ) → Samples (Fin m) m
  | 0 => ()
  | m + 1 => (0, mapSamples Fin.succ m (finiteCoordinateTape m))

theorem rationalSampleSum_coordinateTape (m : ℕ) (f : Fin m → ℚ) :
    rationalSampleSum f m (finiteCoordinateTape m) = ∑ i, f i := by
  induction m with
  | zero => simp [rationalSampleSum]
  | succ m ih =>
    change f 0 + rationalSampleSum f m (mapSamples Fin.succ m (finiteCoordinateTape m)) = _
    rw [rationalSampleSum_mapSamples, ih, Fin.sum_univ_succ]
    rfl

/-- The emitted trace computes the same scalar entry as the trainer's
matrix multiplication, including each multiplication and accumulator update. -/
theorem binaryReplay_matrixEntry {a m b n : ℕ} (A : Fin a → Fin m → BinaryFraction n)
    (B : Fin m → Fin b → BinaryFraction n) (i : Fin a) (j : Fin b)
    (ha : ∀ x, (A i x).Valid) (hb : ∀ x, (B x j).Valid)
    {D E : ℤ} (hD : 0 < D) (hE : 0 < E) {p q u v : ℕ}
    (hDp : D ≤ (2 : ℤ) ^ p) (hEq : E ≤ (2 : ℤ) ^ q)
    (hac : ∀ x, ClearsDenominator D (A i x).interpret) (hbc : ∀ x, ClearsDenominator E (B x j).interpret)
    (ham : ∀ x, |(A i x).interpret| ≤ (2 : ℚ) ^ u) (hbm : ∀ x, |(B x j).interpret| ≤ (2 : ℚ) ^ v)
    (hn : p + q + (unsignedBits m + (u + v)) + 1 ≤ n) :
    let run := binaryReplay (dotProductTrace n (A i) (fun x => B x j) m (finiteCoordinateTape m)) []
    ∃ answer : BinaryFraction n, ∃ rest : List (BinaryCell n),
      run.value = some (.scalar answer :: rest) ∧ answer.Valid ∧
        answer.interpret = (Matrix.of (fun i j => (A i j).interpret) *
          Matrix.of (fun i j => (B i j).interpret)) i j ∧
        run.gates ≤ (4 * m + 1) * registerInstructionGateBound n := by
  simpa only [Matrix.mul_apply, Matrix.of_apply, rationalSampleSum_coordinateTape] using
    binaryReplay_dotProduct n (A i) (fun x => B x j) ha hb m (finiteCoordinateTape m)
      hD hE hDp hEq hac hbc ham hbm hn

end LeanPapers.LowRankCuts
