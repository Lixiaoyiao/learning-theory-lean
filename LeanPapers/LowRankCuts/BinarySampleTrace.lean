import LeanPapers.LowRankCuts.BinaryMachineTrace

/-! A width-certified register trace for the learner's sampled block sums. -/

namespace LeanPapers.LowRankCuts

theorem rationalReplay_append {n : ℕ} (a b : List (RegisterInstruction n)) (regs : List RationalCell) :
    rationalReplay (a ++ b) regs = (rationalReplay a regs).bind (rationalReplay b) := by
  induction a generalizing regs with
  | nil => rfl
  | cons i a ih =>
    cases hn : rationalRegisterStep i regs with
    | none => simp [rationalReplay, hn]
    | some v => simp [rationalReplay, hn, ih]

theorem traceFits_append {n : ℕ} (a b : List (RegisterInstruction n)) (regs mid : List RationalCell)
    (ha : traceFits a regs) (hm : rationalReplay a regs = some mid) (hb : traceFits b mid) :
    traceFits (a ++ b) regs := by
  induction a generalizing regs with
  | nil =>
    have h : regs = mid := Option.some.inj hm
    exact h ▸ hb
  | cons i a ih =>
    obtain ⟨v, hv, hfit, hrest⟩ := ha
    change rationalReplay (i :: a) regs = some mid at hm
    simp only [rationalReplay, hv] at hm
    exact ⟨v, hv, hfit, ih (v :: regs) hrest hm⟩

theorem unsignedBits_mono {m n : ℕ} (h : m ≤ n) : unsignedBits m ≤ unsignedBits n :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem RationalWordFits.mono {m n : ℕ} {x : ℚ} (h : RationalWordFits m x) (hm : m ≤ n) :
    RationalWordFits n x := by
  have hp : (2 : ℕ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by decide) hm
  exact ⟨h.1.trans_le hp, h.2.trans_le hp⟩

theorem RationalEncodingBound.wordFits_of_le {p q n : ℕ} {x : ℚ}
    (h : RationalEncodingBound p q x) (hp : p + 1 ≤ n) (hq : q + 1 ≤ n) :
    RationalWordFits n x := by
  have hs (a : ℕ) : (2 : ℕ) ^ a < 2 ^ (a + 1) := by
    rw [pow_succ]
    have hh : (0 : ℕ) < 2 ^ a := by positivity
    omega
  exact ⟨(h.2.trans_lt (hs q)).trans_le (pow_le_pow_right₀ (by decide) hq),
    (h.1.trans_lt (hs p)).trans_le (pow_le_pow_right₀ (by decide) hp)⟩

def sampleSumTrace {Ω : Type*} (n : ℕ) (f : Ω → BinaryFraction n) :
    (m : ℕ) → Samples Ω m → List (RegisterInstruction n)
  | 0, _ => [.load (binaryFractionZero n)]
  | k + 1, z =>
    sampleSumTrace n f k z.2 ++ [.load (f z.1), .arithmetic .add 0 1]

theorem sampleSumTrace_length {Ω : Type*} (n : ℕ) (f : Ω → BinaryFraction n)
    (m : ℕ) (z : Samples Ω m) : (sampleSumTrace n f m z).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sampleSumTrace, List.length_append, ih, List.length_cons, List.length_nil]
    omega

theorem sampleSumTrace_reference {Ω : Type*} (n : ℕ) (f : Ω → BinaryFraction n)
    (hf : ∀ x, (f x).Valid) (m : ℕ) (z : Samples Ω m)
    {D : ℤ} (hD : 0 < D) {p b : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f x).interpret)
    (hmag : ∀ x, |(f x).interpret| ≤ (2 : ℚ) ^ b) (hn : p + (unsignedBits m + b) + 1 ≤ n) :
    ∃ rest, rationalReplay (sampleSumTrace n f m z) [] =
      some (.scalar (rationalSampleSum (fun x => (f x).interpret) m z) :: rest) ∧
      traceFits (sampleSumTrace n f m z) [] := by
  let g (x : Ω) := (f x).interpret
  have hn₀ : 0 < n := by omega
  have hzero : RationalWordFits n (0 : ℚ) := by
    have hp : (1 : ℕ) < 2 ^ n := one_lt_pow₀ (by decide) hn₀.ne'
    simp [RationalWordFits, hp, hp.pos]
  induction m with
  | zero =>
    obtain ⟨hv, hp⟩ := binaryFractionZero_spec hn₀
    have hstep : rationalRegisterStep (.load (binaryFractionZero n)) [] = some (.scalar 0) := by
      simp only [rationalRegisterStep, if_pos hp, hv]
    refine ⟨[], ?_, ⟨.scalar 0, hstep, hzero, trivial⟩⟩
    simp only [sampleSumTrace, rationalReplay, hstep, rationalSampleSum]
    rfl
  | succ m ih =>
    have hbits : unsignedBits m ≤ unsignedBits (m + 1) := unsignedBits_mono (Nat.le_succ _)
    obtain ⟨rest, hv, ht⟩ := ih z.2 (by omega)
    let total := rationalSampleSum g m z.2
    let a := f z.1
    let regs := RationalCell.scalar total :: rest
    have hv' : rationalReplay (sampleSumTrace n f m z.2) [] = some regs := hv
    have hload : rationalRegisterStep (.load a) regs = some (.scalar a.interpret) := by
      simp only [rationalRegisterStep, if_pos (hf z.1), a]
    have hsum : rationalRegisterStep (RegisterInstruction.arithmetic (n := n) .add 0 1)
        (.scalar a.interpret :: regs) = some (.scalar (a.interpret + total)) := by rfl
    have hfitA : RationalWordFits n a.interpret :=
      (rationalEncodingBound_of_common_den hD hcap (hclear z.1) (hmag z.1)).wordFits_of_le
        (by omega) (by omega)
    have hfitSum : RationalWordFits n (a.interpret + total) := by
      have hq := rationalSampleSum_encoding g (m + 1) z hD hcap hclear hmag
      exact hq.wordFits_of_le (by omega) hn
    let tail : List (RegisterInstruction n) := [.load a, .arithmetic .add 0 1]
    have htail : traceFits tail regs := ⟨.scalar a.interpret, hload, hfitA,
      .scalar (a.interpret + total), hsum, hfitSum, trivial⟩
    refine ⟨.scalar a.interpret :: regs, ?_, traceFits_append _ tail [] regs ht hv' htail⟩
    change rationalReplay (sampleSumTrace n f m z.2 ++ tail) [] = _
    rw [rationalReplay_append, hv', Option.bind_some]
    simp only [tail, rationalReplay, hload]
    rfl

theorem binaryReplay_scalar {n : ℕ} (ops : List (RegisterInstruction n)) (x : ℚ)
    (refs : List RationalCell) (href : rationalReplay ops [] = some (.scalar x :: refs))
    (hfit : traceFits ops []) :
    let run := binaryReplay ops []
    ∃ answer : BinaryFraction n, ∃ rest : List (BinaryCell n),
      run.value = some (.scalar answer :: rest) ∧ answer.Valid ∧
        answer.interpret = x ∧ run.gates ≤ ops.length * registerInstructionGateBound n := by
  have hv : ∀ a ∈ ([] : List (BinaryCell n)), a.Valid := by simp
  obtain ⟨out, hout, he, hvalid, hgate⟩ := binaryReplay_complete ops [] hv hfit
  have hs : (.scalar x :: refs) = out.map BinaryCell.erase := Option.some.inj (href.symm.trans he)
  cases out with
  | nil => simp at hs
  | cons hd rest =>
    have hfirst : RationalCell.scalar x = hd.erase := (List.cons.inj hs).1
    cases hd with
    | flag flag => cases hfirst
    | scalar answer =>
      exact ⟨answer, rest, hout, hvalid _ List.mem_cons_self, RationalCell.scalar.inj hfirst.symm, hgate⟩

/-- Executes the actual block sum with the width certified from its inputs. -/
theorem binaryReplay_sampleSum {Ω : Type*} (n : ℕ) (f : Ω → BinaryFraction n)
    (hf : ∀ x, (f x).Valid) (m : ℕ) (z : Samples Ω m)
    {D : ℤ} (hD : 0 < D) {p b : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f x).interpret)
    (hmag : ∀ x, |(f x).interpret| ≤ (2 : ℚ) ^ b) (hn : p + (unsignedBits m + b) + 1 ≤ n) :
    let run := binaryReplay (sampleSumTrace n f m z) []
    ∃ answer : BinaryFraction n, ∃ rest : List (BinaryCell n),
      run.value = some (.scalar answer :: rest) ∧ answer.Valid ∧
        answer.interpret = rationalSampleSum (fun x => (f x).interpret) m z ∧
        run.gates ≤ (2 * m + 1) * registerInstructionGateBound n := by
  obtain ⟨refs, href, hfit⟩ := sampleSumTrace_reference n f hf m z hD hcap hclear hmag hn
  simpa only [sampleSumTrace_length] using binaryReplay_scalar _ _ refs href hfit

def binaryNaturalLiteral (n m : ℕ) : BinaryFraction n :=
  ⟨false, binaryEncode n m, binaryEncode n 1⟩

theorem binaryNaturalLiteral_spec {n m : ℕ} (hn : 0 < n) (hm : m < 2 ^ n) :
    (binaryNaturalLiteral n m).Valid ∧ (binaryNaturalLiteral n m).interpret = (m : ℚ) := by
  have hp : 1 < (2 : ℕ) ^ n := one_lt_pow₀ (by decide) hn.ne'
  unfold binaryNaturalLiteral BinaryFraction.Valid BinaryFraction.interpret
  rw [binaryEncode_value n m hm, binaryEncode_value n 1 hp]
  norm_num

def sampleMeanTrace {Ω : Type*} (n : ℕ) (f : Ω → BinaryFraction n)
    (m : ℕ) (z : Samples Ω m) : List (RegisterInstruction n) :=
  sampleSumTrace n f m z ++ [.load (binaryNaturalLiteral n m), .arithmetic .div 1 0]

theorem sampleMeanTrace_length {Ω : Type*} (n : ℕ) (f : Ω → BinaryFraction n)
    (m : ℕ) (z : Samples Ω m) : (sampleMeanTrace n f m z).length = 2 * m + 3 := by
  simp only [sampleMeanTrace, List.length_append, sampleSumTrace_length, List.length_cons,
    List.length_nil, Nat.add_assoc]

theorem sampleMeanTrace_reference {Ω : Type*} (n : ℕ) (f : Ω → BinaryFraction n)
    (hf : ∀ x, (f x).Valid) (m : ℕ) (hm : 0 < m) (z : Samples Ω m)
    {D : ℤ} (hD : 0 < D) {p b : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f x).interpret)
    (hmag : ∀ x, |(f x).interpret| ≤ (2 : ℚ) ^ b) (hn : p + (unsignedBits m + b) + 1 ≤ n) :
    ∃ rest, rationalReplay (sampleMeanTrace n f m z) [] =
      some (.scalar (rationalSampleMean (fun x => (f x).interpret) m z) :: rest) ∧
      traceFits (sampleMeanTrace n f m z) [] := by
  let g (x : Ω) := (f x).interpret
  let total := rationalSampleSum g m z
  obtain ⟨refs, href, hfit⟩ := sampleSumTrace_reference n f hf m z hD hcap hclear hmag hn
  let regs := RationalCell.scalar total :: refs
  have hv : rationalReplay (sampleSumTrace n f m z) [] = some regs := href
  have hn₀ : 0 < n := by omega
  have hmp : m < 2 ^ n := (unsignedBits_spec m).trans_le (pow_le_pow_right₀ (by decide) (by omega))
  obtain ⟨hpos, hval⟩ := binaryNaturalLiteral_spec hn₀ hmp
  have hload : rationalRegisterStep (.load (binaryNaturalLiteral n m)) regs = some (.scalar m) := by
    simp only [rationalRegisterStep, if_pos hpos, hval]
  have hdiv : rationalRegisterStep (RegisterInstruction.arithmetic (n := n) .div 1 0)
      (.scalar (m : ℚ) :: regs) = some (.scalar (total / m)) := by rfl
  have hfitsNum : RationalWordFits n (m : ℚ) := by
    have hh : 1 < (2 : ℕ) ^ n := one_lt_pow₀ (by decide) hn₀.ne'
    simp [RationalWordFits, hmp, hh]
  have hfitsMean : RationalWordFits n (total / m) :=
    (rationalSampleMean_encoding g hm z hD hcap hclear hmag).wordFits_of_le (by omega) (by omega)
  let tail : List (RegisterInstruction n) := [.load (binaryNaturalLiteral n m), .arithmetic .div 1 0]
  have htail : traceFits tail regs :=
    ⟨.scalar (m : ℚ), hload, hfitsNum, .scalar (total / m), hdiv, hfitsMean, trivial⟩
  refine ⟨.scalar (m : ℚ) :: regs, ?_, traceFits_append _ tail [] regs hfit hv htail⟩
  change rationalReplay (sampleSumTrace n f m z ++ tail) [] = _
  rw [rationalReplay_append, hv, Option.bind_some]
  simp only [tail, rationalReplay, hload]
  rfl

/-- This trace includes the division used to form each of the learner's
actual block means. Every intermediate register has the same fixed width. -/
theorem binaryReplay_sampleMean {Ω : Type*} (n : ℕ) (f : Ω → BinaryFraction n)
    (hf : ∀ x, (f x).Valid) (m : ℕ) (hm : 0 < m) (z : Samples Ω m)
    {D : ℤ} (hD : 0 < D) {p b : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f x).interpret)
    (hmag : ∀ x, |(f x).interpret| ≤ (2 : ℚ) ^ b) (hn : p + (unsignedBits m + b) + 1 ≤ n) :
    let run := binaryReplay (sampleMeanTrace n f m z) []
    ∃ answer : BinaryFraction n, ∃ rest : List (BinaryCell n),
      run.value = some (.scalar answer :: rest) ∧ answer.Valid ∧
        answer.interpret = rationalSampleMean (fun x => (f x).interpret) m z ∧
        run.gates ≤ (2 * m + 3) * registerInstructionGateBound n := by
  obtain ⟨refs, href, hfit⟩ := sampleMeanTrace_reference n f hf m hm z hD hcap hclear hmag hn
  simpa only [sampleMeanTrace_length] using binaryReplay_scalar _ _ refs href hfit

end LeanPapers.LowRankCuts
