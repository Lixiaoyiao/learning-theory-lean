import LeanPapers.LowRankCuts.BinaryFractionKernel

/-! Binary powering uses a fixed accumulator wide enough for every intermediate product. -/

namespace LeanPapers.LowRankCuts

private def binaryPowerAtWidth (W b : ℕ) (x : BinaryWord b) : ℕ → BinaryWork (BinaryWord W)
  | 0 => ⟨binaryEncode W 1, 0⟩
  | j + 1 =>
    let a := binaryPowerAtWidth W b x j
    let p := binaryMul W a.value b x
    ⟨p.value, a.gates + p.gates⟩

private theorem binaryPowerAtWidth_spec (W b : ℕ) (x : BinaryWord b) (j : ℕ)
    (h : ∀ k ≤ j, binaryValue b x ^ k < 2 ^ W) :
    let out := binaryPowerAtWidth W b x j
    binaryValue W out.value = binaryValue b x ^ j ∧ out.gates = 6*W*b*j := by
  induction j with
  | zero =>
    have h₀ : 1 < 2 ^ W := by simpa using h 0 le_rfl
    simp [binaryPowerAtWidth, binaryEncode_value _ _ h₀]
  | succ j ih =>
    let a := binaryPowerAtWidth W b x j
    let p := binaryMul W a.value b x
    obtain ⟨ha,hag⟩ := ih (fun k hk => h k (Nat.le_succ_of_le hk))
    obtain ⟨hp,hpg⟩ := binaryMul_spec W a.value b x
    change binaryValue W p.value = binaryValue b x ^ (j+1) ∧
      a.gates+p.gates = 6*W*b*(j+1)
    change binaryValue W a.value = binaryValue b x ^ j at ha
    change a.gates = 6*W*b*j at hag
    change binaryValue W p.value = (binaryValue b x * binaryValue W a.value) % 2^W at hp
    change p.gates = 6*W*b at hpg
    rw [hp,ha,← pow_succ',Nat.mod_eq_of_lt (h _ le_rfl),hag,hpg,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

/-- One extra high bit accommodates the literal one, including a zero-width base. -/
def binaryPowerWidth (b j : ℕ) : ℕ := 1+b*j

def binaryNaturalPower (b : ℕ) (x : BinaryWord b) (j : ℕ) :
    BinaryWork (BinaryWord (binaryPowerWidth b j)) :=
  binaryPowerAtWidth (binaryPowerWidth b j) b x j

theorem binaryNaturalPower_spec (b : ℕ) (x : BinaryWord b) (j : ℕ) :
    let W := binaryPowerWidth b j
    let out := binaryNaturalPower b x j
    binaryValue W out.value = binaryValue b x ^ j ∧ out.gates = 6*W*b*j := by
  apply binaryPowerAtWidth_spec
  intro k hk
  have hpow := Nat.pow_le_pow_left (binaryValue_lt b x).le k
  rw [← pow_mul] at hpow
  refine hpow.trans_lt ?_
  have hmul := Nat.mul_le_mul_left b hk
  have hlt : b*k < binaryPowerWidth b j := by unfold binaryPowerWidth; omega
  exact Nat.pow_lt_pow_right (by decide) hlt

/-- Powering uses two unsigned product accumulators. The exponent is fixed
when laying out the circuit, so its parity only selects a sign wire. -/
def binaryFractionPower {b : ℕ} (f : BinaryFraction b) (j : ℕ) :
    BinaryWork (BinaryFraction (binaryPowerWidth b j)) :=
  let num := binaryNaturalPower b f.numerator j
  let den := binaryNaturalPower b f.denominator j
  ⟨⟨if j%2=1 then f.negative else false,num.value,den.value⟩,num.gates+den.gates⟩

theorem binaryFractionPower_spec {b : ℕ} (f : BinaryFraction b) (j : ℕ)
    (hvalid : f.Valid) :
    let out := binaryFractionPower f j
    out.value.interpret = f.interpret ^ j ∧ out.value.Valid ∧
      out.gates = 12*binaryPowerWidth b j*b*j := by
  let num := binaryNaturalPower b f.numerator j
  let den := binaryNaturalPower b f.denominator j
  obtain ⟨hn,hng⟩ := binaryNaturalPower_spec b f.numerator j
  obtain ⟨hd,hdg⟩ := binaryNaturalPower_spec b f.denominator j
  refine ⟨?_,?_,?_⟩
  · let sign : ℚ := if (if j%2=1 then f.negative else false) then -1 else 1
    have hs : sign = (if f.negative then (-1:ℚ) else 1)^j := by
      cases hsign : f.negative
      · by_cases hj : j%2=1 <;> simp [sign,hsign,hj]
      · rcases Nat.even_or_odd j with he | ho
        · have hj : j%2 ≠ 1 := by rw [Nat.even_iff.mp he]; decide
          simp [sign,hj,he.neg_pow]
        · simp [sign,hsign,Nat.odd_iff.mp ho,ho.neg_pow]
    change sign*(binaryValue (binaryPowerWidth b j) num.value:ℚ) /
      (binaryValue (binaryPowerWidth b j) den.value:ℚ) = f.interpret ^ j
    rw [hn,hd,hs]
    push_cast
    rw [BinaryFraction.interpret, div_pow, mul_pow]
  · change 0 < binaryValue (binaryPowerWidth b j) den.value
    rw [hd]
    exact pow_pos hvalid j
  · change num.gates+den.gates = _
    rw [hng,hdg]
    ring

end LeanPapers.LowRankCuts
