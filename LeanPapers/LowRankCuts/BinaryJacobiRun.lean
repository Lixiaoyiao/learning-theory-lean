import LeanPapers.LowRankCuts.BinaryJacobiProducts

/-! A fixed-width replay of the complete eager Jacobi iteration. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

def binaryJacobiRun {m w : ℕ} (A : BinaryMatrix m m w) (τ : BinaryFraction w) (depth : ℕ) :
    ℕ → BinaryWork (Option (BinaryMatrix m m w × BinaryMatrix m m w))
  | 0 => ⟨some (A, binaryIdentity m w), 0⟩
  | k + 1 =>
    let prev := binaryJacobiRun A τ depth k
    match prev.value with
    | none => ⟨none, prev.gates⟩
    | some (B, U) =>
      let next := binaryJacobiUpdate B U τ depth
      ⟨next.value, prev.gates + next.gates⟩

def binaryJacobiRunWidth (m p b l depth rounds : ℕ) : ℕ :=
  let e := jacobiSingleMapBits depth
  let t := e * rounds
  let P := p + 2 * t
  let B := m + b
  2 + fractionWidth l + (p + b + 1) +
    matrixEntryRegisterWidth (m * m) P P B B +
    RationalExpression.width (fractionWidth (P + B + 1) + depth + 3) 7 +
    matrixEntryRegisterWidth m e P 0 B +
    matrixEntryRegisterWidth m (e + P) e (m + B) 0 +
    matrixEntryRegisterWidth m t e 0 0

private theorem binaryJacobiRunWidth_update {m p b l depth rounds k : ℕ} (hk : k ≤ rounds) :
    let t := jacobiSingleMapBits depth * k
    binaryJacobiUpdateFits m (p + 2 * t) t (m + b)
      (binaryJacobiRunWidth m p b l depth rounds) depth := by
  dsimp only
  let e := jacobiSingleMapBits depth
  let t := e * k
  let T := e * rounds
  let P := p + 2 * T
  let B := m + b
  have ht : t ≤ T := Nat.mul_le_mul_left e hk
  have hp : p + 2 * t ≤ P := by unfold P; omega
  have hh : RationalExpression.width (fractionWidth (p + 2 * t + B + 1) + depth + 3) 7 ≤
      RationalExpression.width (fractionWidth (P + B + 1) + depth + 3) 7 := by
    apply RationalExpression.width_input_mono
    unfold fractionWidth
    omega
  change matrixEntryRegisterWidth (m * m) (p + 2 * t) (p + 2 * t) B B ≤ _ ∧ _ ∧ _ ∧ _ ∧ _
  have hW : binaryJacobiRunWidth m p b l depth rounds = 2 + fractionWidth l + (p + b + 1) +
      matrixEntryRegisterWidth (m * m) P P B B +
      RationalExpression.width (fractionWidth (P + B + 1) + depth + 3) 7 +
      matrixEntryRegisterWidth m e P 0 B +
      matrixEntryRegisterWidth m (e + P) e (m + B) 0 +
      matrixEntryRegisterWidth m T e 0 0 := rfl
  constructor
  · rw [hW]
    unfold matrixEntryRegisterWidth
    omega
  constructor
  · change RationalExpression.width (fractionWidth (p + 2 * t + B + 1) + depth + 3) 7 ≤ _
    rw [hW]
    omega
  constructor
  · change matrixEntryRegisterWidth m e (p + 2 * t) 0 B ≤ _
    rw [hW]
    unfold matrixEntryRegisterWidth
    omega
  constructor
  · change matrixEntryRegisterWidth m (e + (p + 2 * t)) e (m + B) 0 ≤ _
    rw [hW]
    unfold matrixEntryRegisterWidth
    omega
  · change matrixEntryRegisterWidth m t e 0 0 ≤ _
    rw [hW]
    unfold matrixEntryRegisterWidth
    omega

theorem binaryJacobiRun_onInput_spec {m p b l w : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℚ) (τ₀ : ℚ)
    (depth rounds : ℕ) {E : ℤ} (hE : 0 < E) (hcap : E ≤ (2 : ℤ) ^ p)
    (hclear : ∀ i j, ClearsDenominator E (A₀ i j)) (hmag : ∀ i j, |A₀ i j| ≤ (2 : ℚ) ^ b)
    (hτ : RationalWordFits l τ₀) (hW : binaryJacobiRunWidth m p b l depth rounds ≤ w)
    (A : BinaryMatrix m m w) (hA : A.Represents A₀) :
    let τ := BinaryFraction.encodeRat w τ₀
    let out := binaryJacobiRun A τ depth rounds
    let reference := rationalJacobiEager A₀ τ₀ depth rounds
    ∃ B U, out.value = some (B, U) ∧ B.Represents reference.1 ∧ U.Represents reference.2 ∧
      out.gates ≤ rounds * binaryJacobiUpdateGateBound m w depth := by
  have hw : 2 + fractionWidth l + (p + b + 1) ≤ w := by
    dsimp only [binaryJacobiRunWidth] at hW
    omega
  let τ := BinaryFraction.encodeRat w τ₀
  obtain ⟨hτv, hτe⟩ := BinaryFraction.encodeRat_spec (hτ.mono (by unfold fractionWidth at hw; omega : l ≤ w))
  have hτsq : RationalWordFits w (τ.interpret ^ 2) := by
    rw [show τ.interpret = τ₀ from hτe, pow_two]
    exact (RationalOp.mul.eval_wordFits hτ hτ).mono (by omega)
  have hrounds (k : ℕ) (hk : k ≤ rounds) :
      let ref := rationalJacobiEager A₀ τ₀ depth k
      ∃ B U, (binaryJacobiRun A τ depth k).value = some (B, U) ∧
        B.Represents ref.1 ∧ U.Represents ref.2 ∧
        (binaryJacobiRun A τ depth k).gates ≤ k * binaryJacobiUpdateGateBound m w depth := by
    induction k with
    | zero =>
      refine ⟨A, binaryIdentity m w, rfl, ?_, binaryIdentity_spec (by omega), by simp [binaryJacobiRun]⟩
      simpa only [rationalJacobiEager, materializeMatrix_eq] using hA
    | succ k ih =>
      have hk' : k ≤ rounds := by omega
      obtain ⟨B, U, hv, hB, hU, hg⟩ := ih hk'
      let ref := rationalJacobiEager A₀ τ₀ depth k
      let e := jacobiSingleMapBits depth
      let t := e * k
      obtain ⟨D, hD, hDcap, hcU, hcB⟩ := rationalJacobi_common_den A₀ τ₀ depth k E hclear
      have hD' : D ≤ (2 : ℤ) ^ t := by
        change D ≤ (2 * (2 : ℤ) ^ (2 * (depth + 1))) ^ k at hDcap
        rw [← pow_succ', ← pow_mul] at hDcap
        simpa only [t, e, jacobiSingleMapBits, Nat.add_comm 1] using hDcap
      have hED : E * D ^ 2 ≤ (2 : ℤ) ^ (p + 2 * t) := by
        rw [pow_add, Nat.mul_comm 2 t, pow_mul]
        exact mul_le_mul hcap (pow_le_pow_left₀ hD.le hD' 2) (sq_nonneg _) (by positivity)
      have hdB (i j : Fin m) : ClearsDenominator (E * D ^ 2) (ref.1 i j) := by
        unfold ref
        rw [rationalJacobiEager_eq]
        exact hcB i j
      have hdU (i j : Fin m) : ClearsDenominator D (ref.2 i j) := by
        unfold ref
        rw [rationalJacobiEager_eq]
        exact hcU i j
      have ho : ref.2ᵀ * ref.2 = 1 ∧ ref.2 * ref.2ᵀ = 1 ∧ ref.1 = ref.2ᵀ * A₀ * ref.2 := by
        unfold ref
        rw [rationalJacobiEager_eq]
        exact rationalJacobi_spec A₀ τ₀ depth k
      have hfull : rationalFullEnergy ref.1 ≤ ((m : ℚ) * 2 ^ b) ^ 2 := by
        rw [ho.2.2, rationalFullEnergy_rotate _ _ ho.2.1]
        exact rationalFullEnergy_of_entry_bound A₀ hmag
      have hdim : (m : ℚ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      have hBm (i j : Fin m) : |ref.1 i j| ≤ (2 : ℚ) ^ (m + b) := by
        rw [pow_add]
        exact (rationalEntry_of_fullEnergy_bound (by positivity) hfull i j).trans
          (mul_le_mul_of_nonneg_right hdim (by positivity))
      have hwidth : binaryJacobiUpdateFits m (p + 2 * t) t (m + b) w depth := by
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
          binaryJacobiRunWidth_update (m := m) (p := p) (b := b) (l := l) (depth := depth) hk'
        exact ⟨h₁.trans hW, h₂.trans hW, h₃.trans hW, h₄.trans hW, h₅.trans hW⟩
      obtain ⟨B', U', hs, hb', hu', hsg⟩ := binaryJacobiUpdate_spec B U ref.1 ref.2 hB hU
        (mul_pos hE (pow_pos hD 2)) hD hED hD' hdB hdU hBm
        (rationalOrthogonal_entry_bound ho.1) τ hτv hτsq depth hwidth
      have hτe' : τ.interpret = τ₀ := hτe
      rw [hτe'] at hb' hu'
      refine ⟨B', U', ?_, ?_, ?_, ?_⟩
      · simp only [binaryJacobiRun, hv, hs]
      · simpa only [rationalJacobiEager, materializeMatrix_eq, ref] using hb'
      · simpa only [rationalJacobiEager, materializeMatrix_eq, ref] using hu'
      · simp only [binaryJacobiRun, hv, Nat.succ_mul]
        omega
  exact hrounds rounds le_rfl

theorem binaryJacobiRun_spec {m p b l : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℚ) (τ₀ : ℚ)
    (depth rounds : ℕ) {E : ℤ} (hE : 0 < E) (hcap : E ≤ (2 : ℤ) ^ p)
    (hclear : ∀ i j, ClearsDenominator E (A₀ i j)) (hmag : ∀ i j, |A₀ i j| ≤ (2 : ℚ) ^ b)
    (hτ : RationalWordFits l τ₀) :
    let w := binaryJacobiRunWidth m p b l depth rounds
    let A := BinaryMatrix.encode w A₀
    let τ := BinaryFraction.encodeRat w τ₀
    let out := binaryJacobiRun A τ depth rounds
    let reference := rationalJacobiEager A₀ τ₀ depth rounds
    ∃ B U, out.value = some (B, U) ∧ B.Represents reference.1 ∧ U.Represents reference.2 ∧
      out.gates ≤ rounds * binaryJacobiUpdateGateBound m w depth := by
  let w := binaryJacobiRunWidth m p b l depth rounds
  have hw : p + b + 1 ≤ w := by dsimp only [w, binaryJacobiRunWidth]; omega
  let A := BinaryMatrix.encode w A₀
  have hA : A.Represents A₀ := BinaryMatrix.encode_spec A₀ (fun i j =>
    (rationalEncodingBound_of_common_den hE hcap (hclear i j) (hmag i j)).wordFits_of_le
      (by omega) hw)
  exact binaryJacobiRun_onInput_spec A₀ τ₀ depth rounds hE hcap hclear hmag hτ le_rfl A hA

theorem binaryJacobiUpdateGateBound_mono {m w w' depth depth' : ℕ} (hw : w ≤ w') (hd : depth ≤ depth') :
    binaryJacobiUpdateGateBound m w depth ≤ binaryJacobiUpdateGateBound m w' depth' := by
  simp only [binaryJacobiUpdateGateBound, binaryJacobiRoundGateBound, binaryJacobiCoefficientsGateBound,
    binaryJacobiParameterGateBound, binaryJacobiStopGateBound, binaryBisectionGateBound,
    registerInstructionGateBound, registerOperationGateBound, wideOperationGateBound, binaryStoreOverhead,
    binaryEuclidStepGates, binaryComparisonGateBound, fractionWidth]
  gcongr

def jacobiSweepTolerance (K : ℕ) : ℚ := 1 / (100 * (K : ℚ))

def jacobiSweepToleranceBits (K : ℕ) : ℕ := unsignedBits (100 * K) + 1

theorem jacobiSweepTolerance_wordFits (K : ℕ) (hK : 0 < K) :
    RationalWordFits (jacobiSweepToleranceBits K) (jacobiSweepTolerance K) := by
  let D := (100 : ℤ) * K
  have hD : 0 < D := by unfold D; positivity
  have hpow : D ≤ (2 : ℤ) ^ unsignedBits (100 * K) := by
    unfold D
    exact_mod_cast (unsignedBits_spec (100 * K)).le
  have hmag : |jacobiSweepTolerance K| ≤ (2 : ℚ) ^ (0 : ℕ) := by
    have hK' : (1 : ℚ) ≤ K := by exact_mod_cast hK
    have hp : (0 : ℚ) < 100 * K := by positivity
    rw [pow_zero, jacobiSweepTolerance, abs_of_nonneg (by positivity), div_le_iff₀ hp, one_mul]
    linarith
  have hc : ClearsDenominator D (jacobiSweepTolerance K) := by
    refine ⟨1, ?_⟩
    unfold jacobiSweepTolerance D
    push_cast
    exact div_mul_cancel₀ _ (by positivity)
  have h := rationalEncodingBound_of_common_den hD hpow hc hmag
  exact (show RationalEncodingBound (unsignedBits (100 * K)) (unsignedBits (100 * K)) _
    by simpa only [Nat.add_zero] using h).wordFits

def binaryJacobiSweepWidthPoly (m K p b : ℕ) : ℕ :=
  2048 * (p + (100 * K + 2) + m * m + m + b +
    jacobiDepthBound m K + jacobiDenominatorBits m K + 10)

theorem binaryJacobiSweepWidth_le (m K p b : ℕ) :
    let τ := jacobiSweepTolerance K
    let depth := dyadicCount (64 * (m : ℚ) / τ)
    let rounds := m ^ 2 * dyadicCount (4 / τ ^ 2)
    binaryJacobiRunWidth m p b (jacobiSweepToleranceBits K) depth rounds ≤
      binaryJacobiSweepWidthPoly m K p b := by
  dsimp only
  let τ := jacobiSweepTolerance K
  let depth := dyadicCount (64 * (m : ℚ) / τ)
  let rounds := m ^ 2 * dyadicCount (4 / τ ^ 2)
  let e := jacobiSingleMapBits depth
  let t := e * rounds
  have hd : depth ≤ jacobiDepthBound m K := jacobiDepth_polynomial m K
  have hr : rounds ≤ jacobiRoundsBound m K := jacobiRounds_polynomial m K
  have ht : t ≤ jacobiDenominatorBits m K := by
    unfold t jacobiDenominatorBits
    exact Nat.mul_le_mul (by unfold e jacobiSingleMapBits; omega) hr
  have he : e = 1 + 2 * (depth + 1) := rfl
  have hu (z : ℕ) : unsignedBits z ≤ z + 1 := by
    exact Nat.add_le_add_right (Nat.log_le_self _ _) _
  have hτ : jacobiSweepToleranceBits K ≤ 100 * K + 2 := by
    unfold jacobiSweepToleranceBits
    have := hu (100 * K)
    omega
  change binaryJacobiRunWidth m p b (jacobiSweepToleranceBits K) depth rounds ≤ _
  have hW : binaryJacobiRunWidth m p b (jacobiSweepToleranceBits K) depth rounds =
      2 + fractionWidth (jacobiSweepToleranceBits K) + (p + b + 1) +
      matrixEntryRegisterWidth (m * m) (p + 2 * t) (p + 2 * t) (m + b) (m + b) +
      RationalExpression.width (fractionWidth (p + 2 * t + (m + b) + 1) + depth + 3) 7 +
      matrixEntryRegisterWidth m e (p + 2 * t) 0 (m + b) +
      matrixEntryRegisterWidth m (e + (p + 2 * t)) e (m + (m + b)) 0 +
      matrixEntryRegisterWidth m t e 0 0 := rfl
  have hum := hu m
  have humm := hu (m * m)
  rw [hW]
  norm_num [fractionWidth, matrixEntryRegisterWidth, RationalExpression.width, binaryJacobiSweepWidthPoly]
  omega

/-- Exact replay at the tolerance and iteration counts used in the spectral
learner, with a polynomial upper bound on its Boolean arithmetic gates. -/
theorem binaryJacobiSweep_polynomial {m K p b : ℕ} (hK : 0 < K)
    (A₀ : Matrix (Fin m) (Fin m) ℚ) {E : ℤ} (hE : 0 < E) (hcap : E ≤ (2 : ℤ) ^ p)
    (hclear : ∀ i j, ClearsDenominator E (A₀ i j)) (hmag : ∀ i j, |A₀ i j| ≤ (2 : ℚ) ^ b) :
    let τ := jacobiSweepTolerance K
    let depth := dyadicCount (64 * (m : ℚ) / τ)
    let rounds := m ^ 2 * dyadicCount (4 / τ ^ 2)
    let w := binaryJacobiRunWidth m p b (jacobiSweepToleranceBits K) depth rounds
    let out := binaryJacobiRun (BinaryMatrix.encode w A₀) (BinaryFraction.encodeRat w τ) depth rounds
    let reference := rationalDiagonalizeEager A₀ τ
    ∃ B U, out.value = some (B, U) ∧ B.Represents reference.1 ∧ U.Represents reference.2 ∧
      out.gates ≤ jacobiRoundsBound m K *
        binaryJacobiUpdateGateBound m (binaryJacobiSweepWidthPoly m K p b) (jacobiDepthBound m K) := by
  let τ := jacobiSweepTolerance K
  let depth := dyadicCount (64 * (m : ℚ) / τ)
  let rounds := m ^ 2 * dyadicCount (4 / τ ^ 2)
  obtain ⟨B, U, hv, hb, hu, hg⟩ := binaryJacobiRun_spec A₀ τ depth rounds
    hE hcap hclear hmag (jacobiSweepTolerance_wordFits K hK)
  refine ⟨B, U, hv, hb, hu, hg.trans ?_⟩
  exact Nat.mul_le_mul (jacobiRounds_polynomial m K)
    (binaryJacobiUpdateGateBound_mono (binaryJacobiSweepWidth_le m K p b) (jacobiDepth_polynomial m K))

end LeanPapers.LowRankCuts
