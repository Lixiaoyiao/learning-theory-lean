import LeanPapers.LowRankCuts.BinarySpectralPolynomial

/-! An executable fixed-length bit representation of the supplied sample tape. -/

namespace LeanPapers.LowRankCuts

def cubePairBitEquiv (a b : ℕ) : (Cube (Fin a) × Cube (Fin b)) ≃ Cube (Fin (a + b)) :=
  (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

def samplesBitEquiv {Ω : Type*} {w : ℕ} (code : Ω ≃ Cube (Fin w)) :
    (m : ℕ) → Samples Ω m ≃ Cube (Fin (m * w))
  | 0 => {
    toFun := fun _ x => Fin.elim0 (x.cast (Nat.zero_mul w))
    invFun := fun _ => PUnit.unit
    left_inv := fun _ =>
      haveI : Subsingleton (Samples Ω 0) := inferInstanceAs (Subsingleton PUnit)
      Subsingleton.elim _ _
    right_inv := fun _ => funext fun x => Fin.elim0 (x.cast (Nat.zero_mul w)) }
  | m + 1 =>
    (code.prodCongr (samplesBitEquiv code m)).trans ((cubePairBitEquiv w (m * w)).trans
      (Equiv.arrowCongr (finCongr (by rw [Nat.succ_mul, Nat.add_comm])) (Equiv.refl Bool)))

def cutSampleBitCount (n j : ℕ) : ℕ := (n - j) + (j + j)

def cutSampleBitEquiv (n j : ℕ) : CutSample n j ≃ Cube (Fin (cutSampleBitCount n j)) :=
  ((Equiv.refl _).prodCongr (cubePairBitEquiv j j)).trans (cubePairBitEquiv (n - j) (j + j))

def prefixTapeBitCount (n m b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => prefixTapeBitCount n m b j + b * (m * cutSampleBitCount n (j + 1))

def prefixTapeBitEquiv (n m b : ℕ) : (j : ℕ) → PrefixTape n m b j ≃ Cube (Fin (prefixTapeBitCount n m b j))
  | 0 => {
    toFun := fun _ x => Fin.elim0 (show Fin 0 from x)
    invFun := fun _ => ()
    left_inv := fun _ =>
      haveI : Subsingleton (PrefixTape n m b 0) := inferInstanceAs (Subsingleton Unit)
      Subsingleton.elim _ _
    right_inv := fun _ => funext fun x => Fin.elim0 (show Fin 0 from x) }
  | j + 1 =>
    ((prefixTapeBitEquiv n m b j).prodCongr (samplesBitEquiv (samplesBitEquiv (cutSampleBitEquiv n (j + 1)) m) b)).trans
      (cubePairBitEquiv (prefixTapeBitCount n m b j) (b * (m * cutSampleBitCount n (j + 1))))

def rationalSweepTapeBitCount (n R : ℕ) (ε : ℚ) : ℕ :=
  let K := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  let m := rationalBlockSamples (rationalCovTolerance K)
  let t := rationalBlockSamples (rationalTerminalTolerance d ε)
  prefixTapeBitCount (n + 1) m (realPrefixBlocks n K) n + sweepConfidenceBlocks d * (t * (n + 1))

def rationalSweepTapeBitEquiv (n R : ℕ) (ε : ℚ) : RationalSweepSeed n R ε ≃ Cube (Fin (rationalSweepTapeBitCount n R ε)) :=
  let K := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  let m := rationalBlockSamples (rationalCovTolerance K)
  let t := rationalBlockSamples (rationalTerminalTolerance d ε)
  let p := prefixTapeBitEquiv (n + 1) m (realPrefixBlocks n K) n
  let terminal := samplesBitEquiv (samplesBitEquiv (Equiv.refl (Cube (Fin (n + 1)))) t) (sweepConfidenceBlocks d)
  (p.prodCongr terminal).trans (cubePairBitEquiv _ _)

def rationalTrainingTapeBitCount (n R : ℕ) (ε : ℚ) : ℕ :=
  let cfg := rationalTrainingParameters ε
  let rounds := rationalTrainingRounds ε
  rounds * (cfg.weakCalls * rationalSweepTapeBitCount n R ε + cfg.blocks * (cfg.blockSize * (n + 1)))

def boostTapeBitEquiv {Ω Seed : Type*} {c s : ℕ} (pointCode : Ω ≃ Cube (Fin c))
    (sweepCode : Seed ≃ Cube (Fin s)) (cfg : RationalBoostParameters) (rounds : ℕ) :
    Samples (RationalBoostRound Ω Seed cfg) rounds ≃
      Cube (Fin (rounds * (cfg.weakCalls * s + cfg.blocks * (cfg.blockSize * c)))) :=
  let weak := samplesBitEquiv sweepCode cfg.weakCalls
  let val := samplesBitEquiv (samplesBitEquiv pointCode cfg.blockSize) cfg.blocks
  samplesBitEquiv ((weak.prodCongr val).trans (cubePairBitEquiv _ _)) rounds

private theorem rationalTrainingTape_eq_samples (n R : ℕ) (ε : ℚ) :
    RationalTrainingTape n R ε =
      Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε)
        (rationalTrainingParameters ε)) (rationalTrainingRounds ε) := rfl

theorem rationalTrainingTapeBitEquiv_exists (n R : ℕ) (ε : ℚ) :
    Nonempty (RationalTrainingTape n R ε ≃ Cube (Fin (rationalTrainingTapeBitCount n R ε))) := by
  let cfg := rationalTrainingParameters ε
  let rounds := rationalTrainingRounds ε
  let e := @boostTapeBitEquiv (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) (n + 1)
    (rationalSweepTapeBitCount n R ε) (Equiv.refl _) (rationalSweepTapeBitEquiv n R ε) cfg rounds
  rw [rationalTrainingTape_eq_samples]
  exact ⟨e⟩

theorem prefixTapeBitCount_le (n m b j : ℕ) (hj : j ≤ n) :
    prefixTapeBitCount n m b j ≤ j * (b * (m * (2 * n))) := by
  induction j with
  | zero => simp [prefixTapeBitCount]
  | succ j ih =>
    have hj' : j ≤ n := by omega
    have hc : cutSampleBitCount n (j + 1) ≤ 2 * n := by unfold cutSampleBitCount; omega
    change prefixTapeBitCount n m b j + b * (m * cutSampleBitCount n (j + 1)) ≤ _
    rw [show (j + 1) * (b * (m * (2 * n))) = j * (b * (m * (2 * n))) + b * (m * (2 * n)) from Nat.succ_mul _ _]
    exact Nat.add_le_add (ih hj') (Nat.mul_le_mul_left b (Nat.mul_le_mul_left m hc))

theorem rationalSweepTapeBitCount_le_queries (n R : ℕ) (ε : ℚ) :
    rationalSweepTapeBitCount n R ε ≤ (n + 1) * realWeakQueryCount n R (ε : ℝ) := by
  let K := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  let m := rationalBlockSamples (rationalCovTolerance K)
  let t := rationalBlockSamples (rationalTerminalTolerance d ε)
  let b := realPrefixBlocks n K
  let s := sweepConfidenceBlocks d
  have hcount : realWeakQueryCount n R (ε : ℝ) = 2 * n * b * m + s * t := by
    simp only [realWeakQueryCount, realSweepTerminalDim, K, d, rationalSweepTerminalDim, b, s, m, t,
      rationalBlockSamples_eq, rationalCovTolerance_cast, rationalTerminalTolerance_cast, rationalSweepWidth_eq]
    ring
  rw [hcount]
  change prefixTapeBitCount (n + 1) m b n + s * (t * (n + 1)) ≤ _
  exact (Nat.add_le_add_right (prefixTapeBitCount_le (n + 1) m b n (Nat.le_succ n)) _).trans_eq (by ring)

theorem rationalTrainingTapeBitCount_le_poly (n R : ℕ) {ε : ℚ} (hε : 0 < ε) :
    rationalTrainingTapeBitCount n R ε ≤ (n + 1) * learnerQueryPoly n R (inverseAccuracy ε) := by
  let cfg := rationalTrainingParameters ε
  let L := inverseAccuracy ε
  let rounds := rationalTrainingRounds ε
  let M := boostRoundsBound L
  let A := weakCallsBound M
  have hM : rounds ≤ M := rationalTrainingRounds_polynomial hε L (inverseAccuracy_le ε)
  have hA : cfg.weakCalls ≤ A := (rationalTrainingWeakCalls_polynomial ε).trans (by
    unfold A weakCallsBound
    gcongr)
  have hB : cfg.blocks ≤ validationBlocksBound M A := (rationalTrainingBlocks_polynomial ε).trans (by
    unfold validationBlocksBound
    gcongr)
  have hV : cfg.blockSize ≤ validationSamplesBound L :=
    rationalTrainingBlockSize_polynomial hε L (inverseAccuracy_le ε)
  have hWeak := (rationalSweepTapeBitCount_le_queries n R ε).trans
    (Nat.mul_le_mul_left _ (rationalWeakQueryCount_polynomial n R hε L (inverseAccuracy_le ε)))
  have hTrain := Nat.mul_le_mul hM (Nat.add_le_add (Nat.mul_le_mul hA hWeak)
    (Nat.mul_le_mul hB (Nat.mul_le_mul_right (n + 1) hV)))
  exact hTrain.trans_eq (by unfold learnerQueryPoly M A; ring)

theorem rationalTrainingTapeBitEquiv_eventMass (n R : ℕ) (ε : ℚ)
    (e : RationalTrainingTape n R ε ≃ Cube (Fin (rationalTrainingTapeBitCount n R ε)))
    (P : RationalTrainingTape n R ε → Prop) :
    eventMass (fun bits => P (e.symm bits)) = eventMass P := by
  exact average_equiv e.symm (indicator P)

end LeanPapers.LowRankCuts
