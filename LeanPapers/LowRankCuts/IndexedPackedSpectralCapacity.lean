import LeanPapers.LowRankCuts.IndexedPackedSpectralStreaming

/-! The fixed-width spectral trainer certifies its packed model capacity
from its actual retained matrix dimensions. -/

namespace LeanPapers.LowRankCuts

theorem binarySampledPrefixWithPackedAccess_ranksAtMost {n K m b w : ℕ}
    (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → BinaryWork (BinaryFraction w))
    (hK : 0 < K) (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j)
    {a : BinaryPrefixArchive w j (retainedDimension K j)}
    (ha : (binarySampledPrefixWithPackedAccess (K := K) order g j hj z).value = some a) :
    a.RanksAtMost K := by
  induction j with
  | zero =>
    have he : BinaryPrefixArchive.start = a := Option.some.inj ha
    subst a
    exact .start hK
  | succ j ih =>
    have hj₀ : j ≤ n := by omega
    have hj₁ : j < n := by omega
    cases hp : (binarySampledPrefixWithPackedAccess (K := K) order g j hj₀ z.1).value with
    | none => simp [binarySampledPrefixWithPackedAccess,hp] at ha
    | some prev =>
      cases hs : (packedSpectralPrefixStepOn order hj₁ g prev z.2 K).value with
      | none => simp [binarySampledPrefixWithPackedAccess,hp,hs] at ha
      | some keep =>
        have he : prev.extend keep = a := Option.some.inj (by
          simpa only [binarySampledPrefixWithPackedAccess,hp,hs,Option.map_some] using ha)
        subst a
        exact .extend (ih hj₀ z.1 hp) (retainedDimension_bound hK (j+1))

/-- Every successful packed weak call fits the calibrated model budget.
Only the retained matrix dimensions enter these capacity bounds. -/
theorem packedSpectralWeakSearch_within (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (seed : RationalSweepSeed n R ε) {m : Σ r, PackedTerminalModel n r w}
    (hm : (packedSpectralWeakSearch n R ε order g seed).value = some m) :
    (PackedBoostMove.weak m.2).Within order (rationalSweepWidth (n+1) R ε) := by
  let K := rationalSweepWidth (n+1) R ε
  have hK : 0 < K := by unfold K rationalSweepWidth; omega
  change (binaryTrainPackedWeakWithAccess (K := K) order g seed).value.map
    (fun model => ⟨retainedDimension K n,model⟩) = some m at hm
  cases ha : (binarySampledPrefixWithPackedAccess (K := K) order g n (Nat.le_succ n) seed.1).value with
  | none => simp [binaryTrainPackedWeakWithAccess,ha] at hm
  | some a =>
    let co := (packedTerminalCoefficientsWithAccess order g a seed.2).value
    have he : (⟨retainedDimension K n,PackedTerminalModel.pack a co⟩ :
        Σ r, PackedTerminalModel n r w) = m := Option.some.inj (by
      simpa only [binaryTrainPackedWeakWithAccess,ha,Option.map_some,co] using hm)
    subst m
    have hRanks := binarySampledPrefixWithPackedAccess_ranksAtMost order g hK n (Nat.le_succ n) seed.1 ha
    exact ⟨PackedTerminalModel.pack_payloadBits_le_of_ranks hRanks co,fun x =>
      (PackedTerminalModel.evaluate_spec_of_ranks hRanks co order x).2⟩

/-- The actual calibrated indexed streaming learner meets the model and
validation workspace bound from its own emitted models. The starting program
may be supplied by a caller and must fit the same capacity. -/
theorem indexedSerialStreamingPackedSpectralRun_capacity (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds)
    (hProg : ∀ move ∈ s.program, move.Within order (rationalSweepWidth (n+1) R ε)) :
    let K := rationalSweepWidth (n+1) R ε
    let out := indexedSerialStreamingPackedSpectralRun n R ε order cfg η f rounds s draws
    let eager := packedBoostRun order cfg (packedSpectralWeakSearch n R ε order) η f rounds s draws
    out.arithmetic.value = eager.value ∧
      out.arithmetic.gates ≤ eager.gates+rounds*(cfg.weakCalls*indexedPrefixExtra K w n) ∧
      out.peakModelBits+out.validationBufferBits ≤
        (s.program.length+rounds)*(2+packedTerminalPayloadBound n K w)+packedBoostValidationBuffer w cfg :=
  indexedSerialStreamingPackedSpectralRun_spec n R ε order cfg η f rounds s draws
    (fun g seed _ hm => packedSpectralWeakSearch_within n R ε order g seed hm) hProg

/-- Starting with the usual empty model removes the starting-program premise. -/
theorem indexedSerialStreamingPackedSpectralRun_empty_capacity (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds) :
    let K := rationalSweepWidth (n+1) R ε
    let s : PackedBoostState n w := ⟨[],false⟩
    let out := indexedSerialStreamingPackedSpectralRun n R ε order cfg η f rounds s draws
    let eager := packedBoostRun order cfg (packedSpectralWeakSearch n R ε order) η f rounds s draws
    out.arithmetic.value = eager.value ∧
      out.arithmetic.gates ≤ eager.gates+rounds*(cfg.weakCalls*indexedPrefixExtra K w n) ∧
      out.peakModelBits+out.validationBufferBits ≤
        rounds*(2+packedTerminalPayloadBound n K w)+packedBoostValidationBuffer w cfg := by
  simpa only [List.length_nil,zero_add] using
    indexedSerialStreamingPackedSpectralRun_capacity n R ε order cfg η f rounds ⟨[],false⟩ draws
      (by simp)

end LeanPapers.LowRankCuts
