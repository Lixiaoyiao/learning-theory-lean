import LeanPapers.LowRankCuts.FairDNFTrainingBits
import LeanPapers.LowRankCuts.BinarySpectralTape

/-! Fixed-layout, reversible serialization of all fair DNF input bits. -/

namespace LeanPapers.LowRankCuts

/-- A finite input layout stores its exact length and both executable directions. -/
structure SerialBitCodec (A : Type*) where
  width : ℕ
  equiv : A ≃ Cube (Fin width)

namespace SerialBitCodec

def bit : SerialBitCodec Bool :=
  ⟨1, {
    toFun := fun b _ => b
    invFun := fun x => x 0
    left_inv := fun _ => rfl
    right_inv := fun x => funext fun i => congrArg x (Subsingleton.elim (0 : Fin 1) i) }⟩

def cube (n : ℕ) : SerialBitCodec (Cube (Fin n)) := ⟨n, Equiv.refl _⟩

def prod {A B : Type*} (a : SerialBitCodec A) (b : SerialBitCodec B) : SerialBitCodec (A × B) :=
  ⟨a.width + b.width, (a.equiv.prodCongr b.equiv).trans (cubePairBitEquiv a.width b.width)⟩

def samples {A : Type*} (a : SerialBitCodec A) (m : ℕ) : SerialBitCodec (Samples A m) :=
  ⟨m*a.width, samplesBitEquiv a.equiv m⟩

def rows (n : ℕ) {A : Type*} (a : SerialBitCodec A) : SerialBitCodec (Fin n → A) :=
  ⟨n*a.width, (Equiv.arrowCongr (Equiv.refl (Fin n)) a.equiv).trans
    ((Equiv.curry (Fin n) (Fin a.width) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)))⟩

theorem card_eq {A : Type*} [Fintype A] (a : SerialBitCodec A) :
    Fintype.card A = 2 ^ a.width := by
  rw [Fintype.card_congr a.equiv, Fintype.card_pi_const, Fintype.card_bool]

end SerialBitCodec

def fairBernoulliTapeCodec (q : ℚ) (cap : ℕ) :
    SerialBitCodec (Samples (BinaryWord (unsignedBits q.den)) cap) :=
  (SerialBitCodec.bit.samples (unsignedBits q.den)).samples cap

def fairNoiseCubeTapeCodec (n : ℕ) (α : ℚ) (cap : ℕ) :
    SerialBitCodec (FairNoiseCubeTape (Fin n) α cap) :=
  SerialBitCodec.rows n (SerialBitCodec.bit.prod (fairBernoulliTapeCodec ((1-α)/2) cap))

def fairTrialRowCodec (n rank : ℕ) (sweepε q : ℚ) (cap : ℕ) :
    SerialBitCodec (FairCenterTape (Fin (n+1)) q cap × RationalSweepSeed n rank sweepε) :=
  (SerialBitCodec.rows (n+1) (fairBernoulliTapeCodec q cap)).prod
    ⟨rationalSweepTapeBitCount n rank sweepε, rationalSweepTapeBitEquiv n rank sweepε⟩

def fairDNFWeakTapeCodec (n rank a m b graphSamples : ℕ) (sweepε α q : ℚ) (cap : ℕ) :
    SerialBitCodec ((Samples (FairNoiseCubeTape (Fin (n+1)) α cap) graphSamples ×
      Samples (FairNoiseCubeTape (Fin (n+1)) (α^2) cap) graphSamples) ×
      (Samples (FairCenterTape (Fin (n+1)) q cap × RationalSweepSeed n rank sweepε) a ×
        Samples (Samples (Cube (Fin (n+1))) m) b)) :=
  (((fairNoiseCubeTapeCodec (n+1) α cap).samples graphSamples).prod
    ((fairNoiseCubeTapeCodec (n+1) (α^2) cap).samples graphSamples)).prod
    (((fairTrialRowCodec n rank sweepε q cap).samples a).prod
      (((SerialBitCodec.cube (n+1)).samples m).samples b))

def fairDNFBoostTapeCodec (n : ℕ) {A : Type*} (weak : SerialBitCodec A)
    (cfg : RationalBoostParameters) (M : ℕ) :
    SerialBitCodec (Samples (RationalBoostRound (Cube (Fin (n+1))) A cfg) M) :=
  (((weak.samples cfg.weakCalls).prod
    (((SerialBitCodec.cube (n+1)).samples cfg.blockSize).samples cfg.blocks))).samples M

macro "dnfFairTrainingCodec(" n:term "," s:term "," r:term "," k:term "," eps:term "," cap:term ")" : term =>
  `(let γ := $eps/8
     let δ := rationalCommonDNFTrialScore $s $r $k γ
     let sweepε := 8 * (commonDNFHit $k γ / rationalCommonDNFNorm $s $r $k γ)
     let rank := rationalCommonDNFRank ($n+1) $s $r $k γ
     let g := rationalCommonDNFGraphSamples ($n+1) $s $r $k γ
     let α := rationalCommonDNFNoise $s $r $k γ
     let q := rationalDNFCenterRate $s $r $k γ
     let a := rationalDNFTrialCount $s $r $k γ
     let m := rationalBlockSamples (δ/2)
     let b := validationBlockCount a
     let η := rationalDNFAgnosticStep $s $r $k $eps
     fairDNFBoostTapeCodec $n (fairDNFWeakTapeCodec $n rank a m b g sweepε α q $cap)
       (rationalLogarithmicBoostParameters η) (rationalBoostCap η))

theorem dnfFairTrainingCodec_width (n s r k : ℕ) (ε : ℚ) (cap : ℕ) :
    (dnfFairTrainingCodec(n,s,r,k,ε,cap)).width = dnfFairTrainingBits n s r k ε cap := by
  let code : SerialBitCodec (DNFFairTrainingTape n s r k ε cap) := dnfFairTrainingCodec(n,s,r,k,ε,cap)
  exact (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)))
    (code.card_eq.symm.trans (dnfFairTrainingTape_card n s r k ε cap))

end LeanPapers.LowRankCuts
