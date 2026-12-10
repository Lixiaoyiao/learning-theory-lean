import LeanPapers.LowRankCuts.FairDNFSerialCodec
import LeanPapers.LowRankCuts.FairBernoulliGates

/-! Compile the graph-flip and center-rejection draws of the full DNF input
decoder to Boolean operations, preserving the accepted tape. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

/-- Executable decoding with the comparison and flip gates bounded by the
number of allocated input bits. -/
structure CostedFairDecode {A B : Type*} (codec : SerialBitCodec A) (decode : A → Option B) where
  run : A → BinaryWork (Option B)
  exactOutput : ∀ x, (run x).value = decode x
  gateBudget : ∀ x, (run x).gates ≤ 16*codec.width

namespace CostedFairDecode

def preserve {A : Type*} (codec : SerialBitCodec A) : CostedFairDecode codec (some (α := A)) where
  run x := ⟨some x, 0⟩
  exactOutput _ := rfl
  gateBudget _ := Nat.zero_le _

def prod {A B X Y : Type*} {cA : SerialBitCodec A} {cB : SerialBitCodec B}
    {f : A → Option X} {g : B → Option Y} (left : CostedFairDecode cA f) (right : CostedFairDecode cB g) :
    CostedFairDecode (cA.prod cB) (fairProductSampler f g) where
  run x :=
    let a := left.run x.1
    let b := right.run x.2
    ⟨fairOptionProd a.value b.value, a.gates + b.gates⟩
  exactOutput x := by simp only [fairProductSampler, left.exactOutput, right.exactOutput]
  gateBudget x := (Nat.add_le_add (left.gateBudget x.1) (right.gateBudget x.2)).trans_eq
    (by simp only [SerialBitCodec.prod, Nat.mul_add])

def samples {A B : Type*} {codec : SerialBitCodec A}
    {f : A → Option B} (s : CostedFairDecode codec f) :
    (m : ℕ) → CostedFairDecode (codec.samples m) (fairMapSamples f m)
  | 0 => {
    run := fun _ => ⟨some PUnit.unit, 0⟩
    exactOutput := fun _ => rfl
    gateBudget := fun _ => Nat.zero_le _ }
  | m+1 =>
    let tail := samples s m
    { run := fun t =>
        let a := s.run t.1
        let z := tail.run t.2
        ⟨fairOptionProd a.value z.value, a.gates + z.gates⟩
      exactOutput := fun t => by simp only [fairMapSamples, s.exactOutput, tail.exactOutput]
      gateBudget := fun t => (Nat.add_le_add (s.gateBudget t.1) (tail.gateBudget t.2)).trans_eq
        (by simp only [SerialBitCodec.samples]; ring) }

private theorem vectorGet {A : Type*} {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

def rows (n : ℕ) {A B : Type*} {codec : SerialBitCodec A} {f : A → Option B}
    (s : CostedFairDecode codec f) :
    CostedFairDecode (codec.rows n) (fun t => fairOptionPi (fun i => f (t i))) where
  run t :=
    let v := Vector.ofFn (fun i : Fin n => s.run (t i))
    ⟨fairOptionPi (fun i => (v.get i).value), ∑ i, (v.get i).gates⟩
  exactOutput t := by simp only [vectorGet, s.exactOutput]
  gateBudget t := by
    simp only [vectorGet, SerialBitCodec.rows]
    calc
      _ ≤ ∑ _ : Fin n, 16*codec.width := Finset.sum_le_sum (fun i _ => s.gateBudget (t i))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]; ring

end CostedFairDecode

def fairBernoulliDecoder (q : ℚ) (cap : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    CostedFairDecode (fairBernoulliTapeCodec q cap) (fairRationalBernoulli q cap) where
  run := binaryRationalBernoulli q cap
  exactOutput t := (binaryRationalBernoulli_spec q hq hq' cap t).1
  gateBudget t := by
    have h := (binaryRationalBernoulli_spec q hq hq' cap t).2
    have hwidth : (fairBernoulliTapeCodec q cap).width = fairBernoulliInputBits (unsignedBits q.den) cap := by
      simp [fairBernoulliTapeCodec, SerialBitCodec.samples, SerialBitCodec.bit, fairBernoulliInputBits]
    rw [hwidth]
    exact h.trans (Nat.mul_le_mul_right _ (by decide))

def binaryFairNoisePair (α : ℚ) (cap : ℕ) (t : FairNoisePairTape α cap) : BinaryWork (Option (Bool × Bool)) :=
  let flip := binaryRationalBernoulli ((1-α)/2) cap t.2
  match flip.value with
  | none => ⟨none, flip.gates⟩
  | some bit => ⟨some (t.1, Bool.xor t.1 bit), flip.gates+1⟩

def fairNoisePairDecoder (α : ℚ) (cap : ℕ) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    CostedFairDecode (SerialBitCodec.bit.prod (fairBernoulliTapeCodec ((1-α)/2) cap)) (fairNoisyPair α cap) := by
  let q := (1-α)/2
  have hq : 0 ≤ q := by unfold q; linarith
  have hq' : q ≤ 1 := by unfold q; linarith
  let d := fairBernoulliDecoder q cap hq hq'
  refine {run := binaryFairNoisePair α cap, exactOutput := ?_, gateBudget := ?_}
  · intro t
    have hxor (x b : Bool) : Bool.xor x b = (if b then !x else x) := by cases x <;> cases b <;> rfl
    have hv := d.exactOutput t.2
    have h : fairRationalBernoulli ((1-α)/2) cap t.2 = (binaryRationalBernoulli ((1-α)/2) cap t.2).value := hv.symm
    simp only [binaryFairNoisePair, fairNoisyPair]
    rw [h]
    cases (binaryRationalBernoulli ((1-α)/2) cap t.2).value <;> simp [hxor]
  · intro t
    have hgate : (binaryRationalBernoulli q cap t.2).gates ≤ 16*(fairBernoulliTapeCodec q cap).width :=
      d.gateBudget t.2
    change (binaryFairNoisePair α cap t).gates ≤ 16*(1+(fairBernoulliTapeCodec q cap).width)
    unfold binaryFairNoisePair
    change (match (binaryRationalBernoulli q cap t.2).value with
      | none => (⟨none, (binaryRationalBernoulli q cap t.2).gates⟩ : BinaryWork (Option (Bool × Bool)))
      | some bit => ⟨some (t.1, Bool.xor t.1 bit), (binaryRationalBernoulli q cap t.2).gates+1⟩).gates ≤ _
    split
    · change (binaryRationalBernoulli q cap t.2).gates ≤ _
      omega
    · change (binaryRationalBernoulli q cap t.2).gates + 1 ≤ _
      omega

def fairGraphDecoder (n graphSamples : ℕ) (α : ℚ) (cap : ℕ) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    CostedFairDecode
      (((fairNoiseCubeTapeCodec n α cap).samples graphSamples).prod
        ((fairNoiseCubeTapeCodec n (α^2) cap).samples graphSamples))
      (fairGraphSamplePair (Fin n) α (α^2) graphSamples cap) := by
  have hα₂ : α^2 ≤ 1 := by nlinarith [mul_nonneg hα (sub_nonneg.mpr hα')]
  exact (((fairNoisePairDecoder α cap hα hα').rows n).samples graphSamples).prod
    (((fairNoisePairDecoder (α^2) cap (sq_nonneg α) hα₂).rows n).samples graphSamples)

def fairWeakDecoder (n rank a m b graphSamples : ℕ) (sweepε α q : ℚ) (cap : ℕ)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    CostedFairDecode (fairDNFWeakTapeCodec n rank a m b graphSamples sweepε α q cap)
      (fairProductSampler (fairGraphSamplePair (Fin (n+1)) α (α^2) graphSamples cap)
        (fairProductSampler (fairMapSamples (fairProductSampler (fairCenterSampler (Fin (n+1)) q cap)
          (some (α := RationalSweepSeed n rank sweepε))) a)
          (some (α := Samples (Samples (Cube (Fin (n+1))) m) b)))) :=
  let graph := fairGraphDecoder (n+1) graphSamples α cap hα hα'
  let centers := (fairBernoulliDecoder q cap hq hq').rows (n+1)
  let spectral := CostedFairDecode.preserve ⟨rationalSweepTapeBitCount n rank sweepε, rationalSweepTapeBitEquiv n rank sweepε⟩
  let trial := (centers.prod spectral).samples a
  let validation := CostedFairDecode.preserve (((SerialBitCodec.cube (n+1)).samples m).samples b)
  graph.prod (trial.prod validation)

def fairBoostDecoder (n : ℕ) {A B : Type*} {e : SerialBitCodec A} {f : A → Option B}
    (weak : CostedFairDecode e f) (cfg : RationalBoostParameters) (M : ℕ) :
    CostedFairDecode (fairDNFBoostTapeCodec n e cfg M)
      (fairMapSamples (fairProductSampler (fairMapSamples f cfg.weakCalls)
        (some (α := Samples (Samples (Cube (Fin (n+1))) cfg.blockSize) cfg.blocks))) M) :=
  let val := CostedFairDecode.preserve (((SerialBitCodec.cube (n+1)).samples cfg.blockSize).samples cfg.blocks)
  ((weak.samples cfg.weakCalls).prod val).samples M

theorem dnfGraphCenterParameters_bounds (s r k : ℕ) (γ : ℚ) :
    0 ≤ rationalCommonDNFNoise s r k γ ∧ rationalCommonDNFNoise s r k γ ≤ 1 ∧
      0 ≤ rationalDNFCenterRate s r k γ ∧ rationalDNFCenterRate s r k γ ≤ 1 := by
  have h := dnfGraphNoise_budget (rationalDNFDegree s r k γ)
  have h₁ : (0 : ℝ) ≤ rationalCommonDNFNoise s r k γ := by
    simpa only [rationalCommonDNFNoise, rationalDNFGraphNoise_cast] using h.1.le
  have h₂ : (rationalCommonDNFNoise s r k γ : ℝ) ≤ 1 := by
    simpa only [rationalCommonDNFNoise, rationalDNFGraphNoise_cast] using h.2.1.le
  have hc := rationalDNFCenterRate_budgets s r k γ
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast hc.1.le, by exact_mod_cast hc.2.1⟩

macro "dnfCostedFairDecoder(" n:term "," s:term "," r:term "," k:term "," eps:term "," cap:term ")" : term =>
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
     let h := dnfGraphCenterParameters_bounds $s $r $k γ
     fairBoostDecoder $n (fairWeakDecoder $n rank a m b g sweepε α q $cap h.1 h.2.1 h.2.2.1 h.2.2.2)
       (rationalLogarithmicBoostParameters η) (rationalBoostCap η))

theorem dnfCostedFairDecoder_spec (n s r k : ℕ) (ε : ℚ) (cap : ℕ) (tape : DNFFairTrainingTape n s r k ε cap) :
    let out := (dnfCostedFairDecoder(n,s,r,k,ε,cap)).run tape
    out.value = dnfFairTrainingSampler(n,s,r,k,ε,cap) tape ∧
      out.gates ≤ 16*dnfFairTrainingBits n s r k ε cap := by
  let dec := dnfCostedFairDecoder(n,s,r,k,ε,cap)
  have h := dec.gateBudget tape
  exact ⟨dec.exactOutput tape, h.trans_eq (congrArg (16*·) (dnfFairTrainingCodec_width n s r k ε cap))⟩

end LeanPapers.LowRankCuts

