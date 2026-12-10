import LeanPapers.LowRankCuts.RationalWeak
import LeanPapers.LowRankCuts.RationalBoosting
import LeanPapers.LowRankCuts.SerialRegisterStore

/-! Sequential, fixed-width Boolean records for the spectral learning draws. -/

namespace LeanPapers.LowRankCuts

structure FixedTapeCode (A : Type*) where
  width : ℕ
  encode : A → List Bool
  read : List Bool → SerialAccess (Option (A × List Bool))
  encode_length : ∀ a, (encode a).length = width
  read_encode : ∀ a tail, read (encode a ++ tail) = ⟨some (a,tail),width⟩

def FixedTapeCode.unit {A : Type*} [Subsingleton A] (a : A) : FixedTapeCode A where
  width := 0
  encode := fun _ => []
  read := fun tail => ⟨some (a,tail),0⟩
  encode_length := fun _ => rfl
  read_encode := fun a' _ => by rw [Subsingleton.elim a' a]; rfl

def FixedTapeCode.prod {A B : Type*} (left : FixedTapeCode A) (right : FixedTapeCode B) :
    FixedTapeCode (A × B) where
  width := left.width+right.width
  encode := fun p => left.encode p.1 ++ right.encode p.2
  read := fun tape =>
    let first := left.read tape
    match first.value with
    | none => ⟨none,first.scanned⟩
    | some (a,rest) =>
      let second := right.read rest
      ⟨second.value.map (fun (b,tail) => ((a,b),tail)),first.scanned+second.scanned⟩
  encode_length := fun p => by rw [List.length_append,left.encode_length,right.encode_length]
  read_encode := fun p rest => by
    simp only [List.append_assoc,left.read_encode,right.read_encode,Option.map_some]

def FixedTapeCode.samples {A : Type*} (c : FixedTapeCode A) : (k : ℕ) → FixedTapeCode (Samples A k)
  | 0 => FixedTapeCode.unit (A := PUnit) PUnit.unit
  | k+1 => c.prod (c.samples k)

@[simp] theorem FixedTapeCode.samples_width {A : Type*} (c : FixedTapeCode A) (k : ℕ) :
    (c.samples k).width = k*c.width := by
  induction k with
  | zero => exact (Nat.zero_mul _).symm
  | succ k ih =>
    change c.width+(c.samples k).width = _
    rw [ih,Nat.succ_mul,Nat.add_comm]

private def cubeToTapeWord : (n : ℕ) → Cube (Fin n) → BinaryWord n
  | 0, _ => ()
  | n+1, x => (x 0,cubeToTapeWord n (x ∘ Fin.succ))

private def tapeWordToCube : (n : ℕ) → BinaryWord n → Cube (Fin n)
  | 0, _, i => Fin.elim0 i
  | n+1, w, i => Fin.cases w.1 (tapeWordToCube n w.2) i

private theorem tapeWordToCube_cubeToTapeWord (n : ℕ) (x : Cube (Fin n)) :
    tapeWordToCube n (cubeToTapeWord n x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa only [tapeWordToCube,cubeToTapeWord,Fin.cases_succ] using congrFun (ih (x ∘ Fin.succ)) j

/-- Cube assignments are written in increasing coordinate order. -/
def cubeBitTape (n : ℕ) : FixedTapeCode (Cube (Fin n)) where
  width := n
  encode := fun x => encodeRegisterWord n (cubeToTapeWord n x)
  read := fun bits =>
    let a := serialReadRegisterWord n bits
    ⟨a.value.map (fun (w,tail) => (tapeWordToCube n w,tail)),a.scanned⟩
  encode_length := fun _ => encodeRegisterWord_length _ _
  read_encode := fun x tail => by
    rw [serialReadRegisterWord_encode]
    simp [tapeWordToCube_cubeToTapeWord]

def cutSampleBitTape (n j : ℕ) : FixedTapeCode (CutSample n j) :=
  (cubeBitTape (n-j)).prod ((cubeBitTape j).prod (cubeBitTape j))

def cutPoolBitTape (n j m b : ℕ) : FixedTapeCode (CutPool n j m b) :=
  ((cutSampleBitTape n j).samples m).samples b

def prefixBitTape (n m b : ℕ) : (j : ℕ) → FixedTapeCode (PrefixTape n m b j)
  | 0 => FixedTapeCode.unit (A := Unit) ()
  | j+1 => (prefixBitTape n m b j).prod (cutPoolBitTape n (j+1) m b)

def prefixTapeBits (n m b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => prefixTapeBits n m b j + b*(m*((n-(j+1))+((j+1)+(j+1))))

theorem prefixBitTape_width (n m b j : ℕ) : (prefixBitTape n m b j).width = prefixTapeBits n m b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [prefixBitTape,prefixTapeBits,FixedTapeCode.prod,ih,cutPoolBitTape,
      FixedTapeCode.samples_width,cutSampleBitTape,cubeBitTape]

def rationalSpectralSeedBitTape (n R : ℕ) (ε : ℚ) : FixedTapeCode (RationalSweepSeed n R ε) :=
  let K := rationalSweepWidth (n+1) R ε
  let d := rationalSweepTerminalDim n R ε
  let left := prefixBitTape (n+1) (rationalBlockSamples (rationalCovTolerance K)) (realPrefixBlocks n K) n
  let terminal := ((cubeBitTape (n+1)).samples (rationalBlockSamples (rationalTerminalTolerance d ε))).samples
    (sweepConfidenceBlocks d)
  left.prod terminal

def rationalSpectralSeedBits (n R : ℕ) (ε : ℚ) : ℕ :=
  let K := rationalSweepWidth (n+1) R ε
  let d := rationalSweepTerminalDim n R ε
  prefixTapeBits (n+1) (rationalBlockSamples (rationalCovTolerance K)) (realPrefixBlocks n K) n +
    sweepConfidenceBlocks d*(rationalBlockSamples (rationalTerminalTolerance d ε)*(n+1))

theorem rationalSpectralSeedBitTape_width (n R : ℕ) (ε : ℚ) :
    (rationalSpectralSeedBitTape n R ε).width = rationalSpectralSeedBits n R ε := by
  simp only [rationalSpectralSeedBitTape,rationalSpectralSeedBits,FixedTapeCode.prod,prefixBitTape_width,
    FixedTapeCode.samples_width,cubeBitTape]

def rationalSpectralRoundBitTape (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters) :
    FixedTapeCode (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) :=
  ((rationalSpectralSeedBitTape n R ε).samples cfg.weakCalls).prod
    (((cubeBitTape (n+1)).samples cfg.blockSize).samples cfg.blocks)

def rationalSpectralRoundBits (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters) : ℕ :=
  cfg.weakCalls*rationalSpectralSeedBits n R ε + cfg.blocks*(cfg.blockSize*(n+1))

theorem rationalSpectralRoundBitTape_width (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters) :
    (rationalSpectralRoundBitTape n R ε cfg).width = rationalSpectralRoundBits n R ε cfg := by
  simp only [rationalSpectralRoundBitTape,rationalSpectralRoundBits,FixedTapeCode.prod,
    FixedTapeCode.samples_width,rationalSpectralSeedBitTape_width,cubeBitTape]

/-- The complete training input uses one fixed-width record per round. -/
theorem rationalSpectralTrainingTape_length (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds) :
    (((rationalSpectralRoundBitTape n R ε cfg).samples rounds).encode draws).length =
      rounds*rationalSpectralRoundBits n R ε cfg := by
  rw [FixedTapeCode.encode_length,FixedTapeCode.samples_width,rationalSpectralRoundBitTape_width]

end LeanPapers.LowRankCuts
