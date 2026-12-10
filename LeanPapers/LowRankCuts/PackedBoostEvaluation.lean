import LeanPapers.LowRankCuts.PackedSpectralWeakModel
import LeanPapers.LowRankCuts.BinaryBoostScore

/-! The boosted score can be evaluated from the stored packed weak models and correction bits. -/

namespace LeanPapers.LowRankCuts

/-- A boosting move stored as data. The width of a selected model can vary
between rounds. -/
inductive PackedBoostMove (n w : ℕ)
  | weak {r : ℕ} (model : PackedTerminalModel n r w)
  | zeroWeak
  | correctSign

def PackedBoostMove.payloadBits {n w : ℕ} : PackedBoostMove n w → ℕ
  | .weak m => 2+m.payloadBits
  | .zeroWeak | .correctSign => 2

def PackedBoostMove.toBinary {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) :
    PackedBoostMove n w → BinaryScoreMove (Cube (Fin (n+1))) w
  | .weak m => .weak fun x => (m.evaluate order x).arithmetic
  | .zeroWeak => .weak (fun _ => ⟨binaryFractionZero w,0⟩)
  | .correctSign => .correctSign

def PackedBoostMove.direction {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (a : BinaryFraction w)
    (x : Cube (Fin (n+1))) : PackedBoostMove n w → SerialKernelWork (BinaryFraction w)
  | .weak m => m.evaluate order x
  | .zeroWeak => ⟨⟨binaryFractionZero w,0⟩,0,0,registerCellWidth w⟩
  | .correctSign =>
    ⟨(BinaryScoreMove.correctSign : BinaryScoreMove _ w).direction a x,0,0,2*registerCellWidth w⟩

@[simp] theorem PackedBoostMove.direction_arithmetic {n w : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (a : BinaryFraction w) (x : Cube (Fin (n+1))) (m : PackedBoostMove n w) :
    (m.direction order a x).arithmetic = (m.toBinary order).direction a x := by
  cases m <;> rfl

/-- The workspace bound of a move uses explicit bounds for the stored weak
predictor. Terminal models produced by the proved trainer supply these bounds. -/
def PackedBoostMove.Within {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (K : ℕ) : PackedBoostMove n w → Prop
  | .weak m => m.payloadBits ≤ packedTerminalPayloadBound n K w ∧
      ∀ x, (m.evaluate order x).readBits ≤ packedTerminalReadsBound n K w ∧
        (m.evaluate order x).writtenBits ≤ packedTerminalWritesBound n K w ∧
        (m.evaluate order x).peakRegisterBits ≤ packedTerminalPeakBound n K w
  | .zeroWeak | .correctSign => True

theorem PackedBoostMove.pack_within {n r w K p : ℕ} {chain : PrefixChain n r}
    {a : BinaryPrefixArchive w n r} (ha : a.Encodes chain) (hb : PrefixMapBounds K p chain) (hK : 0 < K)
    (co : Vector (BinaryFraction w) (2*r)) (order : Equiv.Perm (Fin (n+1))) :
    (PackedBoostMove.weak (PackedTerminalModel.pack a co)).Within order K :=
  ⟨PackedTerminalModel.pack_payloadBits_le ha hb hK co,fun x =>
    (PackedTerminalModel.evaluate_spec ha hb hK co order x).2⟩

private theorem PackedBoostMove.direction_bounds {n w K : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (a : BinaryFraction w) (x : Cube (Fin (n+1))) (m : PackedBoostMove n w) (hm : m.Within order K) :
    (m.direction order a x).readBits ≤ packedTerminalReadsBound n K w ∧
      (m.direction order a x).writtenBits ≤ packedTerminalWritesBound n K w ∧
      (m.direction order a x).peakRegisterBits ≤ max (2*registerCellWidth w) (packedTerminalPeakBound n K w) := by
  cases m with
  | correctSign => exact ⟨Nat.zero_le _,Nat.zero_le _,le_max_left ..⟩
  | zeroWeak => exact ⟨Nat.zero_le _,Nat.zero_le _,(Nat.le_mul_of_pos_left _ (by decide)).trans (le_max_left ..)⟩
  | weak m => exact ⟨(hm.2 x).1,(hm.2 x).2.1,(hm.2 x).2.2.trans (le_max_right ..)⟩

theorem PackedBoostMove.payloadBits_le {n w K : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (m : PackedBoostMove n w) (hm : m.Within order K) : m.payloadBits ≤ 2+packedTerminalPayloadBound n K w := by
  cases m with
  | correctSign => exact Nat.le_add_right _ _
  | zeroWeak => exact Nat.le_add_right _ _
  | weak m => exact Nat.add_le_add_left hm.1 _

def packedBoostPayloadBits {n w : ℕ} (program : List (PackedBoostMove n w)) : ℕ :=
  (program.map PackedBoostMove.payloadBits).sum

private def packedBoostScoreWork {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (η : BinaryFraction w)
    (x : Cube (Fin (n+1))) : List (PackedBoostMove n w) → SerialKernelWork (BinaryFraction w)
  | [] => ⟨⟨binaryFractionZero w,0⟩,0,0,registerCellWidth w⟩
  | m::ms =>
    let prev := packedBoostScoreWork order η x ms
    let dir := m.direction order prev.arithmetic.value x
    let next := binaryBoostUpdate η prev.arithmetic.value dir.arithmetic.value
    ⟨⟨next.value,prev.arithmetic.gates+dir.arithmetic.gates+next.gates⟩,
      2+prev.readBits+dir.readBits,prev.writtenBits+dir.writtenBits,
      max prev.peakRegisterBits (dir.peakRegisterBits+5*registerCellWidth w)⟩

/-- Read the stored moves and apply their clipped updates in training order. -/
def packedEvaluateBoostScore {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (η : BinaryFraction w)
    (program : List (PackedBoostMove n w)) (x : Cube (Fin (n+1))) : SerialKernelWork (BinaryFraction w) :=
  let out := packedBoostScoreWork order η x program
  {out with peakRegisterBits := packedBoostPayloadBits program+out.peakRegisterBits}

def packedBoostWorkspace (n K w : ℕ) : ℕ :=
  max (2*registerCellWidth w) (packedTerminalPeakBound n K w) + 5*registerCellWidth w

private theorem packedBoostScoreWork_spec {n w K : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (η : BinaryFraction w) (program : List (PackedBoostMove n w))
    (h : ∀ m ∈ program, m.Within order K) (x : Cube (Fin (n+1))) :
    let out := packedBoostScoreWork order η x program
    out.arithmetic = binaryEvaluateScore η (program.map (PackedBoostMove.toBinary order)) x ∧
      out.readBits ≤ program.length*(2+packedTerminalReadsBound n K w) ∧
      out.writtenBits ≤ program.length*packedTerminalWritesBound n K w ∧
      out.peakRegisterBits ≤ packedBoostWorkspace n K w ∧
      packedBoostPayloadBits program ≤ program.length*(2+packedTerminalPayloadBound n K w) := by
  induction program with
  | nil =>
    refine ⟨rfl,Nat.zero_le _,Nat.zero_le _,?_,Nat.zero_le _⟩
    change registerCellWidth w ≤ packedBoostWorkspace n K w
    unfold packedBoostWorkspace
    exact (show registerCellWidth w ≤ 2*registerCellWidth w by omega).trans
      ((le_max_left ..).trans (Nat.le_add_right _ _))
  | cons move earlier ih =>
    obtain ⟨hv,hr,hw,hpeak,hpayload⟩ := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    let prev := packedBoostScoreWork order η x earlier
    obtain ⟨hdr,hdw,hdp⟩ := PackedBoostMove.direction_bounds order prev.arithmetic.value x move (h _ List.mem_cons_self)
    have hd := PackedBoostMove.payloadBits_le order move (h _ List.mem_cons_self)
    simp only [packedBoostScoreWork,List.map_cons,binaryEvaluateScore,List.length_cons,
      packedBoostPayloadBits,List.sum_cons]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [PackedBoostMove.direction_arithmetic,hv]
    · change 2+prev.readBits+(move.direction order prev.arithmetic.value x).readBits ≤ _
      exact (Nat.add_le_add (Nat.add_le_add_left hr _) hdr).trans_eq (by ring)
    · exact (Nat.add_le_add hw hdw).trans_eq (by ring)
    · exact max_le hpeak (Nat.add_le_add_right hdp _)
    · change move.payloadBits + packedBoostPayloadBits earlier ≤ _
      exact (Nat.add_le_add hd hpayload).trans_eq (by ring)

theorem packedEvaluateBoostScore_spec {n w K : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (η : BinaryFraction w) (program : List (PackedBoostMove n w))
    (h : ∀ m ∈ program, m.Within order K) (x : Cube (Fin (n+1))) :
    let out := packedEvaluateBoostScore order η program x
    out.arithmetic = binaryEvaluateScore η (program.map (PackedBoostMove.toBinary order)) x ∧
      out.readBits ≤ program.length*(2+packedTerminalReadsBound n K w) ∧
      out.writtenBits ≤ program.length*packedTerminalWritesBound n K w ∧
      out.peakRegisterBits ≤ program.length*(2+packedTerminalPayloadBound n K w)+packedBoostWorkspace n K w := by
  obtain ⟨hv,hr,hw,hp,hL⟩ := packedBoostScoreWork_spec order η program h x
  exact ⟨hv,hr,hw,Nat.add_le_add hL hp⟩

end LeanPapers.LowRankCuts
