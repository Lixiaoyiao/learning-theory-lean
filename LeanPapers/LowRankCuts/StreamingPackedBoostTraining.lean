import LeanPapers.LowRankCuts.PackedBoostTraining

/-! Generate and validate one packed candidate at a time. -/

namespace LeanPapers.LowRankCuts

/-- Peak payload of live packed model records. Sample input tapes and
arithmetic scratch have separate representations from these records. -/
structure PackedModelWork (A : Type*) where
  arithmetic : BinaryWork A
  peakModelBits : ℕ

def streamCandidates {n w : ℕ} {Seed : Type*}
    (make : Seed → BinaryWork (PackedBoostMove n w)) (test : PackedBoostMove n w → BinaryWork Bool) :
    (a : ℕ) → Samples Seed a → PackedModelWork (Option (PackedBoostMove n w))
  | 0, _ => ⟨⟨none,0⟩,0⟩
  | a+1, seeds =>
    let r := make seeds.1
    let t := test r.value
    if t.value then ⟨⟨some r.value,r.gates+t.gates⟩,r.value.payloadBits⟩
    else
      let next := streamCandidates make test a seeds.2
      ⟨⟨next.arithmetic.value,r.gates+t.gates+next.arithmetic.gates⟩,
        max r.value.payloadBits next.peakModelBits⟩

private theorem streamCandidates_spec {n w P : ℕ} {Seed : Type*}
    (make : Seed → BinaryWork (PackedBoostMove n w)) (test : PackedBoostMove n w → BinaryWork Bool)
    (a : ℕ) (seeds : Samples Seed a) (hP : ∀ seed, (make seed).value.payloadBits ≤ P) :
    let out := streamCandidates make test a seeds
    let eager := binaryFirstPassing test (sampleValues (fun seed => (make seed).value) a seeds)
    out.arithmetic.value = eager.value ∧
      out.arithmetic.gates ≤ sampledGateCount make a seeds+eager.gates ∧ out.peakModelBits ≤ P := by
  induction a with
  | zero => simp [streamCandidates,sampledGateCount,sampleValues,binaryFirstPassing]
  | succ a ih =>
    obtain ⟨hv,hg,hp⟩ := ih seeds.2
    have hh := hP seeds.1
    cases hb : (test (make seeds.1).value).value <;>
      simp only [streamCandidates,sampledGateCount,sampleValues,binaryFirstPassing,hb,Bool.false_eq_true,
        if_false,if_true,hv,max_le_iff,List.sum_cons,true_and] at ⊢
    · exact ⟨by unfold sampledGateCount at hg; omega,hh,hp⟩
    · exact ⟨by omega,hh⟩

abbrev PackedBoostValidator (n w : ℕ) (cfg : RationalBoostParameters) :=
  BinaryFraction w → BinaryFraction w → List (BinaryScoreMove (Cube (Fin (n+1))) w) →
    (Cube (Fin (n+1)) → BinaryFraction w) →
      Samples (Samples (Cube (Fin (n+1))) cfg.blockSize) cfg.blocks →
        BinaryScoreMove (Cube (Fin (n+1))) w → BinaryWork Bool

def streamingPackedBoostSelectWith {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (validate : PackedBoostValidator n w cfg)
    (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) : PackedModelWork (Option (PackedBoostMove n w)) :=
  let old := s.program.map (PackedBoostMove.toChargedBinary order)
  let residual := binaryBoostResidual η old f
  let threshold := binaryCheckedOperation .add η η
  let test := validate η threshold.value old f d.2 ∘ PackedBoostMove.toChargedBinary order
  let sign := test .correctSign
  if sign.value then ⟨⟨some .correctSign,threshold.gates+sign.gates⟩,2⟩
  else
    let make (seed : Seed) := let r := weak residual seed
      BinaryWork.mk (packedWeakCandidate r.value) r.gates
    let next := streamCandidates make test cfg.weakCalls d.1
    ⟨⟨next.arithmetic.value,threshold.gates+sign.gates+next.arithmetic.gates⟩,max 2 next.peakModelBits⟩

private def streamingPackedBoostSelect {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) : PackedModelWork (Option (PackedBoostMove n w)) :=
  streamingPackedBoostSelectWith order cfg (binaryBoostTest cfg) weak η f s d

private theorem streamSelect_spec {n w K : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg)
    (hFit : ∀ g seed m, (weak g seed).value = some m → (PackedBoostMove.weak m.2).Within order K) :
    let out := streamingPackedBoostSelect order cfg weak η f s d
    let eager := packedBoostSelect order cfg weak η f s d
    out.arithmetic.value = eager.value ∧ out.arithmetic.gates ≤ eager.gates ∧
      out.peakModelBits ≤ 2+packedTerminalPayloadBound n K w := by
  let old := s.program.map (PackedBoostMove.toChargedBinary order)
  let residual := binaryBoostResidual η old f
  let threshold := binaryCheckedOperation .add η η
  let test := binaryBoostTest cfg η threshold.value old f d.2 ∘ PackedBoostMove.toChargedBinary order
  let make (seed : Seed) := let r := weak residual seed
    BinaryWork.mk (packedWeakCandidate r.value) r.gates
  let sign := test .correctSign
  let E := packedBoostCandidates weak residual cfg.weakCalls d.1
  let L := sampleValues (fun seed => (make seed).value) cfg.weakCalls d.1
  have hL : E.value = .correctSign :: L := by
    simp only [E,L,packedBoostCandidates,sampleValues_map]
    rfl
  have hG : E.gates = sampledGateCount make cfg.weakCalls d.1 := by
    simp only [E,packedBoostCandidates,sampledGateCount,sampleValues_map]
    rfl
  have hP (seed : Seed) : (make seed).value.payloadBits ≤ 2+packedTerminalPayloadBound n K w := by
    cases hv : (weak residual seed).value with
    | none => simpa only [make,hv,packedWeakCandidate,PackedBoostMove.payloadBits] using Nat.le_add_right 2 _
    | some m => simpa only [make,hv,packedWeakCandidate] using
        PackedBoostMove.payloadBits_le order (.weak m.2) (hFit residual seed m hv)
  obtain ⟨hv,hg,hp⟩ := streamCandidates_spec make test cfg.weakCalls d.1 hP
  change (streamCandidates make test cfg.weakCalls d.1).arithmetic.gates ≤
    sampledGateCount make cfg.weakCalls d.1+(binaryFirstPassing test L).gates at hg
  have hSignGates : sign.gates = (test .correctSign).gates := rfl
  have hE : packedBoostSelect order cfg weak η f s d =
      ⟨(binaryFirstPassing test (.correctSign :: L)).value,
        E.gates+threshold.gates+(binaryFirstPassing test (.correctSign :: L)).gates⟩ := by
    unfold packedBoostSelect
    change BinaryWork.mk (binaryFirstPassing test E.value).value
      (E.gates+threshold.gates+(binaryFirstPassing test E.value).gates) = _
    rw [hL]
  have hCases : streamingPackedBoostSelect order cfg weak η f s d =
    if sign.value then ⟨⟨some .correctSign,threshold.gates+sign.gates⟩,2⟩
    else ⟨⟨(streamCandidates make test cfg.weakCalls d.1).arithmetic.value,
      threshold.gates+sign.gates+(streamCandidates make test cfg.weakCalls d.1).arithmetic.gates⟩,
      max 2 (streamCandidates make test cfg.weakCalls d.1).peakModelBits⟩ := rfl
  cases hsign : sign.value with
  | false =>
    have htest : (test .correctSign).value = false := hsign
    rw [hCases,hE]
    simp only [hsign,Bool.false_eq_true,if_false,binaryFirstPassing,htest,max_le_iff]
    refine ⟨hv,?_,Nat.le_add_right _ _,hp⟩
    rw [hG,hSignGates]
    omega
  | true =>
    have htest : (test .correctSign).value = true := hsign
    rw [hCases,hE]
    simp only [hsign,if_true,binaryFirstPassing,htest,true_and]
    rw [hSignGates]
    exact ⟨by omega,Nat.le_add_right _ _⟩

def streamingPackedBoostStepWith {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (validate : PackedBoostValidator n w cfg)
    (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) : PackedModelWork (PackedBoostState n w) :=
  let kept := packedBoostPayloadBits s.program
  if s.stopped then ⟨⟨s,0⟩,kept⟩
  else
    let sel := streamingPackedBoostSelectWith order cfg validate weak η f s d
    let out := match sel.arithmetic.value with
      | none => ⟨s.program,true⟩
      | some m => ⟨m :: s.program,false⟩
    ⟨⟨out,sel.arithmetic.gates⟩,kept+sel.peakModelBits⟩

def streamingPackedBoostStep {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) : PackedModelWork (PackedBoostState n w) :=
  streamingPackedBoostStepWith order cfg (binaryBoostTest cfg) weak η f s d

theorem streamingPackedBoostStep_spec {n w K : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg)
    (hFit : ∀ g seed m, (weak g seed).value = some m → (PackedBoostMove.weak m.2).Within order K) :
    let out := streamingPackedBoostStep order cfg weak η f s d
    let eager := packedBoostStep order cfg weak η f s d
    out.arithmetic.value = eager.value ∧ out.arithmetic.gates ≤ eager.gates ∧
      out.peakModelBits ≤ packedBoostPayloadBits s.program+(2+packedTerminalPayloadBound n K w) := by
  cases hs : s.stopped with
  | false =>
    obtain ⟨hv,hg,hp⟩ := streamSelect_spec order cfg weak η f s d hFit
    unfold streamingPackedBoostSelect at hv hg hp
    simp only [streamingPackedBoostStep,streamingPackedBoostStepWith,packedBoostStep,hs,Bool.false_eq_true,
      if_false,hv]
    exact ⟨rfl,hg,Nat.add_le_add_left hp _⟩
  | true => simp [streamingPackedBoostStep,streamingPackedBoostStepWith,packedBoostStep,hs]

def streamingPackedBoostRunWith {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (validate : PackedBoostValidator n w cfg)
    (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) : (rounds : ℕ) → PackedBoostState n w →
      Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds → PackedModelWork (PackedBoostState n w)
  | 0, s, _ => ⟨⟨s,0⟩,packedBoostPayloadBits s.program⟩
  | rounds+1, s, d =>
    let head := streamingPackedBoostStepWith order cfg validate weak η f s d.1
    let tail := streamingPackedBoostRunWith order cfg validate weak η f rounds head.arithmetic.value d.2
    ⟨⟨tail.arithmetic.value,head.arithmetic.gates+tail.arithmetic.gates⟩,
      max head.peakModelBits tail.peakModelBits⟩

def streamingPackedBoostRun {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds) :
    PackedModelWork (PackedBoostState n w) :=
  streamingPackedBoostRunWith order cfg (binaryBoostTest cfg) weak η f rounds s draws

private theorem listPayloadBound {n w K : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (ms : List (PackedBoostMove n w)) (h : ∀ move ∈ ms, move.Within order K) :
    packedBoostPayloadBits ms ≤ ms.length*(2+packedTerminalPayloadBound n K w) := by
  induction ms with
  | nil => simp [packedBoostPayloadBits]
  | cons m ms ih =>
    have hm := PackedBoostMove.payloadBits_le order m (h m List.mem_cons_self)
    have hms := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    exact (Nat.add_le_add hm hms).trans_eq (by rw [List.length_cons,Nat.succ_mul,add_comm])

/-- The streaming booster returns the same packed state, charges no more
weak training and validation work, and retains at most one candidate in
addition to the current program. -/
theorem streamingPackedBoostRun_spec {n w K : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds)
    (hFit : ∀ g seed m, (weak g seed).value = some m → (PackedBoostMove.weak m.2).Within order K)
    (hProg : ∀ move ∈ s.program, move.Within order K) :
    let out := streamingPackedBoostRun order cfg weak η f rounds s draws
    let eager := packedBoostRun order cfg weak η f rounds s draws
    out.arithmetic.value = eager.value ∧ out.arithmetic.gates ≤ eager.gates ∧
      out.peakModelBits ≤ (s.program.length+rounds)*(2+packedTerminalPayloadBound n K w) := by
  induction rounds generalizing s with
  | zero => exact ⟨rfl,le_rfl,listPayloadBound order s.program hProg⟩
  | succ rounds ih =>
    let head := streamingPackedBoostStep order cfg weak η f s draws.1
    let eager := packedBoostStep order cfg weak η f s draws.1
    let rest := streamingPackedBoostRun order cfg weak η f rounds head.arithmetic.value draws.2
    let W := 2+packedTerminalPayloadBound n K w
    obtain ⟨hv,hg,hp⟩ := streamingPackedBoostStep_spec order cfg weak η f s draws.1 hFit
    obtain ⟨hLen,hInv⟩ := packedBoostStep_invariant order cfg weak η f s draws.1 hFit hProg
    change head.arithmetic.value = eager.value at hv
    change head.arithmetic.gates ≤ eager.gates at hg
    change head.peakModelBits ≤ packedBoostPayloadBits s.program+W at hp
    change eager.value.program.length ≤ s.program.length+1 at hLen
    change ∀ m ∈ eager.value.program, m.Within order K at hInv
    have hh : ∀ m ∈ head.arithmetic.value.program, m.Within order K := hv ▸ hInv
    obtain ⟨hrt,hrg,hrp⟩ := ih head.arithmetic.value draws.2 hh
    have hrt' : rest.arithmetic.value = (packedBoostRun order cfg weak η f rounds eager.value draws.2).value := by
      rw [← hv]
      exact hrt
    have hrg' : rest.arithmetic.gates ≤ (packedBoostRun order cfg weak η f rounds eager.value draws.2).gates := by
      rw [← hv]
      exact hrg
    refine ⟨hrt',Nat.add_le_add hg hrg',max_le ?_ ?_⟩
    · have hBits : packedBoostPayloadBits s.program ≤ s.program.length*W := listPayloadBound order _ hProg
      refine hp.trans ((Nat.add_le_add_right hBits W).trans ?_)
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right W (by omega)
    · have hNext : head.arithmetic.value.program.length ≤ s.program.length+1 := hv ▸ hLen
      exact hrp.trans (Nat.mul_le_mul_right W (by omega))

end LeanPapers.LowRankCuts
