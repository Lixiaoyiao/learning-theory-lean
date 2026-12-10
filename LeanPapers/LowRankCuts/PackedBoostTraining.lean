import LeanPapers.LowRankCuts.PackedBoostEvaluation
import LeanPapers.LowRankCuts.PackedSpectralWeakTraining
import LeanPapers.LowRankCuts.BinaryBoostRun

/-! Keep the chosen weak models as data throughout the original boosting loop. -/

namespace LeanPapers.LowRankCuts

abbrev PackedWeakSearch (n w : ℕ) (Seed : Type*) :=
  (Cube (Fin (n+1)) → BinaryWork (BinaryFraction w)) → Seed →
    BinaryWork (Option (Σ r : ℕ, PackedTerminalModel n r w))

def packedWeakScore {n r w : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (m : PackedTerminalModel n r w) (x : Cube (Fin (n+1))) : BinaryWork (BinaryFraction w) :=
  let a := m.evaluate order x
  ⟨a.arithmetic.value,a.arithmetic.gates+a.readBits+a.writtenBits⟩

def PackedBoostMove.toChargedBinary {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) :
    PackedBoostMove n w → BinaryScoreMove (Cube (Fin (n+1))) w
  | .weak m => .weak (packedWeakScore order m)
  | .zeroWeak => .weak (fun _ => ⟨binaryFractionZero w,0⟩)
  | .correctSign => .correctSign

def binaryWeakSearchOfPacked {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (weak : PackedWeakSearch n w Seed) : BinaryWeakSearch (Cube (Fin (n+1))) Seed w :=
  fun f s => let out := weak f s
    ⟨out.value.map (fun m => packedWeakScore order m.2),out.gates⟩

/-- Use the actual packed spectral weak training program with its calibrated tape. -/
def packedSpectralWeakSearch (n R : ℕ) (ε : ℚ) {w : ℕ} (order : Equiv.Perm (Fin (n+1))) :
    PackedWeakSearch n w (RationalSweepSeed n R ε) := fun g seed =>
  let K := rationalSweepWidth (n+1) R ε
  let out := binaryTrainPackedWeakWithAccess (K := K) order g seed
  ⟨out.value.map (fun m => ⟨retainedDimension K n,m⟩),out.gates⟩

structure PackedBoostState (n w : ℕ) where
  program : List (PackedBoostMove n w)
  stopped : Bool

def PackedBoostState.toChargedBinary {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (s : PackedBoostState n w) :
    BinaryBoostState (Cube (Fin (n+1))) w := ⟨s.program.map (PackedBoostMove.toChargedBinary order),s.stopped⟩

def packedWeakCandidate {n w : ℕ} : Option (Σ r, PackedTerminalModel n r w) → PackedBoostMove n w
  | none => .zeroWeak
  | some m => .weak m.2

def packedBoostCandidates {n w : ℕ} {Seed : Type*} (weak : PackedWeakSearch n w Seed)
    (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w)) (a : ℕ) (seeds : Samples Seed a) :
    BinaryWork (List (PackedBoostMove n w)) :=
  let runs := sampleValues (weak g) a seeds
  ⟨.correctSign :: runs.map (fun r => packedWeakCandidate r.value),(runs.map BinaryWork.gates).sum⟩

private theorem packedBoostCandidates_erases {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (weak : PackedWeakSearch n w Seed) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (a : ℕ) (seeds : Samples Seed a) :
    let cand := packedBoostCandidates weak g a seeds
    BinaryWork.mk (cand.value.map (PackedBoostMove.toChargedBinary order)) cand.gates =
      binaryBoostCandidates (binaryWeakSearchOfPacked order weak) g a seeds := by
  let erase (out : BinaryWork (Option (Σ r, PackedTerminalModel n r w))) :=
    BinaryWork.mk (out.value.map (fun m => packedWeakScore order m.2)) out.gates
  let runs := sampleValues (weak g) a seeds
  have hL : sampleValues ((binaryWeakSearchOfPacked order weak) g) a seeds = runs.map erase :=
    (sampleValues_map (weak g) erase a seeds).symm
  have hmap (out : BinaryWork (Option (Σ r, PackedTerminalModel n r w))) :
      (packedWeakCandidate out.value).toChargedBinary order = binaryWeakCandidate (erase out).value := by
    cases out with
    | mk value gates => cases value <;> rfl
  simp only [packedBoostCandidates,binaryBoostCandidates,hL,List.map_cons,List.map_map,PackedBoostMove.toChargedBinary]
  have he : (PackedBoostMove.toChargedBinary order ∘ fun (out : BinaryWork (Option (Σ r, PackedTerminalModel n r w))) =>
      packedWeakCandidate out.value) = (fun out => binaryWeakCandidate (BinaryWork.value out)) ∘ erase := funext hmap
  rw [he]
  rfl

private theorem packedFirstPassing_erases {X Y : Type*} (f : X → Y) (test : Y → BinaryWork Bool) (xs : List X) :
    let out := binaryFirstPassing (test ∘ f) xs
    BinaryWork.mk (out.value.map f) out.gates = binaryFirstPassing test (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [binaryFirstPassing,Function.comp_apply,List.map_cons]
    cases (test (f x)).value <;> simp [← ih]

def packedBoostSelect {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) : BinaryWork (Option (PackedBoostMove n w)) :=
  let old := s.program.map (PackedBoostMove.toChargedBinary order)
  let residual := binaryBoostResidual η old f
  let trained := packedBoostCandidates weak residual cfg.weakCalls d.1
  let threshold := binaryCheckedOperation .add η η
  let verdict := binaryFirstPassing (binaryBoostTest cfg η threshold.value old f d.2 ∘
    PackedBoostMove.toChargedBinary order) trained.value
  ⟨verdict.value,trained.gates+threshold.gates+verdict.gates⟩

private theorem packedBoostSelect_erases {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) :
    let sel := packedBoostSelect order cfg weak η f s d
    BinaryWork.mk (sel.value.map (PackedBoostMove.toChargedBinary order)) sel.gates =
      binaryBoostSelection cfg (binaryWeakSearchOfPacked order weak) η f (s.toChargedBinary order) d := by
  let old := s.program.map (PackedBoostMove.toChargedBinary order)
  let g := binaryBoostResidual η old f
  let train := packedBoostCandidates weak g cfg.weakCalls d.1
  let u := binaryCheckedOperation .add η η
  let test := binaryBoostTest cfg η u.value old f d.2
  have hTrain : BinaryWork.mk (train.value.map (PackedBoostMove.toChargedBinary order)) train.gates = _ :=
    packedBoostCandidates_erases order weak g cfg.weakCalls d.1
  have hPick := packedFirstPassing_erases (PackedBoostMove.toChargedBinary order) test train.value
  have hTrainV := congrArg BinaryWork.value hTrain
  have hTrainG := congrArg BinaryWork.gates hTrain
  have hPickV := congrArg BinaryWork.value hPick
  have hPickG := congrArg BinaryWork.gates hPick
  change BinaryWork.mk ((binaryFirstPassing (test ∘ PackedBoostMove.toChargedBinary order) train.value).value.map
    (PackedBoostMove.toChargedBinary order))
    (train.gates+u.gates+(binaryFirstPassing (test ∘ PackedBoostMove.toChargedBinary order) train.value).gates) =
    binaryBoostSelection cfg (binaryWeakSearchOfPacked order weak) η f (s.toChargedBinary order) d
  dsimp only at hPickV hPickG hTrainV hTrainG
  rw [hPickV,hPickG,hTrainV,hTrainG]
  rfl

def packedBoostStep {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) : BinaryWork (PackedBoostState n w) :=
  if s.stopped then ⟨s,0⟩
  else
    let chosen := packedBoostSelect order cfg weak η f s d
    ⟨match chosen.value with
      | none => ⟨s.program,true⟩
      | some move => ⟨move :: s.program,false⟩,chosen.gates⟩

theorem packedBoostStep_erases {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) :
    let out := packedBoostStep order cfg weak η f s d
    BinaryWork.mk (out.value.toChargedBinary order) out.gates =
      binaryBoostStep cfg (binaryWeakSearchOfPacked order weak) η f (s.toChargedBinary order) d := by
  have h := packedBoostSelect_erases order cfg weak η f s d
  have hv := congrArg BinaryWork.value h
  have hg := congrArg BinaryWork.gates h
  dsimp only at hv hg
  cases stopped : s.stopped
  · simp only [packedBoostStep,binaryBoostStep,stopped,PackedBoostState.toChargedBinary,Bool.false_eq_true,if_false] at hv hg ⊢
    rw [← hv,← hg]
    cases (packedBoostSelect order cfg weak η f s d).value <;> rfl
  · simp [packedBoostStep,binaryBoostStep,PackedBoostState.toChargedBinary,stopped]

def packedBoostRun {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) : (rounds : ℕ) → PackedBoostState n w →
      Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds → BinaryWork (PackedBoostState n w)
  | 0, s, _ => ⟨s,0⟩
  | k+1,s,d =>
    let next := packedBoostStep order cfg weak η f s d.1
    let run := packedBoostRun order cfg weak η f k next.value d.2
    ⟨run.value,next.gates+run.gates⟩

/-- The packed state runs through the actual candidate and validation loops.
The exact gate counter includes the stipulated arithmetic and packed feature
access costs provided by its weak score and training kernels. -/
theorem packedBoostRun_erases {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds) :
    let out := packedBoostRun order cfg weak η f rounds s draws
    BinaryWork.mk (out.value.toChargedBinary order) out.gates =
      binaryBoostRun cfg (binaryWeakSearchOfPacked order weak) η f rounds (s.toChargedBinary order) draws := by
  induction rounds generalizing s with
  | zero => rfl
  | succ rounds ih =>
    have hNext := packedBoostStep_erases order cfg weak η f s draws.1
    have hRun := ih (packedBoostStep order cfg weak η f s draws.1).value draws.2
    have hV := congrArg BinaryWork.value hRun
    have hG := congrArg BinaryWork.gates hRun
    have hNextV := congrArg BinaryWork.value hNext
    have hNextG := congrArg BinaryWork.gates hNext
    dsimp only [packedBoostRun,binaryBoostRun] at hV hG hNextV hNextG ⊢
    rw [hV,hG,hNextV,hNextG]

private theorem sampleValue_has_input {X Y : Type*} (f : X → Y) (n : ℕ) (s : Samples X n)
    {y : Y} (hy : y ∈ sampleValues f n s) : ∃ x, y = f x := by
  induction n with
  | zero => simp [sampleValues] at hy
  | succ n ih =>
    simp only [sampleValues,List.mem_cons] at hy
    rcases hy with h|h
    · exact ⟨s.1,h⟩
    · exact ih s.2 h

private theorem passing_move_mem {A : Type*} (test : A → BinaryWork Bool) (xs : List A) {a : A}
    (h : (binaryFirstPassing test xs).value = some a) : a ∈ xs := by
  induction xs with
  | nil => simp [binaryFirstPassing] at h
  | cons x xs ih =>
    by_cases ht : (test x).value = true
    · have he : x = a := by simpa only [binaryFirstPassing,ht,if_true,Option.some.injEq] using h
      exact he ▸ List.mem_cons_self
    · apply List.mem_cons_of_mem
      exact ih (by simpa only [binaryFirstPassing,ht,if_false] using h)

private theorem packedBoostSelect_within {n w K : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) {move : PackedBoostMove n w}
    (h : (packedBoostSelect order cfg weak η f s d).value = some move)
    (hFit : ∀ g seed m, (weak g seed).value = some m → (PackedBoostMove.weak m.2).Within order K) :
    move.Within order K := by
  let old := s.program.map (PackedBoostMove.toChargedBinary order)
  let residual := binaryBoostResidual η old f
  let test := binaryBoostTest cfg η (binaryCheckedOperation .add η η).value old f d.2 ∘
    PackedBoostMove.toChargedBinary order
  have hm := passing_move_mem test (packedBoostCandidates weak residual cfg.weakCalls d.1).value h
  simp only [packedBoostCandidates,List.mem_cons,List.mem_map] at hm
  rcases hm with h|⟨r,hr,rfl⟩
  · exact h.symm ▸ (show (PackedBoostMove.correctSign : PackedBoostMove n w).Within order K from trivial)
  · obtain ⟨seed,rfl⟩ := sampleValue_has_input (weak residual) cfg.weakCalls d.1 hr
    cases hV : (weak residual seed).value with
    | none => simp [packedWeakCandidate,PackedBoostMove.Within]
    | some m => simpa [hV,packedWeakCandidate] using hFit residual seed m hV

theorem packedBoostStep_invariant {n w K : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg)
    (hFit : ∀ g seed m, (weak g seed).value = some m → (PackedBoostMove.weak m.2).Within order K)
    (hProg : ∀ move ∈ s.program, move.Within order K) :
    let out := (packedBoostStep order cfg weak η f s d).value
    out.program.length ≤ s.program.length+1 ∧ ∀ move ∈ out.program, move.Within order K := by
  cases hs : s.stopped with
  | true => simpa only [packedBoostStep,hs,if_true,true_and] using
      And.intro (Nat.le_succ s.program.length) hProg
  | false =>
    simp only [packedBoostStep,hs,Bool.false_eq_true,if_false]
    cases hv : (packedBoostSelect order cfg weak η f s d).value with
    | none => exact ⟨Nat.le_succ _,hProg⟩
    | some move =>
      refine ⟨Nat.le_refl _,fun other hMem => ?_⟩
      rcases List.mem_cons.mp hMem with rfl|hMem
      · exact packedBoostSelect_within order cfg weak η f s d hv hFit
      · exact hProg _ hMem

/-- The actual selection loop keeps at most one additional packed model per
round. Its retained model payload is bounded independently of the training tape. -/
theorem packedBoostRun_payload_le {n w K : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds)
    (hFit : ∀ g seed m, (weak g seed).value = some m → (PackedBoostMove.weak m.2).Within order K)
    (hProg : ∀ move ∈ s.program, move.Within order K) :
    let out := (packedBoostRun order cfg weak η f rounds s draws).value
    out.program.length ≤ s.program.length+rounds ∧
      (∀ move ∈ out.program, move.Within order K) ∧
      packedBoostPayloadBits out.program ≤ (s.program.length+rounds)*(2+packedTerminalPayloadBound n K w) := by
  have hInv : (∀ move ∈ (packedBoostRun order cfg weak η f rounds s draws).value.program, move.Within order K) ∧
      (packedBoostRun order cfg weak η f rounds s draws).value.program.length ≤ s.program.length+rounds := by
    induction rounds generalizing s with
    | zero => exact ⟨hProg,Nat.le_refl _⟩
    | succ k ih =>
      let next := (packedBoostStep order cfg weak η f s draws.1).value
      obtain ⟨hLen,hFits⟩ := packedBoostStep_invariant order cfg weak η f s draws.1 hFit hProg
      obtain ⟨hAll,hLength⟩ := ih next draws.2 hFits
      refine ⟨hAll,hLength.trans ?_⟩
      exact (Nat.add_le_add_right hLen _).trans_eq (by ring)
  let prog := (packedBoostRun order cfg weak η f rounds s draws).value.program
  have hPayload : packedBoostPayloadBits prog ≤ prog.length*(2+packedTerminalPayloadBound n K w) := by
    have h (ms : List (PackedBoostMove n w)) (hm : ∀ m ∈ ms, m.Within order K) :
        packedBoostPayloadBits ms ≤ ms.length*(2+packedTerminalPayloadBound n K w) := by
      induction ms with
      | nil => simp [packedBoostPayloadBits]
      | cons a rest ih =>
        have ha := PackedBoostMove.payloadBits_le order a (hm a List.mem_cons_self)
        have hr := ih (fun m hh => hm m (List.mem_cons_of_mem _ hh))
        exact (Nat.add_le_add ha hr).trans_eq (by rw [List.length_cons,Nat.succ_mul,add_comm])
    exact h prog hInv.1
  exact ⟨hInv.2,hInv.1,hPayload.trans (Nat.mul_le_mul_right _ hInv.2)⟩

end LeanPapers.LowRankCuts
