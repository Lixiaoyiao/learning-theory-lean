import LeanPapers.LowRankCuts.BinaryBoostValidation

/-! Candidate training and first-passing validation in the binary booster. -/

namespace LeanPapers.LowRankCuts

variable {Ω Seed : Type*}

def binaryFirstPassing {X : Type*} (test : X → BinaryWork Bool) : List X → BinaryWork (Option X)
  | [] => ⟨none, 0⟩
  | x :: tail =>
    let qualify := test x
    if qualify.value then ⟨some x, qualify.gates⟩
    else
      let z := binaryFirstPassing test tail
      ⟨z.value, qualify.gates + z.gates⟩

theorem binaryFirstPassing_spec {X : Type*} (test : X → BinaryWork Bool) (xs : List X)
    (G : ℕ) (hG : ∀ x ∈ xs, (test x).gates ≤ G) :
    (binaryFirstPassing test xs).value = xs.find? (fun x => (test x).value) ∧
      (binaryFirstPassing test xs).gates ≤ xs.length * G := by
  induction xs with
  | nil => simp [binaryFirstPassing]
  | cons x xs ih =>
    obtain ⟨he, hg⟩ := ih (fun y hy => hG y (List.mem_cons_of_mem _ hy))
    have hx := hG x List.mem_cons_self
    by_cases h : (test x).value = true
    · simp only [binaryFirstPassing, List.find?_cons, h, if_true, List.length_cons, Nat.succ_mul, true_and]
      omega
    · have h' := Bool.eq_false_of_not_eq_true h
      simp only [binaryFirstPassing, List.find?_cons, h', Bool.false_eq_true, if_false, he,
        List.length_cons, Nat.succ_mul, true_and]
      omega

def binaryBoostTest {w : ℕ} (cfg : RationalBoostParameters) (η threshold : BinaryFraction w)
    (program : List (BinaryScoreMove Ω w)) (f : Ω → BinaryFraction w)
    (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks)
    (move : BinaryScoreMove Ω w) : BinaryWork Bool :=
  let estimate := binaryBoostEstimate cfg η program f move pool
  let test := binaryFractionLt estimate.value threshold
  ⟨!test.value, estimate.gates + test.gates + 1⟩

theorem binaryBoostTest_spec {w V : ℕ} (cfg : RationalBoostParameters) (η threshold : BinaryFraction w)
    (program : List (BinaryScoreMove Ω w)) (f : Ω → BinaryFraction w)
    (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) (move : BinaryScoreMove Ω w)
    (ht : threshold.Valid) (hte : threshold.interpret = 2 * cfg.step)
    (he : let a := evaluateRationalScore cfg.step (program.map BinaryScoreMove.erase)
      let estimate := binaryBoostEstimate cfg η program f move pool
      estimate.value.Valid ∧ estimate.value.interpret =
        rationalBoostEstimate cfg (rationalResidual (fun x => (f x).interpret) a) a pool move.erase)
    (hcost : (binaryBoostEstimate cfg η program f move pool).gates ≤ V) :
    let a := evaluateRationalScore cfg.step (program.map BinaryScoreMove.erase)
    (binaryBoostTest cfg η threshold program f pool move).value = decide
      (2 * cfg.step ≤ rationalBoostEstimate cfg (rationalResidual (fun x => (f x).interpret) a) a pool move.erase) ∧
      (binaryBoostTest cfg η threshold program f pool move).gates ≤ V + binaryComparisonGateBound w + 1 := by
  let r := binaryBoostEstimate cfg η program f move pool
  obtain ⟨hv, hr⟩ := he
  obtain ⟨hc, hg⟩ := binaryFractionLt_spec r.value threshold hv ht
  rw [show r.value.interpret = _ from hr, hte] at hc
  refine ⟨?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    change (!(binaryFractionLt r.value threshold).value) = true ↔ _
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hc, not_lt, decide_eq_true_iff]
  · exact Nat.add_le_add_right (Nat.add_le_add hcost (show _ ≤ binaryComparisonGateBound w from hg.le)) _

abbrev BinaryWeakSearch (Ω Seed : Type*) (w : ℕ) :=
  (Ω → BinaryWork (BinaryFraction w)) → Seed → BinaryWork (Option (Ω → BinaryWork (BinaryFraction w)))

def binaryWeakCandidate {w : ℕ} (result : Option (Ω → BinaryWork (BinaryFraction w))) : BinaryScoreMove Ω w :=
  .weak (result.getD (fun _ => ⟨binaryFractionZero w, 0⟩))

def binaryBoostCandidates {w : ℕ} (weak : BinaryWeakSearch Ω Seed w)
    (g : Ω → BinaryWork (BinaryFraction w)) (a : ℕ) (seeds : Samples Seed a) :
    BinaryWork (List (BinaryScoreMove Ω w)) :=
  let runs := sampleValues (weak g) a seeds
  ⟨.correctSign :: runs.map (fun r => binaryWeakCandidate r.value), (runs.map BinaryWork.gates).sum⟩

theorem binaryBoostCandidates_spec {w : ℕ} (weak : BinaryWeakSearch Ω Seed w) (weak₀ : Seed → Ω → ℚ)
    (g : Ω → BinaryWork (BinaryFraction w)) (a : ℕ) (seeds : Samples Seed a) (p B G : ℕ)
    (hweak : ∀ s, ∃ out, (weak g s).value = some out ∧ (weak g s).gates ≤ B ∧
      ∀ x, (out x).value.Valid ∧ (out x).value.interpret = weak₀ s x ∧
        RationalWordFits p (out x).value.interpret ∧ (out x).gates ≤ G) :
    let cs := binaryBoostCandidates weak g a seeds
    cs.value.map BinaryScoreMove.erase =
      .correctSign :: (sampleValues weak₀ a seeds).map RationalScoreMove.weak ∧
      (∀ c ∈ cs.value, c.Fits p G) ∧ cs.value.length = a + 1 ∧ cs.gates ≤ a * B := by
  let r (s : Seed) := binaryWeakCandidate (weak g s).value
  have hr (s : Seed) : (r s).erase = .weak (weak₀ s) ∧ (r s).Fits p G ∧ (weak g s).gates ≤ B := by
    obtain ⟨out, ho, hg, he⟩ := hweak s
    have hm : r s = .weak out := by simp only [r, binaryWeakCandidate, ho, Option.getD_some]
    refine ⟨?_, ?_, hg⟩
    · rw [hm, BinaryScoreMove.erase]
      exact congrArg RationalScoreMove.weak (funext fun x => (he x).2.1)
    · rw [hm]
      exact fun x => ⟨(he x).1, (he x).2.2.1, (he x).2.2.2⟩
  have hmaps : ((sampleValues (weak g) a seeds).map (fun r => binaryWeakCandidate r.value)) =
      sampleValues r a seeds := sampleValues_map (weak g) _ a seeds
  have hsem : (sampleValues r a seeds).map BinaryScoreMove.erase =
      (sampleValues weak₀ a seeds).map RationalScoreMove.weak := by
    rw [sampleValues_map, sampleValues_map]
    exact congrArg (fun f => sampleValues f a seeds) (funext fun s => (hr s).1)
  have hall (a : ℕ) (seeds : Samples Seed a) : ∀ m ∈ sampleValues r a seeds, m.Fits p G := by
    induction a with
    | zero => simp [sampleValues]
    | succ a ih =>
      intro x hx
      change x ∈ r seeds.1 :: sampleValues r a seeds.2 at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (hr _).2.1
      · exact ih seeds.2 _ hx
  dsimp only [binaryBoostCandidates]
  rw [hmaps]
  refine ⟨congrArg (RationalScoreMove.correctSign :: ·) hsem, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · trivial
    · exact hall a seeds c hc
  · rw [List.length_cons, sampleValues_length]
  · rw [sampleValues_map]
    exact sampledGateCount_le (weak g) a seeds B (fun s => (hr s).2.2)

theorem list_find?_congr_on {X : Type*} (p q : X → Bool) (xs : List X)
    (h : ∀ x ∈ xs, p x = q x) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.find?_cons, hx, htail]

structure BinaryBoostState (Ω : Type*) (w : ℕ) where
  program : List (BinaryScoreMove Ω w)
  stopped : Bool

def BinaryBoostState.erase {w : ℕ} (s : BinaryBoostState Ω w) : RationalBoostState Ω :=
  ⟨s.program.map BinaryScoreMove.erase, s.stopped⟩

def binaryBoostSelection {w : ℕ} (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w)
    (η : BinaryFraction w) (f : Ω → BinaryFraction w) (s : BinaryBoostState Ω w)
    (d : RationalBoostRound Ω Seed cfg) : BinaryWork (Option (BinaryScoreMove Ω w)) :=
  let residual := binaryBoostResidual η s.program f
  let trained := binaryBoostCandidates weak residual cfg.weakCalls d.1
  let threshold := binaryCheckedOperation .add η η
  let verdict := binaryFirstPassing (binaryBoostTest cfg η threshold.value s.program f d.2) trained.value
  ⟨verdict.value, trained.gates + threshold.gates + verdict.gates⟩

def binaryBoostSelectionGateBound (cfg : RationalBoostParameters) (length w B G : ℕ) : ℕ :=
  cfg.weakCalls * B + registerOperationGateBound w + (cfg.weakCalls + 1) *
    (binaryMedianSampledWorkGateBound w cfg.blockSize cfg.blocks (binaryValidationSampleBound length w G) +
      binaryComparisonGateBound w + 1)

structure BinaryBoostReady {w : ℕ} (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w)
    (weak₀ : RationalWeakSearch Ω Seed) (η : BinaryFraction w) (f : Ω → BinaryFraction w)
    (s : BinaryBoostState Ω w) (d : RationalBoostRound Ω Seed cfg) (p q B G : ℕ) : Prop where
  stepValid : η.Valid
  stepCorrect : η.interpret = cfg.step
  stepFits : RationalWordFits p η.interpret
  sizeTwo : 2 ≤ p
  widthUpdate : fractionWidth (fractionWidth p) ≤ w
  widthValidation : q + unsignedBits cfg.blockSize + 1 ≤ w
  positiveBlock : 0 < cfg.blockSize
  labels : ∀ x, (f x).Valid ∧ RationalWordFits p (f x).interpret
  moves : ∀ m ∈ s.program, m.Fits p G
  scores : ∀ suffix, suffix <:+ s.program → ∀ x,
    RationalWordFits p (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x)
  trained : let residual := binaryBoostResidual η s.program f
    let a := evaluateRationalScore cfg.step s.erase.program
    let g₀ := rationalResidual (fun x => (f x).interpret) a
    ∀ seed, ∃ out, (weak residual seed).value = some out ∧ (weak residual seed).gates ≤ B ∧
      ∀ x, (out x).value.Valid ∧ (out x).value.interpret = weak₀ g₀ seed x ∧
        RationalWordFits p (out x).value.interpret ∧ (out x).gates ≤ G
  validation : let residual := binaryBoostResidual η s.program f
    let a := evaluateRationalScore η.interpret s.erase.program
    let g₀ := rationalResidual (fun x => (f x).interpret) a
    ∀ m ∈ (binaryBoostCandidates weak residual cfg.weakCalls d.1).value,
      ∃ D : ℤ, 0 < D ∧ D ≤ (2 : ℤ) ^ q ∧ ∀ x,
        ClearsDenominator D (g₀ x * m.erase.direction a x) ∧ |g₀ x * m.erase.direction a x| ≤ 1

theorem binaryBoostSelection_spec {w p q B G : ℕ} (cfg : RationalBoostParameters)
    (weak : BinaryWeakSearch Ω Seed w) (weak₀ : RationalWeakSearch Ω Seed)
    (η : BinaryFraction w) (f : Ω → BinaryFraction w) (s : BinaryBoostState Ω w)
    (d : RationalBoostRound Ω Seed cfg) (h : BinaryBoostReady cfg weak weak₀ η f s d p q B G) :
    let chosen := binaryBoostSelection cfg weak η f s d
    chosen.value.map BinaryScoreMove.erase = rationalBoostSelection cfg weak₀ (fun x => (f x).interpret) s.erase d ∧
      chosen.gates ≤ binaryBoostSelectionGateBound cfg s.program.length w B G ∧
      ∀ m, chosen.value = some m → m.Fits p G := by
  let residual := binaryBoostResidual η s.program f
  let a := evaluateRationalScore cfg.step s.erase.program
  let g₀ := rationalResidual (fun x => (f x).interpret) a
  let trained := binaryBoostCandidates weak residual cfg.weakCalls d.1
  let threshold := binaryCheckedOperation .add η η
  let test := binaryBoostTest cfg η threshold.value s.program f d.2
  let verdict := binaryFirstPassing test trained.value
  have hηw : fractionWidth p ≤ w := by
    have hw := h.widthUpdate
    change fractionWidth p + (fractionWidth p + 1) ≤ w at hw
    omega
  have htf := (RationalOp.add.eval_wordFits h.stepFits h.stepFits).mono hηw
  obtain ⟨ht, hte, htg⟩ := binaryCheckedOperation_spec .add η η h.stepValid h.stepValid htf
  have hte' : threshold.value.interpret = 2 * cfg.step := by
    change threshold.value.interpret = _
    rw [show threshold.value.interpret = _ from hte, RationalOp.eval, h.stepCorrect, two_mul]
  obtain ⟨hcs, hcm, hcl, hcg⟩ := binaryBoostCandidates_spec weak (weak₀ g₀) residual cfg.weakCalls d.1 p B G h.trained
  let V := binaryMedianSampledWorkGateBound w cfg.blockSize cfg.blocks (binaryValidationSampleBound s.program.length w G)
  let tp (move : RationalScoreMove Ω) := decide (2 * cfg.step ≤ rationalBoostEstimate cfg g₀ a d.2 move)
  have hcv (m : BinaryScoreMove Ω w) (hm : m ∈ trained.value) :
      (test m).value = tp m.erase ∧ (test m).gates ≤ V + binaryComparisonGateBound w + 1 := by
    obtain ⟨D, hD, hDc, hvalid⟩ := h.validation m hm
    obtain ⟨hv, he, hg⟩ := binaryBoostEstimate_spec cfg η h.stepValid h.stepCorrect h.stepFits
      h.sizeTwo h.widthUpdate s.program h.moves h.scores f h.labels m (hcm m hm) d.2 h.positiveBlock
      hD hDc (fun x => (hvalid x).1) (fun x => (hvalid x).2) h.widthValidation
    exact binaryBoostTest_spec cfg η threshold.value s.program f d.2 m ht hte' ⟨hv, he⟩ hg
  obtain ⟨hv, hvg⟩ := binaryFirstPassing_spec test trained.value (V + binaryComparisonGateBound w + 1)
    (fun m hm => (hcv m hm).2)
  have hf : (verdict.value.map BinaryScoreMove.erase) = (trained.value.map BinaryScoreMove.erase).find? tp := by
    rw [show verdict.value = _ from hv, List.find?_map]
    exact congrArg (Option.map BinaryScoreMove.erase)
      (list_find?_congr_on (fun m => (test m).value) (tp ∘ BinaryScoreMove.erase) trained.value
        (fun m hm => (hcv m hm).1))
  refine ⟨?_, ?_, ?_⟩
  · change verdict.value.map BinaryScoreMove.erase = _
    rw [hf, hcs]
    rfl
  · change trained.gates + threshold.gates + verdict.gates ≤ _
    have hh : verdict.gates ≤ (cfg.weakCalls + 1) * (V + binaryComparisonGateBound w + 1) := by
      exact hvg.trans (Nat.mul_le_mul_right _ hcl.le)
    exact Nat.add_le_add (Nat.add_le_add hcg htg) hh
  · intro m hsel
    have hm : trained.value.find? (fun m => (test m).value) = some m := hv.symm.trans hsel
    exact hcm m (List.mem_of_find?_eq_some hm)

def binaryBoostStep {w : ℕ} (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w)
    (η : BinaryFraction w) (f : Ω → BinaryFraction w) (s : BinaryBoostState Ω w)
    (d : RationalBoostRound Ω Seed cfg) : BinaryWork (BinaryBoostState Ω w) :=
  if s.stopped then ⟨s, 0⟩
  else
    let chosen := binaryBoostSelection cfg weak η f s d
    ⟨match chosen.value with
      | none => ⟨s.program, true⟩
      | some move => ⟨move :: s.program, false⟩, chosen.gates⟩

theorem binaryBoostStep_spec {w p q B G : ℕ} (cfg : RationalBoostParameters)
    (weak : BinaryWeakSearch Ω Seed w) (weak₀ : RationalWeakSearch Ω Seed)
    (η : BinaryFraction w) (f : Ω → BinaryFraction w) (s : BinaryBoostState Ω w)
    (d : RationalBoostRound Ω Seed cfg) (h : s.stopped = false → BinaryBoostReady cfg weak weak₀ η f s d p q B G) :
    (binaryBoostStep cfg weak η f s d).value.erase =
      rationalBoostStep cfg weak₀ (fun x => (f x).interpret) s.erase d ∧
      (binaryBoostStep cfg weak η f s d).gates ≤ binaryBoostSelectionGateBound cfg s.program.length w B G := by
  cases hs : s.stopped
  · obtain ⟨he, hg, _⟩ := binaryBoostSelection_spec cfg weak weak₀ η f s d (h hs)
    constructor
    · simp only [BinaryBoostState.erase, hs] at he
      simp only [binaryBoostStep, rationalBoostStep, BinaryBoostState.erase, hs, Bool.false_eq_true, if_false]
      rw [← he]
      cases (binaryBoostSelection cfg weak η f s d).value <;> rfl
    · simpa only [binaryBoostStep, hs, Bool.false_eq_true, if_false] using hg
  · simp only [binaryBoostStep, rationalBoostStep, hs, BinaryBoostState.erase, if_true, Nat.zero_le, and_self]

end LeanPapers.LowRankCuts
