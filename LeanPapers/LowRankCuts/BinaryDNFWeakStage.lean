import LeanPapers.LowRankCuts.BinaryGraphParameters
import LeanPapers.LowRankCuts.BinaryWeakValidation
import LeanPapers.LowRankCuts.DNFWeakDenominator

/-! Binary arithmetic for graph estimates, spectral proposals and validation on a supplied DNF tape. -/

namespace LeanPapers.LowRankCuts

def binaryWeakModelSamples {Ω Seed : Type*} {w : ℕ}
    (weak : Seed → BinaryWork (Option (BinaryWeakModel Ω w))) (a : ℕ) (t : Samples Seed a) :
    BinaryWork (List (BinaryWeakModel Ω w)) :=
  let trials := sampleValues weak a t
  ⟨trials.map (fun run => run.value.getD (fun _ => ⟨binaryFractionZero w, 0⟩)),
    (trials.map BinaryWork.gates).sum⟩

theorem binaryWeakModelSamples_spec {Ω Seed : Type*} {w B V : ℕ}
    (weak : Seed → BinaryWork (Option (BinaryWeakModel Ω w))) (weak₀ : Seed → Ω → ℚ)
    (a : ℕ) (t : Samples Seed a)
    (hweak : ∀ seed, ∃ model, (weak seed).value = some model ∧ (weak seed).gates ≤ B ∧
      model.erase = weak₀ seed ∧ ∀ x, (model x).value.Valid ∧ (model x).gates ≤ V) :
    let models := binaryWeakModelSamples weak a t
    models.value.map BinaryWeakModel.erase = sampleValues weak₀ a t ∧ models.value.length = a ∧
      models.gates ≤ a * B ∧
      ∀ model ∈ models.value, ∃ seed, model.erase = weak₀ seed ∧ ∀ x, (model x).value.Valid ∧ (model x).gates ≤ V := by
  induction a with
  | zero => simp [binaryWeakModelSamples, sampleValues]
  | succ a ih =>
    obtain ⟨head, hv, hg, he, hp⟩ := hweak t.1
    obtain ⟨hsem, hlen, hcost, hmem⟩ := ih t.2
    dsimp only [binaryWeakModelSamples] at hsem hlen hcost hmem ⊢
    simp only [sampleValues, List.map_cons, hv, Option.getD_some, List.length_cons, List.sum_cons, he, hsem, hlen]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · exact (Nat.add_le_add hg hcost).trans_eq (by rw [Nat.succ_mul, Nat.add_comm])
    · intro model hm
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨t.1, he, hp⟩
      · exact hmem model ht

def binaryDNFTrialProposal {n rank w : ℕ} (sweepε : ℚ) (g : BinaryWeakModel (Cube (Fin (n + 1))) w)
    (bag : Fin (n + 1) → Finset (Fin (n + 1)))
    (trial : (Fin (n + 1) → Bool) × RationalSweepSeed n rank sweepε) :=
  binarySpectralWeakModel n rank sweepε
    (executableBagOrder bag (Finset.univ.filter (fun v => trial.1 v = true))).symm g trial.2

def binaryDNFScoreFromTapes {n rank a m b graphSamples w : ℕ} (s r k : ℕ)
    (γ sweepε validationEdge : ℚ) (g : BinaryWeakModel (Cube (Fin (n + 1))) w)
    (z : EnergyTape (Fin (n + 1)) graphSamples × EnergyTape (Fin (n + 1)) graphSamples)
    (t : Samples ((Fin (n + 1) → Bool) × RationalSweepSeed n rank sweepε) a)
    (pool : Samples (Samples (Cube (Fin (n + 1))) m) b) :
    BinaryWork (BinaryWeakModel (Cube (Fin (n + 1))) w) :=
  let graph := binaryClosedBags g z.1 z.2 (BinaryFraction.encodeRat w (rationalCommonDNFPrecision (n + 1) s r k γ))
    (BinaryFraction.encodeRat w (rationalCommonDNFThreshold s r k γ))
  let models := binaryWeakModelSamples (binaryDNFTrialProposal sweepε g graph.value) a t
  let selected := binaryWeakValidate g models.value (BinaryFraction.encodeRat w (3 * validationEdge / 4)) m b pool
  ⟨selected.value, graph.gates + models.gates + selected.gates⟩

def binaryDNFProposalTrainGateBound (n rank : ℕ) (sweepε : ℚ) (w G : ℕ) : ℕ :=
  let K := rationalSweepWidth (n + 1) rank sweepε
  let d := rationalSweepTerminalDim n rank sweepε
  binaryWeakModelGateBound n K w (rationalBlockSamples (rationalCovTolerance K)) (realPrefixBlocks n K)
    (rationalBlockSamples (rationalTerminalTolerance d sweepε)) (sweepConfidenceBlocks d) G

def binaryDNFStageGateBound (n rank a m b graphSamples w G : ℕ) (sweepε : ℚ) : ℕ :=
  let K := rationalSweepWidth (n + 1) rank sweepε
  binaryClosedBagsGateBound (n + 1) w graphSamples G + a * binaryDNFProposalTrainGateBound n rank sweepε w G +
    a * binaryWeakTrialTestGateBound w m b G (binaryTerminalScoreGateBound n K w)

def binaryDNFStageWidth (n rank m graphSamples p q v : ℕ) (sweepε : ℚ) : ℕ :=
  let K := rationalSweepWidth (n + 1) rank sweepε
  let d := rationalSweepTerminalDim n rank sweepε
  binaryClosedBagsWidth graphSamples (p + 1) q +
    binaryWeakModelWidth n K (p + 1) (rationalBlockSamples (rationalCovTolerance K))
      (rationalBlockSamples (rationalTerminalTolerance d sweepε)) +
    (2 * p + spectralWeakFactorBits n rank sweepε + 1 + unsignedBits m + 1) + v + 1

theorem binaryDNFScoreFromTapes_spec {n rank a m b graphSamples w p q v G : ℕ} (s r k : ℕ)
    (γ sweepε validationEdge : ℚ) (g : BinaryWeakModel (Cube (Fin (n + 1))) w)
    (g₀ : Cube (Fin (n + 1)) → ℚ) (hg : ∀ x, (g x).value.Valid ∧ g.erase x = g₀ x ∧ (g x).gates ≤ G)
    (hmag : ∀ x, |g₀ x| ≤ 1)
    (z : EnergyTape (Fin (n + 1)) graphSamples × EnergyTape (Fin (n + 1)) graphSamples)
    (t : Samples ((Fin (n + 1) → Bool) × RationalSweepSeed n rank sweepε) a)
    (pool : Samples (Samples (Cube (Fin (n + 1))) m) b)
    (hz : 0 < graphSamples) (hm : 0 < m)
    {E : ℤ} (hE : 0 < E) (hcap : E ≤ (2 : ℤ) ^ p) (hclear : ∀ x, ClearsDenominator (E * 2) (g₀ x))
    (hη : RationalWordFits q (rationalCommonDNFPrecision (n + 1) s r k γ))
    (hτ : RationalWordFits q (rationalCommonDNFThreshold s r k γ))
    (ht : RationalWordFits v (3 * validationEdge / 4))
    (hw : binaryDNFStageWidth n rank m graphSamples p q v sweepε ≤ w) :
    let out := binaryDNFScoreFromTapes s r k γ sweepε validationEdge g z t pool
    out.value.erase = rationalDNFScoreFromTapes s r k γ sweepε validationEdge g₀ z t pool ∧
      out.gates ≤ binaryDNFStageGateBound n rank a m b graphSamples w G sweepε ∧
      ∀ x, (out.value x).value.Valid ∧ (out.value x).gates ≤
        binaryTerminalScoreGateBound n (rationalSweepWidth (n + 1) rank sweepε) w := by
  let η := BinaryFraction.encodeRat w (rationalCommonDNFPrecision (n + 1) s r k γ)
  let τ := BinaryFraction.encodeRat w (rationalCommonDNFThreshold s r k γ)
  let threshold := BinaryFraction.encodeRat w (3 * validationEdge / 4)
  let graph := binaryClosedBags g z.1 z.2 η τ
  let bag := rationalCommonDNFBags (n + 1) s r k γ g₀ z
  let K := rationalSweepWidth (n + 1) rank sweepε
  let d := rationalSweepTerminalDim n rank sweepε
  let F := spectralWeakFactorBits n rank sweepε
  let B := binaryDNFProposalTrainGateBound n rank sweepε w G
  let V := binaryTerminalScoreGateBound n K w
  have hwGraph : binaryClosedBagsWidth graphSamples (p + 1) q ≤ w := by
    dsimp only [binaryDNFStageWidth] at hw
    omega
  have hwSpectral : binaryWeakModelWidth n K (p + 1)
      (rationalBlockSamples (rationalCovTolerance K)) (rationalBlockSamples (rationalTerminalTolerance d sweepε)) ≤ w := by
    dsimp only [binaryDNFStageWidth, K, d] at hw ⊢
    omega
  have hwValidate : (2 * p + F + 1) + unsignedBits m + 1 ≤ w := by
    dsimp only [binaryDNFStageWidth, F] at hw ⊢
    omega
  have hqw : q ≤ w := by unfold binaryClosedBagsWidth fractionWidth binaryGraphEstimateBits at hwGraph; omega
  have hvw : v ≤ w := by dsimp only [binaryDNFStageWidth] at hw; omega
  have hw₀ : 0 < w := by dsimp only [binaryDNFStageWidth] at hw; omega
  obtain ⟨hηv, hηe⟩ := BinaryFraction.encodeRat_spec (hη.mono hqw)
  obtain ⟨hτv, hτe⟩ := BinaryFraction.encodeRat_spec (hτ.mono hqw)
  obtain ⟨htv, hte⟩ := BinaryFraction.encodeRat_spec (ht.mono hvw)
  have hEP : E * 2 ≤ (2 : ℤ) ^ (p + 1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hcap (by decide)
  obtain ⟨hgraph, hcgraph⟩ := binaryClosedBags_spec g g₀ hg (mul_pos hE (by decide)) hEP hclear hmag
    z.1 z.2 hz η τ hηv hτv (hηe.symm ▸ hη) (hτe.symm ▸ hτ) hwGraph
  have heGraph : graph.value = bag := hgraph.trans (by rw [hηe, hτe]; rfl)
  let trial (u : (Fin (n + 1) → Bool) × RationalSweepSeed n rank sweepε) :=
    binaryDNFTrialProposal sweepε g graph.value u
  let trial₀ (u : (Fin (n + 1) → Bool) × RationalSweepSeed n rank sweepε) :=
    rationalSpectralWeak n rank sweepε (executableBagOrder bag (Finset.univ.filter (fun v => u.1 v = true))).symm g₀ u.2
  have htmodel (u : (Fin (n + 1) → Bool) × RationalSweepSeed n rank sweepε) :
      ∃ model, (trial u).value = some model ∧ (trial u).gates ≤ B ∧
        BinaryWeakModel.erase model = trial₀ u ∧ ∀ x, (model x).value.Valid ∧ (model x).gates ≤ V := by
    let order := (executableBagOrder bag (Finset.univ.filter (fun v => u.1 v = true))).symm
    obtain ⟨model, hv, hc, he⟩ := binarySpectralWeakModel_spec n rank sweepε order g g₀
      (fun x => ⟨(hg x).1, (hg x).2.1⟩) hmag (fun x => (hg x).2.2) u.2
      (mul_pos hE (by decide)) hEP hclear hwSpectral
    have ht : trial u = binarySpectralWeakModel n rank sweepε order g u.2 := by
      unfold trial binaryDNFTrialProposal
      rw [heGraph]
    exact ⟨model, ht ▸ hv, ht ▸ hc, funext fun x => (he x).2.1,
      fun x => ⟨(he x).1, (he x).2.2⟩⟩
  let models := binaryWeakModelSamples trial a t
  obtain ⟨hsem, hlen, hcmodel, hmodels⟩ := binaryWeakModelSamples_spec trial trial₀ a t htmodel
  have hprod (h : BinaryWeakModel (Cube (Fin (n + 1))) w) (hh : h ∈ models.value) :
      ∃ D : ℤ, 0 < D ∧ D ≤ (2 : ℤ) ^ (2 * p + F + 1) ∧
        ∀ x, ClearsDenominator D (g.erase x * h.erase x) ∧ |g.erase x * h.erase x| ≤ 1 := by
    obtain ⟨seed, he, _⟩ := hmodels h hh
    let order := (executableBagOrder bag (Finset.univ.filter (fun v => seed.1 v = true))).symm
    obtain ⟨H, hH, hHc, hh₀⟩ := rationalSpectralWeak_relative_den n rank sweepε order E g₀ hclear seed.2
    have hc : E * H ≤ (2 : ℤ) ^ (p + F) := by
      rw [pow_add]
      exact mul_le_mul hcap (hHc.trans (rationalWeakDenFactorBound_bits n rank sweepε)) hH.le (by positivity)
    refine ⟨(E * 2) * (E * H), by positivity, ?_, fun x => ?_⟩
    · rw [show 2 * p + F + 1 = (p + 1) + (p + F) by omega, pow_add]
      exact mul_le_mul hEP hc (by positivity) (by positivity)
    · rw [(hg x).2.1, he]
      refine ⟨(hclear x).mul (hh₀ x), ?_⟩
      rw [abs_mul, ← one_mul (1 : ℚ)]
      exact mul_le_mul (hmag x) (rationalSpectralWeak_abs_le_one n rank sweepε order g₀ seed.2 x)
        (abs_nonneg _) (by decide)
  obtain ⟨hsel, hcsel, hvalid⟩ := binaryWeakValidate_spec g (fun x => ⟨(hg x).1, (hg x).2.2⟩)
    models.value (fun h hh => (hmodels h hh).choose_spec.2) threshold htv hw₀ pool hm hprod hwValidate
  refine ⟨?_, ?_, hvalid⟩
  · change (binaryWeakValidate g models.value threshold m b pool).value.erase = _
    rw [hsel, show models.value.map BinaryWeakModel.erase = _ from hsem, show threshold.interpret = _ from hte]
    have he : g.erase = g₀ := funext fun x => (hg x).2.1
    rw [he]
    rfl
  · change graph.gates + models.gates + (binaryWeakValidate g models.value threshold m b pool).gates ≤ _
    have hcsel' : (binaryWeakValidate g models.value threshold m b pool).gates ≤
        a * binaryWeakTrialTestGateBound w m b G V :=
      hcsel.trans (Nat.mul_le_mul_right _ hlen.le)
    exact Nat.add_le_add (Nat.add_le_add hcgraph hcmodel) hcsel'

end LeanPapers.LowRankCuts
