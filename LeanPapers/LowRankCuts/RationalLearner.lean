import LeanPapers.LowRankCuts.RationalWeak
import LeanPapers.LowRankCuts.RationalBoosting

/-! The all-rational agnostic learner and the halfspace corollary. -/

namespace LeanPapers.LowRankCuts

abbrev RationalTrainingTape (n R : ℕ) (ε : ℚ) :=
  Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε)
    (rationalLogarithmicBoostParameters (rationalAgnosticBoostStep ε)))
    (rationalBoostCap (rationalAgnosticBoostStep ε))

def rationalTrainingParameters (ε : ℚ) : RationalBoostParameters :=
  rationalLogarithmicBoostParameters (rationalAgnosticBoostStep ε)

def rationalTrainingRounds (ε : ℚ) : ℕ := rationalBoostCap (rationalAgnosticBoostStep ε)

def rationalSpectralPredict (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (f : Cube (Fin (n + 1)) → ℚ) (cfg : RationalBoostParameters) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) rounds) :
    Cube (Fin (n + 1)) → ℚ :=
  @rationalBoostPredict (Cube (Fin (n + 1))) (RationalSweepSeed n R ε)
    cfg (rationalSpectralWeak n R ε order) f rounds draws

noncomputable section

/-- This extension serves the proof interface of real boosting. On rational
residuals it is the rational weak search. The compiled learner calls the
rational weak search directly. -/
private def rationalWeakModel (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1))) :
    WeakSearch (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) := by
  classical
  exact fun g seed =>
    if h : ∃ q, realCast q = g then realCast (rationalSpectralWeak n R ε order (Classical.choose h) seed)
    else realSpectralWeak n R (ε : ℝ) order g (Equiv.cast (rationalSweepSeed_eq n R ε) seed)

private theorem rationalWeakModel_cast (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℚ) (seed : RationalSweepSeed n R ε) :
    realCast (rationalSpectralWeak n R ε order g seed) = rationalWeakModel n R ε order (realCast g) seed := by
  classical
  let h : ∃ q, realCast q = realCast g := ⟨g, rfl⟩
  have hq : Classical.choose h = g := by
    funext x
    have hx : (Classical.choose h x : ℝ) = (g x : ℝ) := congrFun (Classical.choose_spec h) x
    exact_mod_cast hx
  rw [rationalWeakModel, dif_pos h, hq]

private theorem rationalWeakModel_bounded (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℝ) (seed : RationalSweepSeed n R ε) :
    IsBounded (rationalWeakModel n R ε order g seed) := by
  classical
  unfold rationalWeakModel
  split
  · intro x
    simp only [rationalSpectralWeak, rationalTerminalFinalize, realCast_apply, rationalClip_cast]
    exact abs_clip_le_one _
  · exact finalizePrefixSweep_bounded _ _ _ _ _

private theorem rationalWeakModel_failure {n R : ℕ} {ε : ℚ}
    (hε : 0 < (ε : ℝ)) (hε' : (ε : ℝ) < 1 / 2)
    (order : Equiv.Perm (Fin (n + 1))) (g c : Cube (Fin (n + 1)) → ℝ)
    (hg : IsBounded g) (hc : IsSigned c)
    (hcuts : HasLowRankCuts order c R ((ε : ℝ) / (128 * ((n + 1 : ℕ) : ℝ))))
    (hedge : (ε : ℝ) / 8 ≤ correlation g c) :
    eventMass (fun seed => correlation g (rationalWeakModel n R ε order g seed) < ((ε : ℝ) / 8) ^ 2 / 64) ≤
      1 / 4 := by
  classical
  by_cases h : ∃ q, realCast q = g
  · obtain ⟨q, rfl⟩ := h
    simp_rw [← rationalWeakModel_cast]
    exact rationalSpectralWeak_failure hε hε' order q c hg hc hcuts hedge
  · simp only [rationalWeakModel, dif_neg h]
    let e := Equiv.cast (rationalSweepSeed_eq n R ε)
    let P : RealSweepSeed n R (ε : ℝ) → Prop := fun seed =>
      correlation g (realSpectralWeak n R (ε : ℝ) order g seed) < ((ε : ℝ) / 8) ^ 2 / 64
    change eventMass (fun seed => P (e seed)) ≤ 1 / 4
    change average (fun seed => indicator P (e seed)) ≤ 1 / 4
    rw [average_equiv e (indicator P)]
    exact realSpectralWeak_failure hε hε' order g c hg hc hcuts hedge

/-- Theorem 2.2 for a predictor trained using only exact rational arithmetic
and signed membership labels. -/
theorem rationalSpectral_agnostic_probability {n R : ℕ} {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (order : Equiv.Perm (Fin (n + 1)))
    (C : Set (Cube (Fin (n + 1)) → ℝ)) (hnonempty : C.Nonempty)
    (f : Cube (Fin (n + 1)) → ℚ) (hf : IsSigned (realCast f))
    (hC : ∀ c ∈ C, IsSigned c ∧ HasLowRankCuts order c R ((ε : ℝ) / (128 * ((n + 1 : ℕ) : ℝ)))) :
    2 / 3 ≤ eventMass (fun draws : RationalTrainingTape n R ε =>
      signedError (realCast f) (realCast (rationalSpectralPredict n R ε order f
        (rationalTrainingParameters ε) (rationalTrainingRounds ε) draws)) ≤
        sInf (signedError (realCast f) '' C) + (ε : ℝ)) := by
  let Ω := Cube (Fin (n + 1))
  let Seed := RationalSweepSeed n R ε
  let w := rationalWeakModel n R ε order
  let η := rationalAgnosticBoostStep ε
  let cfg := rationalLogarithmicBoostParameters η
  let M := rationalBoostCap η
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hεR' : (ε : ℝ) < 1 / 2 := by
    rw [← show ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) by norm_num]
    exact_mod_cast hε'
  have hs := agnosticBoost_finite_probability w (fun g seed _ => rationalWeakModel_bounded n R ε order g seed)
    C (fun c hc => (hC c hc).1.isBounded) hnonempty (realCast f) hf.isBounded hεR hεR' (by
      intro g hg hc
      obtain ⟨c, hc, hedge⟩ := hc
      exact rationalWeakModel_failure hεR hεR' order g c hg (hC c hc).1 (hC c hc).2 hedge)
  let success (b : BoostParameters) (m : ℕ) :=
    eventMass (fun draws : Samples (BoostRound Ω Seed b) m =>
      signedError (realCast f) (boostPredict b w (realCast f) m draws) ≤
        sInf (signedError (realCast f) '' C) + (ε : ℝ))
  have hb : 2 / 3 ≤ success cfg.toReal M := by
    change 2 / 3 ≤ success (rationalLogarithmicBoostParameters η).toReal (rationalBoostCap η)
    unfold η
    rw [rationalLogarithmicBoostParameters_eq, rationalBoostCap_eq, rationalAgnosticBoostStep_cast]
    exact hs
  refine hb.trans (eventMass_mono (fun draws h => ?_))
  dsimp only [rationalSpectralPredict]
  rw [rationalBoostPredict_cast (rationalTrainingParameters ε) (rationalSpectralWeak n R ε order) w
    (rationalWeakModel_cast n R ε order)]
  exact h

def rationalHalfspaceRank (n : ℕ) (ε : ℚ) : ℕ :=
  ⌈4 / (ε / (128 * (n : ℚ))) ^ 2⌉₊ + 1

theorem rationalHalfspaceRank_eq (n : ℕ) (ε : ℚ) :
    rationalHalfspaceRank n ε = ⌈4 / ((ε : ℝ) / (128 * (n : ℝ))) ^ 2⌉₊ + 1 := by
  unfold rationalHalfspaceRank
  congr 1
  rw [← ratNatCeil_cast]
  congr 1
  push_cast
  rfl

/-- Theorem 1.1 for Boolean labels and exact rational training. -/
theorem rationalSpectral_halfspaces_probability {n : ℕ} {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (order : Equiv.Perm (Fin (n + 1))) (f : Cube (Fin (n + 1)) → Bool) :
    let labels := rationalBit ∘ f
    2 / 3 ≤ eventMass (fun draws : RationalTrainingTape n (rationalHalfspaceRank (n + 1) ε) ε =>
      signedError (realCast labels)
        (realCast (rationalSpectralPredict n (rationalHalfspaceRank (n + 1) ε) ε order labels
          (rationalTrainingParameters ε) (rationalTrainingRounds ε) draws)) ≤
      sInf (signedError (realCast labels) '' halfspaceClass (n + 1)) + (ε : ℝ)) := by
  have hnonempty : (halfspaceClass (n + 1)).Nonempty := ⟨halfspace (fun _ => 0) 0, _, 0, rfl⟩
  have hf : IsSigned (realCast (rationalBit ∘ f)) := by
    intro x
    cases hx : f x <;> simp [rationalBit, hx]
  apply rationalSpectral_agnostic_probability hε hε' order _ hnonempty _ hf
  intro c hc
  obtain ⟨w, θ, rfl⟩ := hc
  refine ⟨signed_isSigned _, ?_⟩
  rw [rationalHalfspaceRank_eq]
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  exact halfspace_lowRankCuts order w θ _ (by positivity)

end
end LeanPapers.LowRankCuts
