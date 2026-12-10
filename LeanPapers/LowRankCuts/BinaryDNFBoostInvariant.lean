import LeanPapers.LowRankCuts.BinaryDNFBoostBounds

/-! The persistent score program keeps the size bounds of its historical suffixes. -/

namespace LeanPapers.LowRankCuts

def BinaryBoostDenInvariant {Ω : Type*} {w : ℕ} (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (M p G L k : ℕ) (s : BinaryBoostState Ω w) : Prop :=
  s.program.length ≤ min k M ∧
    (∀ move ∈ s.program, move.Fits p G) ∧
    (∀ suffix, suffix <:+ s.program → ∀ x,
      RationalWordFits p (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x)) ∧
    ∃ e : ℤ, 0 < e ∧ e ≤ (2 : ℤ) ^ (k * L) ∧
      ∀ x, ClearsDenominator e (evaluateRationalScore cfg.step s.erase.program x)

theorem BinaryBoostDenInvariant.initial {Ω : Type*} {w M p G L : ℕ} (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (hp : 2 ≤ p) : BinaryBoostDenInvariant (Ω := Ω) cfg η M p G L 0 ⟨[], false⟩ := by
  refine ⟨by simp, by simp, ?_, 1, by decide, by simp, fun _ => ClearsDenominator.zero 1⟩
  intro xs hx x
  have hzero : RationalWordFits 2 (0 : ℚ) := by unfold RationalWordFits; decide
  simpa only [List.suffix_nil.mp hx, List.map_nil, evaluateRationalScore] using hzero.mono hp

theorem BinaryBoostDenInvariant.advance {Ω Seed : Type*} {w M p q B G L k : ℕ}
    (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w) (weak₀ : RationalWeakSearch Ω Seed)
    (η : BinaryFraction w) (hηe : η.interpret = cfg.step) (f : Ω → BinaryFraction w)
    (s : BinaryBoostState Ω w) (d : RationalBoostRound Ω Seed cfg)
    (hk : k < M) (hp : M * L + 1 ≤ p) (hs : BinaryBoostDenInvariant cfg η M p G L k s)
    (hready : s.stopped = false → BinaryBoostReady cfg weak weak₀ η f s d p q B G)
    (hdenStep : ∀ {e : ℤ}, 0 < e → e ≤ (2 : ℤ) ^ (k * L) →
      (∀ x, ClearsDenominator e (evaluateRationalScore cfg.step s.erase.program x)) →
      ∃ e' : ℤ, 0 < e' ∧ e' ≤ (2 : ℤ) ^ ((k + 1) * L) ∧
        ∀ x, ClearsDenominator e' (evaluateRationalScore cfg.step
          (rationalBoostStep cfg weak₀ (fun x => (f x).interpret) s.erase d).program x)) :
    BinaryBoostDenInvariant cfg η M p G L (k + 1) (binaryBoostStep cfg weak η f s d).value := by
  let next := (binaryBoostStep cfg weak η f s d).value
  obtain ⟨he, _⟩ := binaryBoostStep_spec cfg weak weak₀ η f s d hready
  obtain hp' | ⟨move, hp', hm⟩ := binaryBoostStep_program cfg weak weak₀ η f s d hready
  · obtain ⟨hlen, hm, hscore, e, he, hec, hclear⟩ := hs
    refine ⟨?_, ?_, ?_, e, he, ?_, ?_⟩
    · change next.program.length ≤ _
      rw [hp']
      exact hlen.trans (min_le_min_right _ (Nat.le_succ _))
    · change ∀ m ∈ next.program, m.Fits p G
      rw [hp']
      exact hm
    · change ∀ suffix, suffix <:+ next.program → ∀ x,
        RationalWordFits p (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x)
      rw [hp']
      exact hscore
    · exact hec.trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right L (Nat.le_succ _)))
    · intro x
      change ClearsDenominator e (evaluateRationalScore cfg.step (next.program.map BinaryScoreMove.erase) x)
      rw [hp']
      exact hclear x
  · obtain ⟨hlen, hmem, hscore, e, hep, hec, hclear⟩ := hs
    obtain ⟨E, hE, hEc, hEc'⟩ := hdenStep hep hec hclear
    have hclear' (x : Ω) : ClearsDenominator E (evaluateRationalScore cfg.step next.erase.program x) := by
      rw [show next.erase = _ from he]
      exact hEc' x
    have hfit (x : Ω) : RationalWordFits p (evaluateRationalScore η.interpret
        (next.program.map BinaryScoreMove.erase) x) := by
      have hEc'' := hEc.trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right L hk))
      have hmag : |evaluateRationalScore cfg.step next.erase.program x| ≤ (2 : ℚ) ^ (0 : ℕ) := by
        simpa only [pow_zero] using evaluateRationalScore_abs_le_one cfg.step next.erase.program x
      rw [hηe]
      exact (rationalEncodingBound_of_common_den hE hEc'' (hclear' x) hmag).wordFits_of_le hp
        (by simpa only [Nat.add_zero] using hp)
    refine ⟨?_, ?_, ?_, E, hE, hEc, hclear'⟩
    · change next.program.length ≤ _
      rw [hp', List.length_cons]
      exact le_min (Nat.add_le_add_right (hlen.trans (Nat.min_le_left _ _)) _)
        (Nat.add_le_add_right (hlen.trans (Nat.min_le_left _ _)) _ |>.trans hk)
    · intro m h
      change m ∈ next.program at h
      rw [hp'] at h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hm
      · exact hmem m hh
    · intro suffix h x
      change suffix <:+ next.program at h
      rw [hp', List.suffix_cons_iff] at h
      rcases h with hh | hh
      · rw [hh, ← hp']
        exact hfit x
      · exact hscore suffix hh x

end LeanPapers.LowRankCuts
