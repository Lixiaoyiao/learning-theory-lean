import LeanPapers.LowRankCuts.RationalPrefix

/-! Probability and trace certification for the executable rational prefix sweep. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

theorem rationalStage_failure_bound {n K j m b : ℕ} (hK : 0 < K)
    (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℚ) (hg : IsBounded (realCast g)) (p : PrefixChain j (retainedDimension K j))
    (hp : UniformON (fun i => realCast (p.basis i)))
    (hm : 0 < m) (hb : 0 < b) {t : ℝ} (ht : 0 < t)
    (hsize : 64 / t ^ 2 ≤ (m : ℝ)) (htolerance : t ≤ 1 / (100 * (K : ℝ) ^ 2)) :
    eventMass (fun pool : CutPool n (j + 1) m b => ¬rationalStageOkay order hj g p pool) ≤
      (2 * (K : ℝ)) ^ 2 * (19 / 32 : ℝ) ^ b := by
  let e := cutView order (j + 1) hj
  let φ := fun i => realCast (rationalCandidate p i)
  have hd : ((2 * retainedDimension K j : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (retainedDimension_bound hK j)
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have ht' : ((2 * retainedDimension K j : ℕ) : ℝ) * (t / 2) ≤ 1 / (100 * (K : ℝ)) := by
    calc
      _ ≤ (2 * (K : ℝ)) * (t / 2) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ (2 * (K : ℝ)) * ((1 / (100 * (K : ℝ) ^ 2)) / 2) := by
        apply mul_le_mul_of_nonneg_left (by linarith [htolerance]) (by positivity)
      _ = _ := by field_simp
  have hfail := covarianceMedian_frobenius_confidence (realCast g ∘ e) (fun z => hg (e z)) φ
    (rationalCandidate_ON p hp) hm hb ht hsize
  simp only [Fintype.card_fin] at hfail
  have hsub : eventMass (fun pool : CutPool n (j + 1) m b => ¬rationalStageOkay order hj g p pool) ≤
      eventMass (fun pool => ((2 * retainedDimension K j : ℕ) : ℝ) * (t / 2) <
        frobenius (covarianceMedian (realCast g ∘ e) φ m b pool - covarianceMatrix (realCast g ∘ e) φ)) := by
    apply eventMass_mono
    intro pool hp
    unfold rationalStageOkay at hp
    rw [rationalStageCovariance_cast] at hp
    exact lt_of_le_of_lt ht' (lt_of_not_ge hp)
  refine hsub.trans (hfail.trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mpr hd) (by positivity)

theorem rationalPrefix_failure_bound {n K m b : ℕ} (hK : 0 < K)
    (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℚ) (hg : IsBounded (realCast g))
    (hm : 0 < m) (hb : 0 < b) {t : ℝ} (ht : 0 < t)
    (hsize : 64 / t ^ 2 ≤ (m : ℝ)) (htolerance : t ≤ 1 / (100 * (K : ℝ) ^ 2))
    (j : ℕ) (hj : j ≤ n) :
    eventMass (fun z : PrefixTape n m b j => ¬rationalPrefixOkay n K m b order g j hj z) ≤
      (j : ℝ) * ((2 * (K : ℝ)) ^ 2 * (19 / 32 : ℝ) ^ b) := by
  classical
  let δ := (2 * (K : ℝ)) ^ 2 * (19 / 32 : ℝ) ^ b
  induction j with
  | zero =>
    have he : indicator (fun z : PrefixTape n m b 0 =>
        ¬rationalPrefixOkay n K m b order g 0 hj z) = fun _ => 0 := by
      funext z
      simp [rationalPrefixOkay, indicator]
    unfold eventMass
    rw [he, average_const]
    norm_num
  | succ j ih =>
    have hj' : j ≤ n := by omega
    have hjs : j < n := by omega
    let P : PrefixTape n m b j → Prop := fun p => ¬rationalPrefixOkay n K m b order g j hj' p
    let T : PrefixTape n m b j × CutPool n (j + 1) m b → Prop :=
      fun z => ¬rationalStageOkay order hjs g (sampleRationalPrefix n K m b order g j hj' z.1) z.2
    have hsub : eventMass (fun z : PrefixTape n m b j × CutPool n (j + 1) m b =>
        ¬rationalPrefixOkay n K m b order g (j + 1) hj z) ≤
        eventMass (fun z => P z.1 ∨ T z) := by
      apply eventMass_mono
      intro z hz
      exact not_and_or.mp hz
    have h₁ : eventMass (fun z : PrefixTape n m b j × CutPool n (j + 1) m b => P z.1) ≤
        (j : ℝ) * δ := by
      rw [eventMass_prod_condition]
      have h : (fun x => eventMass (fun _ : CutPool n (j + 1) m b => P x)) = indicator P := by
        funext x
        exact average_const (Ω := CutPool n (j + 1) m b) _
      rw [h]
      exact ih hj'
    have h₂ : eventMass T ≤ δ := by
      rw [eventMass_prod_condition, ← average_const (Ω := PrefixTape n m b j) δ]
      apply average_mono
      intro p
      exact rationalStage_failure_bound hK order hjs g hg (sampleRationalPrefix n K m b order g j hj' p)
        (sampleRationalPrefix_ON n K m b order g j hj' p) hm hb ht hsize htolerance
    have h := hsub.trans ((eventMass_or_le _ _).trans (add_le_add h₁ h₂))
    change _ ≤ (↑(j + 1) : ℝ) * δ
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact h

end

def rationalTerminalBasis {n d : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (p : PrefixChain n d) (i : Fin (2 * d)) : Cube (Fin (n + 1)) → ℚ :=
  rationalCandidate p i ∘ (fullPrefixEquiv order).symm

noncomputable section

def generatedRationalPrefixRun (n K m b : ℕ) (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℚ) (z : PrefixTape (n + 1) m b n) :
    PrefixSweepRun (n + 1) (2 * retainedDimension K n) :=
  let p := sampleRationalPrefix (n + 1) K m b order g n (Nat.le_succ n) z
  ⟨rationalPrefixTrace (n + 1) K m b order g n (Nat.le_succ n) z,
    fun i => realCast (rationalTerminalBasis order p i)⟩

theorem generatedRationalPrefixRun_valid (n K m b : ℕ) (hK : 0 < K) (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℚ) (hg : IsBounded (realCast g)) (z : PrefixTape (n + 1) m b n)
    (h : rationalPrefixOkay (n + 1) K m b order g n (Nat.le_succ n) z) :
    (generatedRationalPrefixRun n K m b order g z).Valid order K (realCast g) := by
  let p := sampleRationalPrefix (n + 1) K m b order g n (Nat.le_succ n) z
  let φ := fun i => realCast (rationalCandidate p i)
  have hs := rationalPrefixTrace_valid (n + 1) K m b hK order g hg n (Nat.le_succ n) z h
  have hon : UniformON φ := rationalCandidate_ON p
    (sampleRationalPrefix_ON (n + 1) K m b order g n (Nat.le_succ n) z)
  refine ⟨hs.1, ?_, ?_, ?_⟩
  · intro j hj
    exact hs.2 j (by omega)
  · intro i j
    change correlation (φ i ∘ (fullPrefixEquiv order).symm)
      (φ j ∘ (fullPrefixEquiv order).symm) = _
    rw [correlation_equiv]
    exact hon i j
  · change rationalPrefixTrace _ _ _ _ order g n (Nat.le_succ n) z (n + 1 - 1) =
      orthogonalExpansion (realCast g) (fun i => φ i ∘ (fullPrefixEquiv order).symm)
    rw [Nat.add_sub_cancel, rationalPrefixTrace_current]
    rw [← projectAt_rationalCandidate order (Nat.lt_succ_self n) (realCast g) p]
    exact projectAt_full order (realCast g) φ

theorem generatedRationalPrefixRun_failure (n K m b : ℕ) (hK : 0 < K)
    (order : Equiv.Perm (Fin (n + 1))) (g : Cube (Fin (n + 1)) → ℚ) (hg : IsBounded (realCast g))
    (hm : 0 < m) (hb : 0 < b) {t : ℝ} (ht : 0 < t)
    (hsize : 64 / t ^ 2 ≤ (m : ℝ)) (htolerance : t ≤ 1 / (100 * (K : ℝ) ^ 2)) :
    eventMass (fun z => ¬(generatedRationalPrefixRun n K m b order g z).Valid order K (realCast g)) ≤
      (n : ℝ) * ((2 * (K : ℝ)) ^ 2 * (19 / 32 : ℝ) ^ b) := by
  refine (eventMass_mono (fun z hz hgood => hz (generatedRationalPrefixRun_valid n K m b hK order g hg z hgood))).trans ?_
  exact rationalPrefix_failure_bound hK order g hg hm hb ht hsize htolerance n (Nat.le_succ n)

end
end LeanPapers.LowRankCuts
