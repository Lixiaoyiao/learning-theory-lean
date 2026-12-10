import LeanPapers.LowRankCuts.RationalChain
import LeanPapers.LowRankCuts.CovarianceNorm

/-! The sampled prefix sweep with rational covariances and retained maps. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

def rationalSymmetricSuffix {X Y : Type*} (g : X × Y → ℚ) (φ ψ : X → ℚ)
    (z : Y × (X × X)) : ℚ :=
  (g (z.2.1, z.1) * g (z.2.2, z.1) * φ z.2.1 * ψ z.2.2 +
    g (z.2.1, z.1) * g (z.2.2, z.1) * ψ z.2.1 * φ z.2.2) / 2

def rationalStageCovariance {n j d m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℚ) (p : PrefixChain j d) (pool : CutPool n (j + 1) m b) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℚ :=
  fun i k => rationalMedianOfMeans (rationalSymmetricSuffix (g ∘ cutView order (j + 1) hj)
    (rationalCandidate p i) (rationalCandidate p k)) m b pool

theorem rationalStageCovariance_symm {n j d m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℚ) (p : PrefixChain j d) (pool : CutPool n (j + 1) m b) :
    (rationalStageCovariance order hj g p pool)ᵀ = rationalStageCovariance order hj g p pool := by
  ext i k
  change rationalMedianOfMeans _ m b pool = rationalMedianOfMeans _ m b pool
  congr 1
  funext z
  exact congrArg (· / 2) (add_comm _ _)

theorem rationalStageCovariance_cast {n j d m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℚ) (p : PrefixChain j d) (pool : CutPool n (j + 1) m b) :
    realMatrix (rationalStageCovariance order hj g p pool) =
      covarianceMedian (realCast g ∘ cutView order (j + 1) hj)
        (fun i => realCast (rationalCandidate p i)) m b pool := by
  ext i k
  change (rationalMedianOfMeans _ m b pool : ℝ) = medianOfMeans _ m b pool
  rw [rationalMedianOfMeans_cast]
  congr 1
  funext z
  simp [rationalSymmetricSuffix, symmetricSharedSuffix, sharedSuffixSample, Function.comp_def]

def sampleRationalPrefix (n K m b : ℕ) (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℚ) :
    (j : ℕ) → j ≤ n → PrefixTape n m b j → PrefixChain j (retainedDimension K j)
  | 0, _, _ => .start
  | j + 1, hj, z =>
    let p := sampleRationalPrefix n K m b order g j (by omega) z.1
    rationalRetainedBasis p (rationalStageCovariance order hj g p z.2) K

theorem sampleRationalPrefix_zero (n K m b : ℕ) (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → ℚ) (hj : 0 ≤ n) (z : PrefixTape n m b 0) :
    (fun i => realCast ((sampleRationalPrefix n K m b order g 0 hj z).basis i)) =
      fun _ : Fin 1 => fun _ => 1 := by
  funext i x
  have h : (Vector.ofFn (fun _ : Fin 1 => (1 : ℚ))).get i = 1 := Vector.getElem_ofFn i.isLt
  change (((Vector.ofFn fun _ : Fin 1 => (1 : ℚ)).get i : ℚ) : ℝ) = 1
  rw [h]
  norm_num

theorem sampleRationalPrefix_ON (n K m b : ℕ) (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℚ)
    (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) :
    UniformON (fun i => realCast ((sampleRationalPrefix n K m b order g j hj z).basis i)) := by
  induction j with
  | zero =>
    rw [sampleRationalPrefix_zero]
    exact (initialPrefixState n K (realCast g)).ortho
  | succ j ih => exact rationalRetainedBasis_ON _ (ih (by omega) z.1) _ K

noncomputable section

def rationalStageOkay {n K j m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℚ) (p : PrefixChain j (retainedDimension K j)) (pool : CutPool n (j + 1) m b) : Prop :=
  let e := cutView order (j + 1) hj
  frobenius (realMatrix (rationalStageCovariance order hj g p pool) -
    covarianceMatrix (realCast g ∘ e) (fun i => realCast (rationalCandidate p i))) ≤ 1 / (100 * (K : ℝ))

def rationalPrefixOkay (n K m b : ℕ) (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℚ) :
    (j : ℕ) → j ≤ n → PrefixTape n m b j → Prop
  | 0, _, _ => True
  | j + 1, hj, z =>
    rationalPrefixOkay n K m b order g j (by omega) z.1 ∧
      rationalStageOkay order hj g (sampleRationalPrefix n K m b order g j (by omega) z.1) z.2

def rationalPrefixTrace (n K m b : ℕ) (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℚ) :
    (j : ℕ) → j ≤ n → PrefixTape n m b j → ℕ → Cube (Fin n) → ℝ
  | 0, _, _ => fun _ => realCast g
  | j + 1, hj, z =>
    Function.update (rationalPrefixTrace n K m b order g j (by omega) z.1) (j + 1)
      (projectAt order hj (realCast g) (fun i =>
        realCast ((sampleRationalPrefix n K m b order g (j + 1) hj z).basis i)))

theorem rationalPrefixTrace_current (n K m b : ℕ) (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℚ)
    (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) :
    rationalPrefixTrace n K m b order g j hj z j =
      projectAt order hj (realCast g) (fun i => realCast ((sampleRationalPrefix n K m b order g j hj z).basis i)) := by
  cases j with
  | zero =>
    rw [sampleRationalPrefix_zero]
    exact (projectAt_zero order (realCast g)).symm
  | succ j => simp [rationalPrefixTrace]

theorem rationalStage_projection {n K j m b : ℕ} (hK : 0 < K)
    (order : Equiv.Perm (Fin n)) (hj : j < n) (g : Cube (Fin n) → ℚ) (hg : IsBounded (realCast g))
    (p : PrefixChain j (retainedDimension K j)) (hp : UniformON (fun i => realCast (p.basis i)))
    (pool : CutPool n (j + 1) m b) (hgood : rationalStageOkay order hj g p pool) :
    let e := cutView order (j + 1) hj
    let G := realCast g
    let φ := fun i => realCast (p.basis i)
    let ψ := fun i => realCast ((rationalRetainedBasis p (rationalStageCovariance order hj g p pool) K).basis i)
    projectAt order hj.le G φ = projectAt order hj G ψ ∨
      ∃ c : CovarianceCutCertificate (G ∘ e) K, ∀ u,
        projectAt order hj.le G φ (e u) - projectAt order hj G ψ (e u) =
          discardedComponent (G ∘ e) c.basis c.retained u := by
  let e := cutView order (j + 1) hj
  let G := realCast g
  let A := rationalStageCovariance order hj g p pool
  have hfull := rational_covariance_full_bound hK (G ∘ e) (fun z => hg (e z))
    _ (rationalCandidate_ON p hp) A hgood
  have hcut := rationalRetainedBasis_projection p hp (G ∘ e) A hK
    (rationalStageCovariance_symm order hj g p pool) hfull hgood
  dsimp only
  rw [← projectAt_rationalCandidate order hj G p]
  rcases hcut with he | ⟨c, hc⟩
  · left
    funext x
    exact he (e.symm x)
  · right
    refine ⟨c, ?_⟩
    intro x
    simpa only [projectAt, Equiv.symm_apply_apply] using hc x

theorem rationalPrefixTrace_valid (n K m b : ℕ) (hK : 0 < K) (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → ℚ) (hg : IsBounded (realCast g))
    (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) (hgood : rationalPrefixOkay n K m b order g j hj z) :
    let trace := rationalPrefixTrace n K m b order g j hj z
    trace 0 = realCast g ∧ ∀ i (hi : i < j),
      let e := cutView order (i + 1) (show i + 1 ≤ n by omega)
      trace i = trace (i + 1) ∨
        ∃ c : CovarianceCutCertificate (realCast g ∘ e) K, ∀ u,
          trace i (e u) - trace (i + 1) (e u) = discardedComponent (realCast g ∘ e) c.basis c.retained u := by
  induction j with
  | zero => exact ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ j ih =>
    have hj' : j ≤ n := by omega
    have hjs : j < n := by omega
    let old := rationalPrefixTrace n K m b order g j hj' z.1
    let new := rationalPrefixTrace n K m b order g (j + 1) hj z
    have hprev (i : ℕ) (hi : i ≤ j) : new i = old i := by
      simp [new, old, rationalPrefixTrace, show i ≠ j + 1 by omega]
    obtain ⟨hprevGood, hnowGood⟩ := hgood
    obtain ⟨hstart, hcuts⟩ := ih hj' z.1 hprevGood
    refine ⟨(hprev 0 (Nat.zero_le _)).trans hstart, ?_⟩
    intro i hi
    let e := cutView order (i + 1) (show i + 1 ≤ n by omega)
    change new i = new (i + 1) ∨
      ∃ c : CovarianceCutCertificate (realCast g ∘ e) K, ∀ u,
        new i (e u) - new (i + 1) (e u) = discardedComponent (realCast g ∘ e) c.basis c.retained u
    by_cases heq : i = j
    · subst i
      rw [hprev j le_rfl, show old j = _ from rationalPrefixTrace_current n K m b order g j hj' z.1,
        show new (j + 1) = _ from rationalPrefixTrace_current n K m b order g (j + 1) hj z]
      exact rationalStage_projection hK order hjs g hg _ (sampleRationalPrefix_ON n K m b order g j hj' z.1)
        z.2 hnowGood
    · rw [hprev i (by omega), hprev (i + 1) (by omega)]
      exact hcuts i (by omega)

end
end LeanPapers.LowRankCuts
