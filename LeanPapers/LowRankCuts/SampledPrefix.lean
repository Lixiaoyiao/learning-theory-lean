import LeanPapers.LowRankCuts.SpectralRetention
import LeanPapers.LowRankCuts.SweepCoordinates
import LeanPapers.LowRankCuts.SweepProbability

/-! A recursive prefix sweep on independent pooled covariance samples. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

abbrev CutSample (n j : ℕ) :=
  Cube (Fin (n - j)) × (Cube (Fin j) × Cube (Fin j))

abbrev CutPool (n j m b : ℕ) := Samples (Samples (CutSample n j) m) b

def PrefixTape (n m b : ℕ) : ℕ → Type
  | 0 => Unit
  | j + 1 => PrefixTape n m b j × CutPool n (j + 1) m b

instance prefixTapeFintype (n m b : ℕ) : (j : ℕ) → Fintype (PrefixTape n m b j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j + 1 =>
    letI : Fintype (PrefixTape n m b j) := prefixTapeFintype n m b j
    inferInstanceAs (Fintype (PrefixTape n m b j × CutPool n (j + 1) m b))

instance prefixTapeNonempty (n m b : ℕ) : (j : ℕ) → Nonempty (PrefixTape n m b j)
  | 0 => inferInstanceAs (Nonempty Unit)
  | j + 1 =>
    letI : Nonempty (PrefixTape n m b j) := prefixTapeNonempty n m b j
    inferInstanceAs (Nonempty (PrefixTape n m b j × CutPool n (j + 1) m b))

def retainedDimension (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => min (2 * retainedDimension K j) K

theorem retainedDimension_bound {K : ℕ} (hK : 0 < K) (j : ℕ) :
    retainedDimension K j ≤ K := by
  cases j with
  | zero => exact hK
  | succ j => exact Nat.min_le_right _ _

structure PrefixState (n K j : ℕ) where
  basis : Fin (retainedDimension K j) → Cube (Fin j) → ℝ
  ortho : UniformON basis
  trace : ℕ → Cube (Fin n) → ℝ

def initialPrefixState (n K : ℕ) (g : Cube (Fin n) → ℝ) : PrefixState n K 0 :=
  { basis := fun _ _ => 1
    ortho := by
      intro i j
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      have h : i = j := Fin.ext (by omega)
      simp [correlation, average_const, h]
    trace := fun _ => g }

def extensionIndex (d : ℕ) : Fin (2 * d) ≃ Fin d × Bool :=
  Fintype.equivOfCardEq (by simp [Fintype.card_prod, Nat.mul_comm])

def candidateBasis {d j : ℕ} (φ : Fin d → Cube (Fin j) → ℝ) :
    Fin (2 * d) → Cube (Fin (j + 1)) → ℝ :=
  extendPrefixFamily φ ∘ extensionIndex d

theorem candidateBasis_ON {d j : ℕ} (φ : Fin d → Cube (Fin j) → ℝ) (hφ : UniformON φ) :
    UniformON (candidateBasis φ) := by
  intro i k
  have h := extendPrefixFamily_ON φ hφ (extensionIndex d i) (extensionIndex d k)
  simpa [candidateBasis] using h

theorem projectAt_candidate {n j d : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℝ) (φ : Fin d → Cube (Fin j) → ℝ) :
    projectAt order hj g (candidateBasis φ) = projectAt order hj.le g φ := by
  rw [← projectAt_extend order hj g φ]
  funext z
  unfold projectAt candidateBasis
  exact rowProjection_reindex (extensionIndex d) _ _ _

def stageCovariance {n j d m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℝ) (φ : Fin d → Cube (Fin j) → ℝ)
    (pool : CutPool n (j + 1) m b) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  covarianceMedian (g ∘ cutView order (j + 1) hj) (candidateBasis φ) m b pool

theorem stageCovariance_hermitian {n j d m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℝ) (φ : Fin d → Cube (Fin j) → ℝ)
    (pool : CutPool n (j + 1) m b) :
    (stageCovariance order hj g φ pool).IsHermitian := by
  change (stageCovariance order hj g φ pool)ᴴ = _
  ext i k
  simpa [stageCovariance, Matrix.conjTranspose_apply] using
    covarianceMedian_symm (g ∘ cutView order (j + 1) hj) (candidateBasis φ) m b pool k i

def prefixStateStep {n K j m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℝ) (s : PrefixState n K j) (pool : CutPool n (j + 1) m b) :
    PrefixState n K (j + 1) :=
  let hA := stageCovariance_hermitian order hj g s.basis pool
  let newφ := spectralRetain (K := K) (candidateBasis s.basis) hA
  { basis := newφ
    ortho := spectralRetain_ON _ (candidateBasis_ON s.basis s.ortho) hA
    trace := Function.update s.trace (j + 1) (projectAt order hj g newφ) }

def samplePrefix (n K m b : ℕ) (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℝ) :
    (j : ℕ) → j ≤ n → PrefixTape n m b j → PrefixState n K j
  | 0, _, _ => initialPrefixState n K g
  | j + 1, hj, z => prefixStateStep order (show j < n by omega) g
      (samplePrefix n K m b order g j (by omega) z.1) z.2

def stageSampleOkay {n K j m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℝ) (s : PrefixState n K j) (pool : CutPool n (j + 1) m b) : Prop :=
  frobenius (stageCovariance order hj g s.basis pool -
    covarianceMatrix (g ∘ cutView order (j + 1) hj) (candidateBasis s.basis)) ≤ 1 / (100 * (K : ℝ))

def prefixSampleOkay (n K m b : ℕ) (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℝ) :
    (j : ℕ) → j ≤ n → PrefixTape n m b j → Prop
  | 0, _, _ => True
  | j + 1, hj, z => prefixSampleOkay n K m b order g j (by omega) z.1 ∧
    stageSampleOkay order (show j < n by omega) g
      (samplePrefix n K m b order g j (by omega) z.1) z.2

theorem prefixStateStep_trace_current {n K j m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℝ) (s : PrefixState n K j) (pool : CutPool n (j + 1) m b) :
    let next := prefixStateStep order hj g s pool
    next.trace (j + 1) = projectAt order hj g next.basis := by
  simp [prefixStateStep]
  rfl

theorem samplePrefix_trace_current {n K m b : ℕ} (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℝ)
    (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) :
    let s := samplePrefix n K m b order g j hj z
    s.trace j = projectAt order hj g s.basis := by
  cases j with
  | zero =>
    change g = projectAt order (Nat.zero_le n) g (fun _ : Fin 1 => fun _ => 1)
    exact (projectAt_zero order g).symm
  | succ j => exact prefixStateStep_trace_current order (show j < n by omega) g _ _

theorem prefixStateStep_trace_previous {n K j m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℝ) (s : PrefixState n K j) (pool : CutPool n (j + 1) m b)
    {i : ℕ} (hi : i ≤ j) : (prefixStateStep order hj g s pool).trace i = s.trace i := by
  have hk : i ≠ j + 1 := by omega
  simp [prefixStateStep, hk]

theorem prefixStateStep_projection {n K j m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℝ) (s : PrefixState n K j) (pool : CutPool n (j + 1) m b)
    (hgood : stageSampleOkay order hj g s pool) :
    let next := prefixStateStep order hj g s pool
    let e := cutView order (j + 1) hj
    projectAt order hj.le g s.basis = projectAt order hj g next.basis ∨
      ∃ c : CovarianceCutCertificate (g ∘ e) K, ∀ u,
        projectAt order hj.le g s.basis (e u) - projectAt order hj g next.basis (e u) =
          discardedComponent (g ∘ e) c.basis c.retained u := by
  let e := cutView order (j + 1) hj
  rw [← projectAt_candidate order hj g s.basis]
  have hcut := spectralRetain_cut (candidateBasis s.basis) (candidateBasis_ON s.basis s.ortho)
    (stageCovariance_hermitian order hj g s.basis pool) (g ∘ e) K hgood
  rcases hcut with hcut | ⟨c, hcut⟩
  · left
    funext z
    exact hcut (e.symm z)
  · right
    refine ⟨c, ?_⟩
    intro u
    simp only [prefixStateStep, projectAt, Equiv.symm_apply_apply]
    exact hcut u

theorem samplePrefix_trace_valid {n K m b : ℕ} (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℝ)
    (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j)
    (hg : prefixSampleOkay n K m b order g j hj z) :
    let s := samplePrefix n K m b order g j hj z
    s.trace 0 = g ∧ (∀ i (hi : i < j),
      let e := cutView order (i + 1) (show i + 1 ≤ n by omega)
      s.trace i = s.trace (i + 1) ∨
        ∃ c : CovarianceCutCertificate (g ∘ e) K, ∀ u,
          s.trace i (e u) - s.trace (i + 1) (e u) =
            discardedComponent (g ∘ e) c.basis c.retained u) := by
  induction j with
  | zero => exact ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ j ih =>
    have hj' : j ≤ n := by omega
    have hjs : j < n := by omega
    let old := samplePrefix n K m b order g j hj' z.1
    let new := prefixStateStep order hjs g old z.2
    have hprev : ∀ i ≤ j, new.trace i = old.trace i := fun _ hi =>
      prefixStateStep_trace_previous order hjs g old z.2 hi
    obtain ⟨hgoodPrev, hgood⟩ := hg
    have h₁ := ih hj' z.1 hgoodPrev
    refine ⟨(hprev 0 (Nat.zero_le _)).trans h₁.1, ?_⟩
    intro i hi
    let e := cutView order (i + 1) (show i + 1 ≤ n by omega)
    change new.trace i = new.trace (i + 1) ∨
      ∃ c : CovarianceCutCertificate (g ∘ e) K, ∀ u,
        new.trace i (e u) - new.trace (i + 1) (e u) =
          discardedComponent (g ∘ e) c.basis c.retained u
    by_cases h : i = j
    · subst i
      rw [hprev j le_rfl, samplePrefix_trace_current order g j hj' z.1,
        prefixStateStep_trace_current order hjs g old z.2]
      exact prefixStateStep_projection order hjs g old z.2 hgood
    · have h₀ : i < j := by omega
      rw [hprev i (by omega), hprev (i + 1) (by omega)]
      exact h₁.2 i h₀

end

end LeanPapers.LowRankCuts
