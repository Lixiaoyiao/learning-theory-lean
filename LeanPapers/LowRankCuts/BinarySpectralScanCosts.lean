import LeanPapers.LowRankCuts.BinarySpectralPolynomial

/-! Propagation of a measured label-read cost through the existing spectral code. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

/-- The charged execution preserves the value and adds at most the given number
of steps. This relation compares returned counters of executable operations. -/
structure BinaryWork.Extra {X : Type*} (charged base : BinaryWork X) (steps : ℕ) : Prop where
  value : charged.value = base.value
  cost : charged.gates ≤ base.gates + steps

theorem add_cost_le {a b x y u v : ℕ} (hx : x ≤ a + u) (hy : y ≤ b + v) :
    x + y ≤ a + b + (u + v) :=
  (Nat.add_le_add hx hy).trans_eq (by ring)

theorem sampledGateCount_extra {X B : Type*} (f g : X → BinaryWork B) (S m : ℕ)
    (z : Samples X m) (h : ∀ x, (f x).gates ≤ (g x).gates + S) :
    sampledGateCount f m z ≤ sampledGateCount g m z + m*S := by
  induction m with
  | zero => simp [sampledGateCount, sampleValues]
  | succ m ih =>
    change (f z.1).gates + sampledGateCount f m z.2 ≤ (g z.1).gates + sampledGateCount g m z.2 + _
    exact (add_cost_le (h z.1) (ih z.2)).trans_eq (by ring)

private theorem medianOfSampledWork_decomp {Ω : Type*} (w m b : ℕ) (f : Ω → BinaryWork (BinaryFraction w))
    (z : Samples (Samples Ω m) b) :
    binaryMedianOfSampledWork w f m b z =
      let ans := binaryMedianOfMeans w (fun x => (f x).value) m b z
      ⟨ans.value, (sampleValues (sampledGateCount f m) b z).sum + ans.gates⟩ := by
  let good (x : Ω) := (f x).value
  have hsum (t : ℕ) (s : Samples Ω t) :
      sampleSumTrace w BinaryWork.value t (mapSamples f t s) = sampleSumTrace w good t s := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [mapSamples, sampleSumTrace, ih, good]
  have hv (s : Samples Ω m) :
      binaryMean w BinaryWork.value m (mapSamples f m s) = binaryMean w good m s := by
    simp only [binaryMean, sampleMeanTrace, hsum m s]
  have ha : binaryMedianOfMeans w BinaryWork.value m b (mapSamples (mapSamples f m) b z) =
      binaryMedianOfMeans w good m b z := by
    unfold binaryMedianOfMeans
    rw [sampleValues_mapSamples, show binaryMean w BinaryWork.value m ∘ mapSamples f m = binaryMean w good m
      from funext hv]
  have hcount (s : Samples Ω m) : sampledGateCount id m (mapSamples f m s) = sampledGateCount f m s := by
    simp only [sampledGateCount, sampleValues_mapSamples, id_eq, Function.comp_def]
  simp only [binaryMedianOfSampledWork, ha, good, sampleValues_mapSamples]
  rw [show sampledGateCount id m ∘ mapSamples f m = sampledGateCount f m from funext hcount]

theorem binaryMedianOfSampledWork_extra {Ω : Type*} (w m b S : ℕ)
    (f g : Ω → BinaryWork (BinaryFraction w)) (z : Samples (Samples Ω m) b)
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) :
    BinaryWork.Extra (binaryMedianOfSampledWork w f m b z) (binaryMedianOfSampledWork w g m b z) (b*(m*S)) := by
  rw [medianOfSampledWork_decomp, medianOfSampledWork_decomp]
  rw [show (fun x => (f x).value) = (fun x => (g x).value) from funext (fun x => (h x).value)]
  refine ⟨rfl, ?_⟩
  let a (s : Samples Ω m) : BinaryWork Unit := ⟨(), sampledGateCount f m s⟩
  let d (s : Samples Ω m) : BinaryWork Unit := ⟨(), sampledGateCount g m s⟩
  have hsum := sampledGateCount_extra a d (m*S) b z (fun s =>
    sampledGateCount_extra f g S m s (fun x => (h x).cost))
  change (sampleValues (sampledGateCount f m) b z).sum ≤
    (sampleValues (sampledGateCount g m) b z).sum + b*(m*S) at hsum
  dsimp only
  omega

private theorem sum_extra {I : Type*} [Fintype I] (f g : I → ℕ) (S : ℕ)
    (h : ∀ i, f i ≤ g i+S) :
    (∑ i, f i) ≤ (∑ i, g i) + Fintype.card I * S := by
  calc
    _ ≤ ∑ i, (g i+S) := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem binaryCovarianceDrawOn_extra {n j d w S : ℕ}
    (order : Equiv.Perm (Fin n)) (hj : j < n) {f g : Cube (Fin n) → BinaryWork (BinaryFraction w)}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) (archive : BinaryPrefixArchive w j d)
    (i k : Fin (2*d)) (z : CutSample n (j+1)) :
    BinaryWork.Extra (binaryCovarianceDrawOn order hj f archive i k z)
      (binaryCovarianceDrawOn order hj g archive i k z) (2*S) := by
  have h₁ := (h (cutView order (j+1) hj (z.2.1, z.1))).cost
  have h₂ := (h (cutView order (j+1) hj (z.2.2, z.1))).cost
  constructor
  · simp only [binaryCovarianceDrawOn, fun x => (h x).value]
  · simp only [binaryCovarianceDrawOn, fun x => (h x).value]
    omega

private theorem vectorGetOfFn {q : ℕ} {X : Type*} (a : Fin q → X) (i : Fin q) :
    (Vector.ofFn a).get i = a i := Vector.getElem_ofFn i.isLt

private theorem binaryStageCovarianceOn_extra {n j d w m b S : ℕ}
    (order : Equiv.Perm (Fin n)) (hj : j < n) {f g : Cube (Fin n) → BinaryWork (BinaryFraction w)}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) (archive : BinaryPrefixArchive w j d)
    (pool : CutPool n (j+1) m b) :
    BinaryWork.Extra (binaryStageCovarianceOn order hj f archive pool)
      (binaryStageCovarianceOn order hj g archive pool) ((2*d)^2*(b*(m*(2*S)))) := by
  let r (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (i k : Fin (2*d)) :=
    binaryMedianOfSampledWork w (binaryCovarianceDrawOn order hj g archive i k) m b pool
  have hh (i k) : BinaryWork.Extra (r f i k) (r g i k) (b*(m*(2*S))) :=
    binaryMedianOfSampledWork_extra _ _ _ _ _ _ _ (binaryCovarianceDrawOn_extra order hj h archive i k)
  constructor
  · simp only [binaryStageCovarianceOn, vectorGetOfFn]
    exact funext fun i => funext fun k => (hh i k).value
  · simp only [binaryStageCovarianceOn, vectorGetOfFn]
    have hg := sum_extra (fun i => ∑ k, (r f i k).gates) (fun i => ∑ k, (r g i k).gates) _
      (fun i => sum_extra _ _ _ (fun k => (hh i k).cost))
    simpa only [Fintype.card_fin, pow_two, Nat.mul_assoc] using hg

private theorem binaryPrefixStepOn_extra {n j d w m b S : ℕ}
    (order : Equiv.Perm (Fin n)) (hj : j < n) {f g : Cube (Fin n) → BinaryWork (BinaryFraction w)}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) (archive : BinaryPrefixArchive w j d)
    (pool : CutPool n (j+1) m b) (K : ℕ) :
    BinaryWork.Extra (binaryPrefixStepOn order hj f archive pool K)
      (binaryPrefixStepOn order hj g archive pool K) ((2*d)^2*(b*(m*(2*S)))) := by
  have hc := binaryStageCovarianceOn_extra order hj h archive pool
  constructor
  · simp only [binaryPrefixStepOn, hc.value]
  · simp only [binaryPrefixStepOn, hc.value]
    have hbound := hc.cost
    omega

theorem binarySampledPrefix_extra {n K w m b S : ℕ} (order : Equiv.Perm (Fin n))
    {f g : Cube (Fin n) → BinaryWork (BinaryFraction w)}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) (hK : 0 < K)
    (j : ℕ) (hj : j ≤ n) (tape : PrefixTape n m b j) :
    BinaryWork.Extra (binarySampledPrefix (K := K) order f j hj tape)
      (binarySampledPrefix (K := K) order g j hj tape) (j*((2*K)^2*(b*(m*(2*S))))) := by
  induction j with
  | zero => exact ⟨rfl, by simp [binarySampledPrefix]⟩
  | succ j ih =>
    have hj₀ : j ≤ n := by omega
    have hj₁ : j < n := by omega
    have hp := ih hj₀ tape.1
    have hv := hp.value
    cases he : (binarySampledPrefix (K := K) order g j hj₀ tape.1).value with
    | none =>
      constructor
      · simp only [binarySampledPrefix, hv, he]
      · simp only [binarySampledPrefix, hv, he]
        exact hp.cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ j)) _)
    | some a =>
      have hs := binaryPrefixStepOn_extra order hj₁ h a tape.2 K
      constructor
      · simp only [binarySampledPrefix, hv, he, hs.value]
      · simp only [binarySampledPrefix, hv, he]
        have hk : (2*retainedDimension K j)^2*(b*(m*(2*S))) ≤ (2*K)^2*(b*(m*(2*S))) := by
          have hk := retainedDimension_bound hK j
          gcongr
        exact (add_cost_le hp.cost (hs.cost.trans (Nat.add_le_add_left hk _))).trans_eq (by ring)

private theorem terminalProduct_extra {w S : ℕ} {x y other : BinaryWork (BinaryFraction w)}
    (h : BinaryWork.Extra x y S) : BinaryWork.Extra (binaryProductWork x other) (binaryProductWork y other) S := by
  constructor
  · simp only [binaryProductWork, h.value]
  · simp only [binaryProductWork, h.value]
    have hc := h.cost
    omega

private theorem terminalCoefficients_extra {n r w m b S : ℕ} (order : Equiv.Perm (Fin (n+1)))
    {f g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w)}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) (archive : BinaryPrefixArchive w n r)
    (tape : Samples (Samples (Cube (Fin (n+1))) m) b) :
    BinaryWork.Extra (binaryTerminalCoefficientsOn order f archive m b tape)
      (binaryTerminalCoefficientsOn order g archive m b tape) ((2*r)*(b*(m*S))) := by
  let r' (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w)) (i : Fin (2*r)) :=
    binaryMedianOfSampledWork w (fun x => binaryProductWork (g x) (binaryTerminalFeatureOn order archive i x)) m b tape
  have hh (i) : BinaryWork.Extra (r' f i) (r' g i) (b*(m*S)) :=
    binaryMedianOfSampledWork_extra _ _ _ _ _ _ _ (fun x => terminalProduct_extra (h x))
  constructor
  · simp only [binaryTerminalCoefficientsOn, vectorGetOfFn]
    exact congrArg Vector.ofFn (funext fun i => (hh i).value)
  · simp only [binaryTerminalCoefficientsOn, vectorGetOfFn]
    have hg := sum_extra (fun i => (r' f i).gates) (fun i => (r' g i).gates) _
      (fun i => (hh i).cost)
    simpa only [Fintype.card_fin] using hg

theorem binaryWeakModel_extra {n K w c d m b S : ℕ} (order : Equiv.Perm (Fin (n+1)))
    {f g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w)}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) (hK : 0 < K)
    (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b) :
    BinaryWork.Extra (binaryWeakModel (K := K) order f seed) (binaryWeakModel (K := K) order g seed)
      ((n*((2*K)^2*(d*(c*(2*S))))) + (2*K)*(b*(m*S))) := by
  have hp := binarySampledPrefix_extra (K := K) order h hK n (Nat.le_succ n) seed.1
  have hv := hp.value
  cases he : (binarySampledPrefix (K := K) order g n (Nat.le_succ n) seed.1).value with
  | none =>
    constructor
    · simp only [binaryWeakModel, hv, he]
    · simp only [binaryWeakModel, hv, he]
      exact hp.cost.trans (by omega)
  | some a =>
    have hs := terminalCoefficients_extra order h a seed.2
    constructor
    · simp only [binaryWeakModel, hv, he, binaryTerminalModelOn, hs.value]
    · simp only [binaryWeakModel, hv, he, binaryTerminalModelOn]
      have hk : (2*retainedDimension K n)*(b*(m*S)) ≤ (2*K)*(b*(m*S)) := by
        have hk := retainedDimension_bound hK n
        gcongr
      exact add_cost_le hp.cost (hs.cost.trans (Nat.add_le_add_left hk _))

/-- An upper bound on the number of residual evaluations in the existing binary
covariance and terminal loops. Each covariance sample reads two labels per
entry, and each terminal sample reads one label per coefficient. -/
def binarySpectralLabelReads (n R : ℕ) (ε : ℚ) : ℕ :=
  let K := rationalSweepWidth (n+1) R ε
  let d := rationalSweepTerminalDim n R ε
  n*((2*K)^2*(realPrefixBlocks n K*(rationalBlockSamples (rationalCovTolerance K)*2))) +
    (2*K)*(sweepConfidenceBlocks d*rationalBlockSamples (rationalTerminalTolerance d ε))

theorem binarySpectralWeakModel_label_reads {w S : ℕ} (n R : ℕ) (ε : ℚ)
    (order : Equiv.Perm (Fin (n+1))) {f g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w)}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) (seed : RationalSweepSeed n R ε) :
    BinaryWork.Extra (binarySpectralWeakModel n R ε order f seed) (binarySpectralWeakModel n R ε order g seed)
      (binarySpectralLabelReads n R ε * S) := by
  have hK : 0 < rationalSweepWidth (n+1) R ε := by unfold rationalSweepWidth; omega
  have hb := binaryWeakModel_extra order h hK seed
  refine ⟨hb.value, hb.cost.trans_eq ?_⟩
  unfold binarySpectralLabelReads
  congr 1
  ring

end LeanPapers.LowRankCuts



