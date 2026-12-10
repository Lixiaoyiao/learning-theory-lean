import LeanPapers.LowRankCuts.BinaryDNFBoost
import LeanPapers.LowRankCuts.BinaryBoostScanCosts

/-! Label-read charges in the actual DNF graph, proposal, and validation loops. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

private theorem sum_read_extra {I : Type*} [Fintype I] (f g : I → ℕ) (S : ℕ)
    (h : ∀ i, f i ≤ g i+S) :
    (∑ i, f i) ≤ (∑ i, g i) + Fintype.card I * S := by
  calc
    _ ≤ ∑ i, (g i+S) := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem vector_get_reads {q : ℕ} {X : Type*} (a : Fin q → X) (i : Fin q) :
    (Vector.ofFn a).get i = a i := Vector.getElem_ofFn i.isLt

private theorem binaryProductWork_read_extra {w U V : ℕ}
    {a a' b b' : BinaryWork (BinaryFraction w)}
    (ha : BinaryWork.Extra a a' U) (hb : BinaryWork.Extra b b' V) :
    BinaryWork.Extra (binaryProductWork a b) (binaryProductWork a' b') (U+V) := by
  refine ⟨by simp only [binaryProductWork, ha.value, hb.value], ?_⟩
  simp only [binaryProductWork, ha.value, hb.value]
  have h1 := ha.cost
  have h2 := hb.cost
  omega

private theorem binaryDerivative_read_extra {n w S : ℕ} (i : Fin n)
    {f g : Cube (Fin n) → BinaryWork (BinaryFraction w)}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) (x : Cube (Fin n)) :
    BinaryWork.Extra (binaryQueryDerivative i f x) (binaryQueryDerivative i g x) (S+S) := by
  have h₁ := h x
  have h₂ := h (flipBit i x)
  refine ⟨by simp only [binaryQueryDerivative, h₁.value, h₂.value], ?_⟩
  simp only [binaryQueryDerivative, h₁.value, h₂.value]
  have b₁ := h₁.cost
  have b₂ := h₂.cost
  omega

private theorem binaryEnergyMean_read_extra {n w m S : ℕ}
    {f g : Cube (Fin n) → BinaryWork (BinaryFraction w)}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) (z : EnergyTape (Fin n) m) :
    BinaryWork.Extra (binaryEnergyMean f z) (binaryEnergyMean g z) (m*(S+S)) := by
  simpa only [binaryEnergyMean, one_mul] using
    binaryMedianOfSampledWork_extra w m 1 (S+S)
      (fun p : Fin n → Bool × Bool => binaryProductWork (f (fun i => (p i).1)) (f (fun i => (p i).2)))
      (fun p : Fin n → Bool × Bool => binaryProductWork (g (fun i => (p i).1)) (g (fun i => (p i).2)))
      (z, PUnit.unit)
      (fun p => binaryProductWork_read_extra (h (fun i => (p i).1)) (h (fun i => (p i).2)))

/-- Each vertex draw uses four residual labels, and each pair draw uses eight. -/
def binaryGraphLabelReads (n m : ℕ) : ℕ := n*(m*4)+n^2*(m*8)

theorem binaryClosedBags_read_extra {n w m S : ℕ}
    {f g : Cube (Fin n) → BinaryWork (BinaryFraction w)}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) (z z' : EnergyTape (Fin n) m)
    (η τ : BinaryFraction w) :
    BinaryWork.Extra (binaryClosedBags f z z' η τ) (binaryClosedBags g z z' η τ)
      (binaryGraphLabelReads n m*S) := by
  have hv (i : Fin n) : BinaryWork.Extra (binaryVertexEstimate f z i) (binaryVertexEstimate g z i) (m*(4*S)) := by
    have hV := binaryEnergyMean_read_extra (binaryDerivative_read_extra i h) z
    refine ⟨hV.value, hV.cost.trans_eq ?_⟩
    unfold binaryVertexEstimate
    ring
  have hp (i j : Fin n) : BinaryWork.Extra (binaryPairEstimate f z' i j) (binaryPairEstimate g z' i j) (m*(8*S)) := by
    have hP := binaryEnergyMean_read_extra (binaryDerivative_read_extra i (binaryDerivative_read_extra j h)) z'
    refine ⟨hP.value, hP.cost.trans_eq ?_⟩
    unfold binaryPairEstimate
    ring
  constructor
  · simp only [binaryClosedBags, vector_get_reads, fun i => (hv i).value, fun i j => (hp i j).value]
  · simp only [binaryClosedBags, vector_get_reads, fun i => (hv i).value, fun i j => (hp i j).value]
    let E (i j : Fin n) := (binaryObserveEdge (binaryVertexEstimate g z i).value
      (binaryVertexEstimate g z j).value (binaryPairEstimate g z' i j).value η τ).gates
    have hV := sum_read_extra (fun i => (binaryVertexEstimate f z i).gates)
      (fun i => (binaryVertexEstimate g z i).gates) _ (fun i => (hv i).cost)
    have hP := sum_read_extra (fun i : Fin n => ∑ j : Fin n, ((binaryPairEstimate f z' i j).gates + E i j))
      (fun i : Fin n => ∑ j : Fin n, ((binaryPairEstimate g z' i j).gates + E i j)) _
      (fun i => sum_read_extra _ _ (m*(8*S)) (fun j =>
        (Nat.add_le_add_right (hp i j).cost _).trans_eq (by ring)))
    simp only [Fintype.card_fin] at hV hP
    exact (add_cost_le hV hP).trans_eq (by unfold binaryGraphLabelReads; ring)

private theorem binaryFirstPassing_read_extra {X : Type*} (f g : X → BinaryWork Bool) (S : ℕ) (xs : List X)
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) :
    BinaryWork.Extra (binaryFirstPassing f xs) (binaryFirstPassing g xs) (xs.length*S) := by
  induction xs with
  | nil => exact ⟨rfl, by simp [binaryFirstPassing]⟩
  | cons x xs ih =>
    have hx := h x
    cases hb : (g x).value with
    | false =>
      constructor
      · simp only [binaryFirstPassing, hx.value, hb, Bool.false_eq_true, if_false, ih.value]
      · simp only [binaryFirstPassing, hx.value, hb, Bool.false_eq_true, if_false, List.length_cons, Nat.succ_mul]
        exact (add_cost_le hx.cost ih.cost).trans_eq (by ring)
    | true =>
      constructor
      · simp only [binaryFirstPassing, hx.value, hb, if_true]
      · simp only [binaryFirstPassing, hx.value, hb, if_true, List.length_cons, Nat.succ_mul]
        have hc := hx.cost
        omega

private theorem binaryWeakTrialTest_read_extra {Ω : Type*} {w S : ℕ}
    {f g : BinaryWeakModel Ω w} (h : ∀ x, BinaryWork.Extra (f x) (g x) S)
    (model : BinaryWeakModel Ω w) (threshold : BinaryFraction w)
    (m b : ℕ) (pool : Samples (Samples Ω m) b) :
    BinaryWork.Extra (binaryWeakTrialTest f model threshold m b pool)
      (binaryWeakTrialTest g model threshold m b pool) (b*(m*S)) := by
  have hm := binaryMedianOfSampledWork_extra w m b S
    (fun x => binaryProductWork (f x) (model x)) (fun x => binaryProductWork (g x) (model x)) pool
    (fun x => by
      have hc : BinaryWork.Extra (model x) (model x) 0 := ⟨rfl, by simp⟩
      simpa only [Nat.add_zero] using binaryProductWork_read_extra (h x) hc)
  constructor
  · simp only [binaryWeakTrialTest, hm.value]
  · simp only [binaryWeakTrialTest, hm.value]
    have hb := hm.cost
    omega

private theorem binaryWeakValidate_read_extra {Ω : Type*} {w S : ℕ}
    {f g : BinaryWeakModel Ω w} (h : ∀ x, BinaryWork.Extra (f x) (g x) S)
    (models : List (BinaryWeakModel Ω w)) (threshold : BinaryFraction w)
    (m b : ℕ) (pool : Samples (Samples Ω m) b) :
    BinaryWork.Extra (binaryWeakValidate f models threshold m b pool)
      (binaryWeakValidate g models threshold m b pool) (models.length*(b*(m*S))) := by
  have hh := binaryFirstPassing_read_extra (fun model => binaryWeakTrialTest f model threshold m b pool)
    (fun model => binaryWeakTrialTest g model threshold m b pool) _ models
    (fun model => binaryWeakTrialTest_read_extra h model threshold m b pool)
  exact ⟨by simp only [binaryWeakValidate, hh.value], hh.cost⟩

private theorem binaryWeakModelSamples_read_extra {Ω Seed : Type*} {w S : ℕ}
    (f g : Seed → BinaryWork (Option (BinaryWeakModel Ω w))) (a : ℕ) (t : Samples Seed a)
    (h : ∀ seed, BinaryWork.Extra (f seed) (g seed) S) :
    BinaryWork.Extra (binaryWeakModelSamples f a t) (binaryWeakModelSamples g a t) (a*S) := by
  have he : ((fun z => z.value.getD (fun _ => ⟨binaryFractionZero w, 0⟩)) ∘ f) =
      ((fun z => z.value.getD (fun _ => ⟨binaryFractionZero w, 0⟩)) ∘ g) := by
    funext s
    exact congrArg (fun z : Option (BinaryWeakModel Ω w) => z.getD (fun _ => ⟨binaryFractionZero w, 0⟩)) (h s).value
  exact ⟨by simp only [binaryWeakModelSamples, sampleValues_map, he],
    by simpa only [binaryWeakModelSamples, sampleValues_map] using
      (sampledGateCount_extra f g S a t (fun seed => (h seed).cost))⟩

def binaryDNFWeakLabelReads (n rank a m b graphSamples : ℕ) (sweepε : ℚ) : ℕ :=
  binaryGraphLabelReads (n+1) graphSamples + a*binarySpectralLabelReads n rank sweepε + a*(b*m)

theorem binaryDNFScoreFromTapes_read_extra {n rank a m b graphSamples w S : ℕ} (s r k : ℕ)
    (γ sweepε δ : ℚ) {f g : BinaryWeakModel (Cube (Fin (n+1))) w}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S)
    (z : EnergyTape (Fin (n+1)) graphSamples × EnergyTape (Fin (n+1)) graphSamples)
    (t : Samples ((Fin (n+1) → Bool) × RationalSweepSeed n rank sweepε) a)
    (pool : Samples (Samples (Cube (Fin (n+1))) m) b) :
    BinaryWork.Extra (binaryDNFScoreFromTapes s r k γ sweepε δ f z t pool)
      (binaryDNFScoreFromTapes s r k γ sweepε δ g z t pool)
      (binaryDNFWeakLabelReads n rank a m b graphSamples sweepε*S) := by
  let η := BinaryFraction.encodeRat w (rationalCommonDNFPrecision (n+1) s r k γ)
  let τ := BinaryFraction.encodeRat w (rationalCommonDNFThreshold s r k γ)
  let T := BinaryFraction.encodeRat w (3*δ/4)
  let graph := binaryClosedBags g z.1 z.2 η τ
  have hg : BinaryWork.Extra (binaryClosedBags f z.1 z.2 η τ) graph (binaryGraphLabelReads (n+1) graphSamples*S) :=
    binaryClosedBags_read_extra h z.1 z.2 η τ
  let P := binaryDNFTrialProposal (rank := rank) sweepε f graph.value
  let Q := binaryDNFTrialProposal (rank := rank) sweepε g graph.value
  let models := binaryWeakModelSamples Q a t
  have hc : BinaryWork.Extra (binaryWeakModelSamples P a t) models (a*(binarySpectralLabelReads n rank sweepε*S)) :=
    binaryWeakModelSamples_read_extra P Q a t (fun u => binarySpectralWeakModel_label_reads n rank sweepε
      (executableBagOrder graph.value (Finset.univ.filter (fun v => u.1 v = true))).symm h u.2)
  have hv := binaryWeakValidate_read_extra h models.value T m b pool
  have hlen : models.value.length = a := by
    simp only [models, binaryWeakModelSamples, List.length_map, sampleValues_length]
  have hgraph : (binaryClosedBags f z.1 z.2 η τ).value = graph.value := hg.value
  have hmodels : (binaryWeakModelSamples P a t).value = models.value := hc.value
  constructor
  · dsimp only [binaryDNFScoreFromTapes]
    rw [hgraph]
    change (binaryWeakValidate f (binaryWeakModelSamples P a t).value T m b pool).value =
      (binaryWeakValidate g models.value T m b pool).value
    rw [hmodels]
    exact hv.value
  · dsimp only [binaryDNFScoreFromTapes]
    rw [hgraph]
    change (binaryClosedBags f z.1 z.2 η τ).gates + (binaryWeakModelSamples P a t).gates +
      (binaryWeakValidate f (binaryWeakModelSamples P a t).value T m b pool).gates ≤
      graph.gates + models.gates + (binaryWeakValidate g models.value T m b pool).gates + _
    rw [hmodels]
    exact (add_cost_le (add_cost_le hg.cost hc.cost) hv.cost).trans_eq (by
      rw [hlen]
      unfold binaryDNFWeakLabelReads
      ring)

theorem binaryDNFWeakOracle_read_extra {n rank a m b graphSamples w S : ℕ} (s r k : ℕ)
    (γ sweepε δ : ℚ) {f g : BinaryWeakModel (Cube (Fin (n+1))) w}
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S)
    (t : DNFStageTape n rank a m b graphSamples sweepε) :
    BinaryWork.Extra (binaryDNFWeakOracleOn s r k γ sweepε δ f t) (binaryDNFWeakOracleOn s r k γ sweepε δ g t)
      (binaryDNFWeakLabelReads n rank a m b graphSamples sweepε*S) := by
  have hh := binaryDNFScoreFromTapes_read_extra s r k γ sweepε δ h t.1 t.2.1 t.2.2
  exact ⟨congrArg some hh.value, hh.cost⟩

end LeanPapers.LowRankCuts

