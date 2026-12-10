import LeanPapers.LowRankCuts.NativeClusterMask
import LeanPapers.LowRankCuts.NativePairGraph

/-! Native-class correlation survival on the sampled energy event. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I H N : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] [DecidableEq N]

private theorem shortPoly_mul_l2_le {A : Type*} [Fintype A] (C : A → Conjunction I) (ℓ₀ : ℕ)
    (hshort : average (fun x => ((∏ i, (1-indicator (C i).holds x)) -
      shortConjunctionPolynomial C ℓ₀ x)^4) ≤ 1)
    (z : Cube I → ℝ) {b : ℝ} (hb : 0 ≤ b) (hz : average (fun x => z x^4) ≤ b^4) :
    l2Norm (fun x => shortConjunctionPolynomial C ℓ₀ x*z x) ≤ 2*b := by
  let p (x : Cube I) := (shortConjunctionPolynomial C ℓ₀ x : ℂ)
  let q (x : Cube I) := (z x : ℂ)
  have hq : complexL4Norm q ≤ b := by
    apply complexL4Norm_le_of_fourthMoment _ hb
    have h₀ (x : Cube I) : 0 ≤ z x ^ 4 := by positivity
    simpa only [q, Complex.norm_real, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (h₀ _)] using hz
  have hp : complexL4Norm p ≤ 2 := shortConjunctionPolynomial_L4_le_two C ℓ₀ hshort
  have he : l2Norm (fun x => shortConjunctionPolynomial C ℓ₀ x*z x) ≤
      complexL2Norm (fun x => p x*q x) := by
    simpa only [p, q, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
      l2Norm_realPart_le (fun x => p x * q x)
  exact he.trans ((complexL2Norm_mul_le p q).trans (mul_le_mul hp hq (Real.sqrt_nonneg _) zero_le_two))

/-- A single missed-energy budget covers all independent monomials and
both dependent remainders in the native clique-masked truncation.
Different fibers may use different short terms and cluster index sets. -/
theorem nativeFiberCorrelation_on_sampledGraph {A J : Cube H → Type*}
    [∀ h, Fintype (A h)] [∀ h, Fintype (J h)]
    {S : Type*} [Fintype S] (static : S → Finset I) (r w : ℕ)
    (hread : ∀ v, (Finset.univ.filter (fun j => v ∈ static j)).card ≤ r)
    (hwidth : ∀ j, (static j).card ≤ w)
    (f : Cube (H ⊕ I) → ℝ) (hf : IsBounded f) {m : ℕ}
    {α τ η : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hη : 0 ≤ η)
    (z v : EnergyTape (H ⊕ I) m)
    (hv : ∀ i, |vertexEstimate f z i - vertexEnergy α f i| ≤ η)
    (hpair : ∀ i j, |pairEstimate f v i j - pairEnergy (α^2) f i j| ≤ η)
    (ℓ₀ ℓ W D : ℕ) (hdegree : ℓ₀*W+ℓ*w+Fintype.card H ≤ D)
    (a₀ : Cube H → ℝ) (ha₀ : ∀ h, 0 ≤ a₀ h ∧ a₀ h ≤ 1)
    (short : ∀ h, A h → Conjunction I)
    (hshortWidth : ∀ h i, ((short h i).support).card ≤ W)
    (hshort : ∀ h, average (fun x => ((∏ i, (1-indicator (short h i).holds x)) -
      shortConjunctionPolynomial (short h) ℓ₀ x)^4) ≤ 1)
    (native : Cube H → N → Conjunction I) (terms : ∀ h, J h → Finset N)
    (hcontained : ∀ h i, ∃ j, clusterUnion (native h) (terms h i) ⊆ static j)
    (hp : ∀ h i, average (clusterOr (native h) (terms h i)) ≤ 1/2)
    (regular : ∀ h, J h → Prop)
    (hdis : ∀ h i, regular h i → Disjoint (clusterUnion (native h) (terms h i)) (clusterUnion (short h) Finset.univ))
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    let adj (i j : I) := observePair (graphUpper f z η) (graphLower f v η) τ (.inr i) (.inr j)
    let support := fun h i => clusterUnion (native h) (terms h i)
    let coeff := fun h i => walshCoeff (centeredCluster (native h) (terms h i))
    let masked := fun h i => retainedRealModes (clusterCliqueKeep (regular h) adj i) (coeff h i)
    (∀ h (useMask : Bool), let b := if useMask then masked h else coeff h;
      average (fun x => clusterSlice (independentClusterSubsets (support h) ℓ) b x ^ 4) ≤ B^4 ∧
      average (fun x => clusterSlice (dependentClusterSubsets (support h) ℓ) b x ^ 4) ≤ δ^4) →
    let f₀ := fun h => fiberClusterApproximant ℓ (a₀ h) (shortConjunctionPolynomial (short h) ℓ₀) (coeff h)
    let f₁ := fun h => fiberClusterApproximant ℓ (a₀ h) (shortConjunctionPolynomial (short h) ℓ₀) (masked h)
    average (fun h => correlation (fun x => f (sumCube h x)) (f₁ h)) ≥
      average (fun h => correlation (fun x => f (sumCube h x)) (f₀ h)) -
        8 * (B * Real.sqrt ((2*τ*(r*w:ℕ)*(1-α)⁻¹+4*η*(nativePairs static).card)/(α^2)^D) + δ) := by
  let adj (i j : I) := observePair (graphUpper f z η) (graphLower f v η) τ (.inr i) (.inr j)
  let support := fun h i => clusterUnion (native h) (terms h i)
  let coeff := fun h i => walshCoeff (centeredCluster (native h) (terms h i))
  let masked := fun h i => retainedRealModes (clusterCliqueKeep (regular h) adj i) (coeff h i)
  let P h := shortConjunctionPolynomial (short h) ℓ₀
  let missed := (nativePairs static).filter (fun p => ¬adj p.1 p.2)
  let bound := (2*τ*(r*w:ℕ)*(1-α)⁻¹+4*η*(nativePairs static).card)/(α^2)^D
  dsimp only
  intro hmoment
  have hcert := sampledGraph_certificate hα.le hα₁ hτ hτ₁ hη hf z v hv hpair (nativePairs static) (r*w) D
    (fun i => (nativePairs_degree_le static r w hread hwidth i).1)
    (fun i => (nativePairs_degree_le static r w hread hwidth i).2)
  have henergy : average (fiberMissedEnergy f missed D) ≤ bound := by
    apply (le_div_iff₀ (by positivity : 0 < (α^2)^D)).mpr
    rw [mul_comm]
    exact hcert.2
  have hdeg (h : Cube H) (i : J h) : (support h i).card ≤ w := by
    obtain ⟨j,hj⟩ := hcontained h i
    exact (Finset.card_le_card hj).trans (hwidth j)
  have hs (h : Cube H) (u : Cube I)
      (hu : ¬(walshDegree u + Fintype.card H ≤ D ∧ hasMissedPair missed u)) :
      walshCoeff (independentCliqueLoss (support h) ℓ (P h) (coeff h) (regular h) adj) u = 0 := by
    refine native_independentCliqueLoss_supported (short h) ℓ₀ ℓ W w (hshortWidth h)
      (native h) (terms h) (hdeg h) (hp h) (regular h) adj missed (hdis h) ?_ u ?_
    · intro i _ p q hpi hqi hn hnobs
      exact mem_missedNativePairs static adj (support h i) (hcontained h i) p q hpi hqi hn hnobs
    · have := hdegree
      exact fun hh => hu ⟨by omega,hh.2⟩
  have hm₁ (h : Cube H) := hmoment h false
  have hm₂ (h : Cube H) := hmoment h true
  have hprod (h : Cube H) (p : Cube I → ℝ) {k : ℝ} (hk : 0 ≤ k) (hp' : average (fun x => p x^4) ≤ k^4) :
      l2Norm (fun x => P h x * p x) ≤ 2*k :=
    shortPoly_mul_l2_le (short h) ℓ₀ (hshort h) p hk hp'
  have hi (h : Cube H) : l2Norm (independentCliqueLoss (support h) ℓ (P h) (coeff h) (regular h) adj) ≤ 4*B := by
    let u x := P h x * clusterSlice (independentClusterSubsets (support h) ℓ) (coeff h) x
    let w x := P h x * clusterSlice (independentClusterSubsets (support h) ℓ) (masked h) x
    have he : independentCliqueLoss (support h) ℓ (P h) (coeff h) (regular h) adj =
        fun x => u x + (-1)*w x := by
      funext x
      rw [independentCliqueLoss_eq_sub]
      exact (mul_sub _ _ _).trans (by simp [u, w, masked, sub_eq_add_neg])
    rw [he]
    refine (l2Norm_add_le u (fun x => (-1)*w x)).trans ?_
    have hn : l2Norm (fun x => (-1)*w x) = l2Norm w := by
      unfold l2Norm l2Sq
      simp only [neg_mul, one_mul, even_two.neg_pow]
    rw [hn]
    have h₁ := hprod h _ hB (hm₁ h).1
    have h₂ := hprod h _ hB (hm₂ h).1
    change l2Norm u ≤ 2*B at h₁
    change l2Norm w ≤ 2*B at h₂
    linarith
  have hh := average_fiberClusterApproximant_masked_ge f hf ℓ a₀ ha₀ P coeff support regular adj missed D
    (B := 4*B) (d₁ := 2*δ) (d₂ := 2*δ) (by positivity) (by positivity) (by positivity) hs hi
    (fun h => hprod h _ hδ (hm₁ h).2) (fun h => hprod h _ hδ (hm₂ h).2)
  have herror := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy) hB
  change _ - 8 * (B * Real.sqrt bound + δ) ≤ _
  dsimp only at hh
  linarith only [hh, herror]

end
end LeanPapers.LowRankCuts
