import LeanPapers.LowRankCuts.FiberMaskBound

/-! Fourier support of the native short polynomial and centered long clusters. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I T J A : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype A]

theorem walshDegree_le_of_modeWithin (S : Finset I) (u : Cube I) (h : modeWithin S u) :
    walshDegree u ≤ S.card := by
  unfold walshDegree
  exact Finset.card_le_card (fun x hx => h x (Finset.mem_filter.mp hx).2)

private theorem coefficient_of_scaled_sum (F : Finset T) (a : T → ℝ) (b : T → Cube I → ℝ) (u : Cube I) :
    walshCoeff (fun x => ∑ i ∈ F, a i * b i x) u = ∑ i ∈ F, a i * walshCoeff (b i) u := by
  simp only [walshCoeff, correlation, Finset.sum_mul, average_finset_sum, mul_assoc, average_const_mul]

omit [Fintype I] [DecidableEq I] in
private theorem neg_conjunctionProduct (C : T → Conjunction I) (U : Finset T) (x : Cube I) :
    (∏ t ∈ U, -indicator (C t).holds x) = (-1 : ℝ)^U.card * indicator (jointHolds C U) x := by
  rw [Finset.prod_neg]
  congr 1
  by_cases h : jointHolds C U x
  · rw [indicator, if_pos h]
    exact Finset.prod_eq_one (fun t ht => by rw [indicator, if_pos (h t ht)])
  · rw [indicator, if_neg h]
    unfold jointHolds at h
    push Not at h
    obtain ⟨t, ht, htx⟩ := h
    exact Finset.prod_eq_zero ht (by rw [indicator, if_neg htx])

/-- Every nonzero coefficient of the short inclusion–exclusion polynomial
is supported on the union of short supports, and has degree at most ℓ₀ W. -/
theorem shortConjunctionPolynomial_support_degree (C : A → Conjunction I) (ℓ₀ W : ℕ)
    (hwidth : ∀ i, (C i).support.card ≤ W) (u : Cube I)
    (hu : walshCoeff (shortConjunctionPolynomial C ℓ₀) u ≠ 0) :
    modeWithin (clusterUnion C (Finset.univ : Finset A)) u ∧ walshDegree u ≤ ℓ₀*W := by
  let F := (Finset.univ : Finset A).powerset.filter (fun U => U.card ≤ ℓ₀)
  have hpoly (x : Cube I) : shortConjunctionPolynomial C ℓ₀ x =
      ∑ U ∈ F, (-1 : ℝ)^U.card * indicator (jointHolds C U) x := by
    unfold shortConjunctionPolynomial clusterTruncation
    simp only [neg_conjunctionProduct, F]
  have hex : ∃ U ∈ F, walshCoeff (indicator (jointHolds C U)) u ≠ 0 := by
    by_contra! hz
    apply hu
    rw [funext hpoly, coefficient_of_scaled_sum]
    exact Finset.sum_eq_zero (fun U hU => by rw [hz U hU, mul_zero])
  obtain ⟨U,hU,ha⟩ := hex
  have hs : modeWithin (clusterUnion C U) u := by
    by_contra hn
    have h := joint_coeff_le_envelope C U u
    rw [envelopeCoeff, if_neg hn] at h
    exact ha (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  constructor
  · intro i hi
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (hs i hi)
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩
  · calc
      walshDegree u ≤ (clusterUnion C U).card := walshDegree_le_of_modeWithin _ _ hs
      _ ≤ ∑ i ∈ U, (C i).support.card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ U, W := Finset.sum_le_sum (fun i _ => hwidth i)
      _ = U.card * W := by simp
      _ ≤ ℓ₀*W := Nat.mul_le_mul_right W (Finset.mem_filter.mp hU).2

omit [Fintype J] in
theorem centeredCluster_support {N : Type*} [DecidableEq N]
    (C : N → Conjunction I) (U : Finset N) (hp : average (clusterOr C U) ≤ 1/2) (u : Cube I)
    (hu : walshCoeff (centeredCluster C U) u ≠ 0) : modeWithin (clusterUnion C U) u := by
  by_contra hc
  have hz (V : Finset N) (hV : V ∈ U.powerset.erase ∅) : envelopeCoeff (clusterUnion C V) u = 0 := by
    unfold envelopeCoeff
    refine if_neg (fun hm => hc (fun i hi => ?_))
    obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.mp (hm i hi)
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_powerset.mp (Finset.mem_erase.mp hV).2 ht,hv⟩
  have hn := centeredCluster_admissible C U hp u
  have he : ∑ V ∈ U.powerset.erase ∅, 2*envelopeCoeff (clusterUnion C V) u = 0 :=
    Finset.sum_eq_zero (fun V hV => by rw [hz V hV,mul_zero])
  rw [he] at hn
  exact hu (abs_eq_zero.mp (le_antisymm hn (abs_nonneg _)))

/-- In the native DNF polynomial the short factors give the ℓ₀ W budget
and each long cluster gives at most its support width. -/
theorem native_independentCliqueLoss_supported {N : Type*} [DecidableEq N]
    (short : A → Conjunction I) (ℓ₀ ℓ W w : ℕ) (hw : ∀ i, (short i).support.card ≤ W)
    (C : N → Conjunction I) (U : J → Finset N)
    (hwidth : ∀ i, (clusterUnion C (U i)).card ≤ w)
    (hp : ∀ i, average (clusterOr C (U i)) ≤ 1/2)
    (reg : J → Prop) (adj : I → I → Prop) (missed : Finset (I × I))
    (hshort : ∀ i, reg i → Disjoint (clusterUnion C (U i)) (clusterUnion short Finset.univ))
    (hmiss : ∀ i, reg i → ∀ p q, p ∈ clusterUnion C (U i) → q ∈ clusterUnion C (U i) →
      p ≠ q → ¬adj p q → (p,q) ∈ missed)
    (u : Cube I) (hu : ¬(walshDegree u ≤ ℓ₀*W+ℓ*w ∧ hasMissedPair missed u)) :
    walshCoeff (independentCliqueLoss (fun i => clusterUnion C (U i)) ℓ
      (shortConjunctionPolynomial short ℓ₀) (fun i => walshCoeff (centeredCluster C (U i))) reg adj) u = 0 := by
  exact independentCliqueLoss_supported (fun i => clusterUnion C (U i)) ℓ
    (shortConjunctionPolynomial short ℓ₀) (clusterUnion short Finset.univ)
    (fun v hv => (shortConjunctionPolynomial_support_degree short ℓ₀ W hw v hv).1)
    (fun i => walshCoeff (centeredCluster C (U i)))
    (fun i v hv => centeredCluster_support C (U i) (hp i) v hv)
    reg adj missed hshort hmiss (ℓ₀*W) w
    (fun v hv => (shortConjunctionPolynomial_support_degree short ℓ₀ W hw v hv).2)
    (fun i v hv => (walshDegree_le_of_modeWithin _ _ (centeredCluster_support C (U i) (hp i) v hv)).trans (hwidth i))
    u hu

end
end LeanPapers.LowRankCuts
