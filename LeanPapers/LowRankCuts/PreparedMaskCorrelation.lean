import LeanPapers.LowRankCuts.PreparedFiberFamily

/-! Applying the observed energy graph to the prepared fibers of a comparator. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {H N : Type*} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]

def preparedDNFRegular (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ)
    (i : ↥(preparedDNFActiveClusters C U r γ)) : Prop :=
  Disjoint (clusterUnion C (preparedDNFClusterTerms C U r γ i))
    (clusterUnion C (preparedDNFShortTerms C U r γ))

def preparedDNFMasked (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ)
    (adj : Fin n → Fin n → Prop) : Cube (Fin n) → ℝ :=
  fiberClusterApproximant (dnfLongDegree r γ) (preparedDNFScale C U r γ)
    (shortConjunctionPolynomial (fun i : ↥(preparedDNFShortTerms C U r γ) => C i.val) (dnfShortDegree r γ))
    (fun i => retainedRealModes (clusterCliqueKeep (preparedDNFRegular C U r γ) adj i)
      (walshCoeff (centeredCluster C (preparedDNFClusterTerms C U r γ i))))

def preparedDNFStatic (C : N → Conjunction (Fin n)) (r : ℕ) (γ : ℝ) : Finset (Finset N) :=
  staticLongPartition (fun i => (C i).support)
    (longDNFTerms C (dnfShortWidth r γ) (dnfWidthCutoff (Fintype.card N) γ)) (dnfCloseThreshold r)

def preparedDNFDegree (_C : N → Conjunction (Fin n)) (H : Type*) [Fintype H] (r : ℕ) (γ : ℝ) : ℕ :=
  dnfShortDegree r γ * dnfShortWidth r γ + dnfLongDegree r γ * (r*dnfWidthCutoff (Fintype.card N) γ) +
    Fintype.card H

omit [Fintype N] [DecidableEq N] in
private theorem clusterUnion_subtype_univ (C : N → Conjunction (Fin n)) (U : Finset N) :
    clusterUnion (fun i : ↥U => C i.val) Finset.univ = clusterUnion C U := by
  ext v
  simp only [clusterUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.property,hi⟩,fun ⟨i,hi,hv⟩ => ⟨⟨i,hi⟩,hv⟩⟩

set_option maxHeartbeats 2500000 in
/-- The B.10 correlation inequality for actual prepared fibers, uniform
over the choice of the comparator's head assignments. Only numerical
graph-estimation budgets remain in the statistical penalty. -/
theorem preparedDNFMasked_correlation_common {r : ℕ} (hr : 0 < r)
    (C : N → Conjunction (Fin n)) (U : Cube H → Finset N)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (w D : ℕ) (hw : r*dnfWidthCutoff (Fintype.card N) γ ≤ w)
    (hD : dnfShortDegree r γ * dnfShortWidth r γ + dnfLongDegree r γ*w + Fintype.card H ≤ D)
    (f : Cube (H ⊕ Fin n) → ℝ) (hf : IsBounded f)
    {m : ℕ} (z v : EnergyTape (H ⊕ Fin n) m)
    {α τ η : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hη : 0 ≤ η)
    (hv : ∀ i, |vertexEstimate f z i - vertexEnergy α f i| ≤ η)
    (hp : ∀ i j, |pairEstimate f v i j - pairEnergy (α^2) f i j| ≤ η) :
    let adj (i j : Fin n) := observePair (graphUpper f z η) (graphLower f v η) τ (.inr i) (.inr j)
    let static := fun j : ↥(preparedDNFStatic C r γ) => clusterUnion C j.val
    let err := 2*γ^6+14*γ^5 + 8*(dnfIndependentL4 r γ *
      Real.sqrt ((2*τ*(r*w:ℕ)*(1-α)⁻¹+4*η*(nativePairs static).card)/(α^2)^D))
    average (fun h => correlation (fun x => f (sumCube h x)) (preparedDNFMasked C (U h) r γ adj)) ≥
      average (fun h => correlation (fun x => f (sumCube h x)) (dnfSign (U h) (fun i => (C i).holds))) - err := by
  let adj (i j : Fin n) := observePair (graphUpper f z η) (graphLower f v η) τ (.inr i) (.inr j)
  let wmax := dnfWidthCutoff (Fintype.card N) γ
  let W := dnfShortWidth r γ
  let ℓ₀ := dnfShortDegree r γ
  let ℓ := dnfLongDegree r γ
  let B := dnfIndependentL4 r γ
  let static := fun j : ↥(preparedDNFStatic C r γ) => clusterUnion C j.val
  let long := longDNFTerms C W wmax
  let short (h : Cube H) (i : ↥(preparedDNFShortTerms C (U h) r γ)) := C i.val
  let T (h : Cube H) := preparedDNFClusterTerms C (U h) r γ
  let reg (h : Cube H) := preparedDNFRegular C (U h) r γ
  let a₀ (h : Cube H) := preparedDNFScale C (U h) r γ
  have ha := dnfCloseThreshold_budget r
  have hW := dnfShortWidth_ge r γ
  have hwidth (i : N) (hi : i ∈ long) : W ≤ (C i).support.card ∧ (C i).support.card ≤ wmax :=
    (Finset.mem_filter.mp hi).2
  have hpos (i : N) (hi : i ∈ long) : (C i).support.Nonempty :=
    Finset.card_pos.mp ((Nat.zero_lt_succ r).trans_le (hW.trans (hwidth i hi).1))
  have hsdis (i j : ↥(preparedDNFStatic C r γ)) (hij : i ≠ j) : Disjoint i.val j.val :=
    staticLongPartition_disjoint _ long _ i.property j.property (fun h => hij (Subtype.ext h))
  have hsread (x : Fin n) : (Finset.univ.filter (fun i => x ∈ static i)).card ≤ r :=
    (clusterUnion_read_le C (fun i : ↥(preparedDNFStatic C r γ) => i.val) hsdis x).trans
      ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hread x))
  have hswidth (i : ↥(preparedDNFStatic C r γ)) : (static i).card ≤ w := by
    have hc := staticLongPartition_card_le (fun j => (C j).support) long r ha.1.le ha.2.2 hpos hread i.property
    have hsub := staticLongPartition_subset (fun j => (C j).support) long (dnfCloseThreshold r) i.property
    calc
      _ ≤ ∑ j ∈ i.val, (C j).support.card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ i.val, wmax := Finset.sum_le_sum (fun j hj => (hwidth j (hsub hj)).2)
      _ = i.val.card*wmax := by simp
      _ ≤ r*wmax := Nat.mul_le_mul_right _ hc
      _ ≤ w := hw
  have hcontains (h : Cube H) (i : ↥(preparedDNFActiveClusters C (U h) r γ)) :
      ∃ j, clusterUnion C (T h i) ⊆ static j := by
    have hi : i.val ∈ preparedDNFStatic C r γ := (Finset.mem_filter.mp i.property).1
    refine ⟨⟨i.val,hi⟩, ?_⟩
    intro x hx
    obtain ⟨k,hk,hxk⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨k,(Finset.mem_inter.mp hk).1,hxk⟩
  have hshortWidth (h : Cube H) (i : ↥(preparedDNFShortTerms C (U h) r γ)) : (short h i).support.card ≤ W :=
    (Finset.mem_filter.mp i.property).2.le
  have hshort (h : Cube H) : average (fun x => ((∏ i, (1-indicator (short h i).holds x)) -
      shortConjunctionPolynomial (short h) ℓ₀ x)^4) ≤ 1 := by
    have hS := preparedDNFTerms_mass C (U h) r hγ hγ₁
    have hm : (∑ i, dyadicMass (short h i).support.card) ≤ dnfDenseMass r γ := by
      rw [show (∑ i, dyadicMass (short h i).support.card) = dnfTermMass C (preparedDNFShortTerms C (U h) r γ) from by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach _ (fun i => dyadicMass (C i).support.card)]
      exact (dnfTermMass_mono C (Finset.filter_subset _ _)).trans hS
    have hr' (x : Fin n) : (Finset.univ.filter (fun i => x ∈ (short h i).support)).card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun i : ↥(preparedDNFShortTerms C (U h) r γ) => i.val)
        (t := Finset.univ.filter (fun i => x ∈ (C i).support)) ?_ Subtype.val_injective.injOn).trans (hread x)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    exact (dnfShortDegree_fourth hr (short h) hr' hγ hm).trans
      (by simpa using pow_le_pow_left₀ hγ.le hγ₁ 20)
  have hpro (h : Cube H) (i : ↥(preparedDNFActiveClusters C (U h) r γ)) :
      average (clusterOr C (T h i)) ≤ 1/2 :=
    activeCluster_probability_le_half C long (preparedDNFTerms C (U h) r γ) r W hW
      (fun j hj => (hwidth j hj).1) hread i
  have hdis (h : Cube H) (i : ↥(preparedDNFActiveClusters C (U h) r γ)) :
      reg h i → Disjoint (clusterUnion C (T h i)) (clusterUnion (short h) Finset.univ) := by
    rw [clusterUnion_subtype_univ C (preparedDNFShortTerms C (U h) r γ)]
    exact id
  have hcorr := nativeFiberCorrelation_on_sampledGraph static r w hsread hswidth f hf hα hα₁ hτ hτ₁ hη z v hv hp
    ℓ₀ ℓ W D hD a₀ (fun h => preparedDNFScale_bounds C (U h) r γ hread) short hshortWidth hshort
    (fun _ => C) T hcontains hpro reg hdis (B := B) (show 0 ≤ B from (Real.exp_pos _).le) (pow_nonneg hγ.le 5)
  dsimp only at hcorr
  specialize hcorr (fun h flag => sparseDNFFiber_mask_moments hr C (preparedDNFTerms C (U h) r γ)
    wmax hγ hγ₁ hread (preparedDNFTerms_mass C (U h) r hγ hγ₁) adj flag)
  let truth := fun h => dnfSign (U h) (fun i => (C i).holds)
  let approx := fun h => preparedDNFApproximation C (U h) r γ
  let fH (h : Cube H) (x : Cube (Fin n)) := f (sumCube h x)
  have hl (h : Cube H) : l2Norm (fH h) ≤ 1 := by
    unfold l2Norm l2Sq
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ((average_mono ?_).trans_eq (average_const (Ω := Cube (Fin n)) 1))
    intro x
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (fH h x)) zero_le_one).mpr (hf (sumCube h x))
  have hpoint (h : Cube H) :
      correlation (fH h) (truth h) - (6*γ^5+2*γ^6) ≤ correlation (fH h) (approx h) := by
    have he := abs_correlation_le (fH h) (fun x => approx h x-truth h x)
    rw [correlation_sub_right] at he
    have hnear := preparedDNFApproximation_error hr C (U h) hread hγ hγ₁
    have hb := he.trans ((mul_le_mul_of_nonneg_right (hl h) (Real.sqrt_nonneg _)).trans
      (by simpa only [one_mul] using hnear))
    linarith [(abs_le.mp hb).1]
  have hav := average_mono hpoint
  rw [average_sub, average_const] at hav
  dsimp only
  change average (fun h => correlation (fH h) (preparedDNFMasked C (U h) r γ adj)) ≥ _
  change average (fun h => correlation (fH h) (preparedDNFMasked C (U h) r γ adj)) ≥
    average (fun h => correlation (fH h) (approx h)) -
      8 * (B * Real.sqrt ((2*τ*(r*w:ℕ)*(1-α)⁻¹+4*η*(nativePairs static).card)/(α^2)^D) + γ^5) at hcorr
  change _ ≥ average (fun h => correlation (fH h) (truth h)) - _
  linarith only [hav, hcorr]

/-- The structural approximation terms in Lemma B.10 are required to fit
inside a small error budget. In the weak-search range they cost at most γ/8. -/
theorem dnfMask_structural_error_budget {γ : ℝ} (hγ : 0 ≤ γ) (hsmall : γ ≤ 1/16) :
    2*γ^6+14*γ^5 ≤ γ/8 := by
  have h4 : γ^4 ≤ (1/16:ℝ)^4 := pow_le_pow_left₀ hγ hsmall 4
  have h5 : γ^5 ≤ γ*(1/16:ℝ)^4 := by
    simpa only [← pow_succ'] using mul_le_mul_of_nonneg_left h4 hγ
  have h6 : γ^6 ≤ γ^5 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hγ 5) (hsmall.trans (by norm_num))
  nlinarith

theorem preparedDNFMasked_correlation {r : ℕ} (hr : 0 < r)
    (C : N → Conjunction (Fin n)) (U : Cube H → Finset N)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (f : Cube (H ⊕ Fin n) → ℝ) (hf : IsBounded f)
    {m : ℕ} (z v : EnergyTape (H ⊕ Fin n) m)
    {α τ η : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hη : 0 ≤ η)
    (hv : ∀ i, |vertexEstimate f z i - vertexEnergy α f i| ≤ η)
    (hp : ∀ i j, |pairEstimate f v i j - pairEnergy (α^2) f i j| ≤ η) :
    let adj (i j : Fin n) := observePair (graphUpper f z η) (graphLower f v η) τ (.inr i) (.inr j)
    let D := preparedDNFDegree C H r γ
    let w := r*dnfWidthCutoff (Fintype.card N) γ
    let static := fun j : ↥(preparedDNFStatic C r γ) => clusterUnion C j.val
    let err := 2*γ^6+14*γ^5 + 8*(dnfIndependentL4 r γ *
      Real.sqrt ((2*τ*(r*w:ℕ)*(1-α)⁻¹+4*η*(nativePairs static).card)/(α^2)^D))
    average (fun h => correlation (fun x => f (sumCube h x)) (preparedDNFMasked C (U h) r γ adj)) ≥
      average (fun h => correlation (fun x => f (sumCube h x)) (dnfSign (U h) (fun i => (C i).holds))) - err := by
  exact preparedDNFMasked_correlation_common hr C U hread hγ hγ₁
    (r*dnfWidthCutoff (Fintype.card N) γ) (preparedDNFDegree C H r γ)
    le_rfl le_rfl f hf z v hα hα₁ hτ hτ₁ hη hv hp

end
end LeanPapers.LowRankCuts
