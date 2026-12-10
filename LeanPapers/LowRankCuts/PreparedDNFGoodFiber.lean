import LeanPapers.LowRankCuts.PreparedMaskCorrelation
import LeanPapers.LowRankCuts.DNFGraphParameters

/-! The good fiber furnished by the uniformly calibrated graph. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators
noncomputable section

variable {n : ℕ} {H N : Type*} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]

/-- The actual graph parameters and prepared native polynomials give a
fiber of correlation at least γ/2 on the joint accuracy event. -/
theorem preparedDNFMasked_goodFiber {r : ℕ} (hr : 0 < r) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1/16)
    (C : N → Conjunction (Fin n)) (U : Cube H → Finset N)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (f : Cube (H ⊕ Fin n) → ℝ) (hf : IsBounded f)
    (hedge : γ ≤ average (fun h => correlation
      (fun x => f (sumCube h x)) (dnfSign (U h) (fun i => (C i).holds))))
    {m : ℕ} (z v : EnergyTape (H ⊕ Fin n) m) :
    let D := preparedDNFDegree C H r γ
    let α := dnfGraphNoise D
    let B := dnfIndependentL4 r γ
    let τ := dnfGraphThreshold γ B α D (r*(r*dnfWidthCutoff (Fintype.card N) γ))
    let η := dnfGraphPrecision γ B α D n
    let adj (i j : Fin n) := observePair (graphUpper f z η) (graphLower f v η) τ (.inr i) (.inr j)
    (∀ i, |vertexEstimate f z i - vertexEnergy α f i| ≤ η) →
    (∀ i j, |pairEstimate f v i j - pairEnergy (α^2) f i j| ≤ η) →
      ∃ h : Cube H, γ/2 ≤ correlation (fun x => f (sumCube h x)) (preparedDNFMasked C (U h) r γ adj) := by
  let D := preparedDNFDegree C H r γ
  let α := dnfGraphNoise D
  let B := dnfIndependentL4 r γ
  let w := r*dnfWidthCutoff (Fintype.card N) γ
  let τ := dnfGraphThreshold γ B α D (r*w)
  let η := dnfGraphPrecision γ B α D n
  let adj (i j : Fin n) := observePair (graphUpper f z η) (graphLower f v η) τ (.inr i) (.inr j)
  let static := fun j : ↥(preparedDNFStatic C r γ) => clusterUnion C j.val
  dsimp only
  intro hz hv
  have hα := dnfGraphNoise_budget D
  have hB : 0 < B := Real.exp_pos _
  have ht := dnfGraph_estimation_budgets D (r*w) n hγ hB hα.1 hα.2.1
  have hc : (nativePairs static).card ≤ n^2 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using Finset.card_le_univ (nativePairs static)
  have hf₁ : γ ≤ 1 := hγ₁.trans (by norm_num)
  have h := preparedDNFMasked_correlation hr C U hread hγ hf₁ f hf z v
    hα.1 hα.2.1 ht.1 ht.2.1 ht.2.2.le hz hv
  dsimp only at h
  have hg := dnfGraph_loss_budget D (r*w) n (nativePairs static).card hγ hB hα.1 hα.2.1 hc
  dsimp only at hg
  have hs := dnfMask_structural_error_budget hγ.le hγ₁
  let score (h : Cube H) := correlation (fun x => f (sumCube h x)) (preparedDNFMasked C (U h) r γ adj)
  have hh : γ/2 ≤ average score := by
    change average score ≥ average (fun h => correlation
      (fun x => f (sumCube h x)) (dnfSign (U h) (fun i => (C i).holds))) -
        (2*γ^6+14*γ^5 + 8*(B * Real.sqrt ((2*τ*(r*w:ℕ)*(1-α)⁻¹+4*η*(nativePairs static).card)/(α^2)^D))) at h
    change 8*(B * Real.sqrt ((2*τ*(r*w:ℕ)*(1-α)⁻¹+4*η*(nativePairs static).card)/(α^2)^D)) ≤ γ/8 at hg
    linarith only [hedge,hs,hg,h,hγ]
  change ∃ h, γ/2 ≤ score h
  by_contra! hlt
  have he : average score < average (fun _ : Cube H => γ/2) := by
    unfold average
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h _ => hlt h)
  rw [average_const] at he
  exact (not_lt_of_ge hh) he

/-- The proof-only assertion that a tail fiber achieves the required
correlation wherever the calibrated graph estimates are accurate. -/
def HasPreparedDNFGoodFiber (C : N → Conjunction (Fin n)) (U : Cube H → Finset N)
    (r : ℕ) (γ : ℝ) (f : Cube (H ⊕ Fin n) → ℝ) : Prop :=
  let D := preparedDNFDegree C H r γ
  let α := dnfGraphNoise D
  let B := dnfIndependentL4 r γ
  let τ := dnfGraphThreshold γ B α D (r*(r*dnfWidthCutoff (Fintype.card N) γ))
  let η := dnfGraphPrecision γ B α D n
  ∀ {m : ℕ} (z v : EnergyTape (H ⊕ Fin n) m),
    (∀ i, |vertexEstimate f z i - vertexEnergy α f i| ≤ η) →
    (∀ i j, |pairEstimate f v i j - pairEnergy (α^2) f i j| ≤ η) →
        ∃ h : Cube H, γ/2 ≤ correlation (fun x => f (sumCube h x))
          (preparedDNFMasked C (U h) r γ
            (fun i j => observePair (graphUpper f z η) (graphLower f v η) τ (.inr i) (.inr j)))

set_option maxHeartbeats 700000 in
/-- Any comparator in the original class supplies the head and tail
representation needed by the calibrated-graph argument. -/
theorem boundedReadClass_goodFiber {s r k : ℕ} (hr : 0 < r) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1/16)
    (f c : Cube (Fin n) → ℝ) (hf : IsBounded f)
    (hc : c ∈ boundedReadClass n s r k) (hedge : γ ≤ correlation f c) :
    ∃ q ≤ s, ∃ (C : Fin q → Conjunction (Fin n)) (head : Finset (Fin n)),
      head.card ≤ k ∧ c = dnfSign Finset.univ (fun i => (C i).holds) ∧
      HasPreparedDNFGoodFiber (fun i => tailConjunction head (C i)) (activeHeadTerms head C)
        r γ (headTailPullback head f) := by
  obtain ⟨q,hq,C,head,hh,hread,rfl⟩ := hc
  refine ⟨q,hq,C,head,hh,rfl,?_⟩
  have hcorr := hedge
  rw [correlation_headTail head] at hcorr
  simp_rw [headTail_dnfSign] at hcorr
  have hbound : IsBounded (headTailPullback head f) := fun x => hf _
  intro m z v hz hv
  exact preparedDNFMasked_goodFiber hr hγ hγ₁ (fun i => tailConjunction head (C i)) (activeHeadTerms head C)
    (tailConjunction_read head C hread) (headTailPullback head f) hbound hcorr z v hz hv

end
end LeanPapers.LowRankCuts
