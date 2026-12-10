import LeanPapers.LowRankCuts.PreparedDNFGoodFiber
import LeanPapers.LowRankCuts.EnergyReindex
import LeanPapers.LowRankCuts.EmbeddedWalshMask

/-! Graph parameters depend on declared size and head bounds, not on the
unknown representation. The actual tapes are reinterpreted only in the proof. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

def commonDNFWidth (s r : ℕ) (γ : ℝ) : ℕ := r * dnfWidthCutoff s γ

def commonDNFDegree (s r k : ℕ) (γ : ℝ) : ℕ :=
  dnfShortDegree r γ * dnfShortWidth r γ + dnfLongDegree r γ * commonDNFWidth s r γ + k

def commonDNFNoise (s r k : ℕ) (γ : ℝ) : ℝ :=
  dnfGraphNoise (commonDNFDegree s r k γ)

def commonDNFThreshold (s r k : ℕ) (γ : ℝ) : ℝ :=
  dnfGraphThreshold γ (dnfIndependentL4 r γ) (commonDNFNoise s r k γ)
    (commonDNFDegree s r k γ) (r * commonDNFWidth s r γ)

def commonDNFPrecision (n s r k : ℕ) (γ : ℝ) : ℝ :=
  dnfGraphPrecision γ (dnfIndependentL4 r γ) (commonDNFNoise s r k γ)
    (commonDNFDegree s r k γ) n

theorem dnfWidthCutoff_mono {a b : ℕ} (hab : a ≤ b) {γ : ℝ} (hγ : 0 < γ) :
    dnfWidthCutoff a γ ≤ dnfWidthCutoff b γ := by
  unfold dnfWidthCutoff
  apply Nat.ceil_mono
  have ha : (a:ℝ)+1 ≤ (b:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hab 1
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ha (by positivity))

variable {H N : Type*} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]

/-- The actual full-coordinate graph gives the good-fiber statement. Its
threshold, precision and noise level use upper bounds on the number of
terms and head coordinates. -/
theorem dnfGraph_goodFiber_of_momentBound {n m r W D : ℕ} (hr : 0 < r)
    (e : H ⊕ Fin n ≃ Fin m) {γ B : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1/16)
    (hw' : r * dnfWidthCutoff (Fintype.card N) γ ≤ W)
    (hD : dnfShortDegree r γ * dnfShortWidth r γ + dnfLongDegree r γ*W + Fintype.card H ≤ D)
    (hB : dnfIndependentL4 r γ ≤ B)
    (C : N → Conjunction (Fin n)) (U : Cube H → Finset N)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (f : Cube (Fin m) → ℝ) (hf : IsBounded f)
    (hedge : γ ≤ average (fun h => correlation
      (fun x => f (joinCube e h x)) (dnfSign (U h) (fun i => (C i).holds))))
    {samples : ℕ} (z w : EnergyTape (Fin m) samples) :
    let α := dnfGraphNoise D
    let τ := dnfGraphThreshold γ B α D (r*W)
    let η := dnfGraphPrecision γ B α D m
    let adj := observePair (graphUpper f z η) (graphLower f w η) τ
    (∀ i, |vertexEstimate f z i - vertexEnergy α f i| ≤ η) →
    (∀ i j, |pairEstimate f w i j - pairEnergy (α^2) f i j| ≤ η) →
      ∃ h : Cube H, γ/2 ≤ correlation (fun x => f (joinCube e h x))
        (preparedDNFMasked C (U h) r γ (tailGraph e adj)) := by
  let α := dnfGraphNoise D
  let τ := dnfGraphThreshold γ B α D (r*W)
  let η := dnfGraphPrecision γ B α D m
  let f' := cubePullback e f
  let z' := mapEnergyTape e samples z
  let w' := mapEnergyTape e samples w
  let adj := observePair (graphUpper f z η) (graphLower f w η) τ
  let adj' (i j : Fin n) := observePair (graphUpper f' z' η) (graphLower f' w' η) τ (.inr i) (.inr j)
  dsimp only
  intro hz hw
  have hBpos : 0 < B := (Real.exp_pos _).trans_le hB
  have hα := dnfGraphNoise_budget D
  have ht := dnfGraph_estimation_budgets D (r*W) m hγ hBpos hα.1 hα.2.1
  have hzb (i : H ⊕ Fin n) : |vertexEstimate f' z' i - vertexEnergy α f' i| ≤ η := by
    rw [show vertexEstimate f' z' i = vertexEstimate f z (e i) from vertexEstimate_pullback e f _ z i,
      show vertexEnergy α f' i = vertexEnergy α f (e i) from vertexEnergy_pullback e f α i]
    exact hz (e i)
  have hwb (i j : H ⊕ Fin n) : |pairEstimate f' w' i j - pairEnergy (α^2) f' i j| ≤ η := by
    rw [show pairEstimate f' w' i j = pairEstimate f w (e i) (e j) from pairEstimate_pullback e f _ w i j,
      show pairEnergy (α^2) f' i j = pairEnergy (α^2) f (e i) (e j) from pairEnergy_pullback e f _ i j]
    exact hw (e i) (e j)
  have hadj : adj' = tailGraph e adj := by
    funext i j
    exact propext (observedPair_pullback e f samples z w η τ (.inr i) (.inr j))
  have hb : IsBounded f' := fun x => hf _
  have hf₁ : γ ≤ 1 := hγ₁.trans (by norm_num)
  have h := preparedDNFMasked_correlation_common hr C U hread hγ hf₁ W D hw' hD
    f' hb z' w' hα.1 hα.2.1 ht.1 ht.2.1 ht.2.2.le hzb hwb
  dsimp only at h
  let static := fun j : ↥(preparedDNFStatic C r γ) => clusterUnion C j.val
  have hn : n ≤ m := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (tailEmbedding e) (tailEmbedding e).injective
  have hc : (nativePairs static).card ≤ m^2 := by
    have hnn : (nativePairs static).card ≤ n^2 := by
      simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using Finset.card_le_univ (nativePairs static)
    exact hnn.trans (Nat.pow_le_pow_left hn 2)
  have hE := dnfGraph_loss_budget D (r*W) m (nativePairs static).card hγ
    hBpos hα.1 hα.2.1 hc
  dsimp only at hE
  have hsmall := dnfMask_structural_error_budget hγ.le hγ₁
  let score (h : Cube H) := correlation (fun x => f (joinCube e h x))
    (preparedDNFMasked C (U h) r γ (tailGraph e adj))
  have hh : γ/2 ≤ average score := by
    change average (fun h => correlation (fun x => f' (sumCube h x))
      (preparedDNFMasked C (U h) r γ adj')) ≥ average (fun h => correlation
        (fun x => f' (sumCube h x)) (dnfSign (U h) (fun i => (C i).holds))) -
      (2*γ^6+14*γ^5 + 8*(dnfIndependentL4 r γ * Real.sqrt
        ((2*τ*(r*W:ℕ)*(1-α)⁻¹+4*η*(nativePairs static).card)/(α^2)^D))) at h
    rw [hadj] at h
    change average score ≥ average (fun h => correlation (fun x => f (joinCube e h x))
      (dnfSign (U h) (fun i => (C i).holds))) - _ at h
    change 8*(B*Real.sqrt ((2*τ*(r*W:ℕ)*(1-α)⁻¹+4*η*(nativePairs static).card)/(α^2)^D)) ≤ γ/8 at hE
    have hBL := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB
      (Real.sqrt_nonneg ((2*τ*(r*W:ℕ)*(1-α)⁻¹+4*η*(nativePairs static).card)/(α^2)^D)))
      (show (0:ℝ) ≤ 8 by norm_num)
    linarith only [h,hE,hsmall,hedge,hγ,hBL]
  change ∃ h, γ/2 ≤ score h
  by_contra! hlt
  have he : average score < average (fun _ : Cube H => γ/2) := by
    unfold average
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h _ => hlt h)
  rw [average_const] at he
  exact (not_lt_of_ge hh) he

theorem commonDNFGraph_goodFiber {n m s r k : ℕ} (hr : 0 < r)
    (e : H ⊕ Fin n ≃ Fin m) (hs : Fintype.card N ≤ s) (hk : Fintype.card H ≤ k)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1/16)
    (C : N → Conjunction (Fin n)) (U : Cube H → Finset N)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (f : Cube (Fin m) → ℝ) (hf : IsBounded f)
    (hedge : γ ≤ average (fun h => correlation
      (fun x => f (joinCube e h x)) (dnfSign (U h) (fun i => (C i).holds))))
    {samples : ℕ} (z w : EnergyTape (Fin m) samples) :
    let α := commonDNFNoise s r k γ
    let τ := commonDNFThreshold s r k γ
    let η := commonDNFPrecision m s r k γ
    let adj := observePair (graphUpper f z η) (graphLower f w η) τ
    (∀ i, |vertexEstimate f z i - vertexEnergy α f i| ≤ η) →
    (∀ i j, |pairEstimate f w i j - pairEnergy (α^2) f i j| ≤ η) →
      ∃ h : Cube H, γ/2 ≤ correlation (fun x => f (joinCube e h x))
        (preparedDNFMasked C (U h) r γ (tailGraph e adj)) :=
  dnfGraph_goodFiber_of_momentBound hr e hγ hγ₁ (W := commonDNFWidth s r γ)
    (D := commonDNFDegree s r k γ) (Nat.mul_le_mul_left _ (dnfWidthCutoff_mono hs hγ))
    (Nat.add_le_add_left hk _) le_rfl C U hread f hf hedge z w

end
end LeanPapers.LowRankCuts
