import Juntas.DistanceExp

/-! Lemma 27 with explicit probability loss for the ordered code
and no restriction on how quickly k tends to infinity. -/
noncomputable section
open Filter Real
open scoped Topology Classical
namespace Juntas.Decoding
variable {q k : ℕ} {δ : ℝ}

theorem risk27_nonneg (q : ℕ) (δ : ℝ) (k : ℕ) : 0 ≤ risk27 q δ k := by
  unfold risk27 codeRisk coverageFailure expectedFloor distanceFailure ballCost
  positivity

theorem risk27_tends (hq : 2 ≤ q) (hd : Critical q δ) :
    Tendsto (risk27 q δ) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun k : ℕ => ((k:ℝ)+1)*fading q k) atTop (𝓝 0) := by
    simpa only [pow_one,pow_zero,one_mul,zero_add,add_mul]
      using (fades hq 1).add (fades hq 0)
  have h₂ : Tendsto (fun k : ℕ => (q:ℝ)^2*k^2*(k+1:ℝ)*fading q k) atTop (𝓝 0) := by
    have h := ((fades hq 3).add (fades hq 2)).const_mul ((q:ℝ)^2)
    rw [zero_add,mul_zero] at h
    exact h.congr (fun x => by ring)
  have he := (h₁.add h₂).const_mul 2
  rw [zero_add,mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (risk27_nonneg _ _)) ?_
  filter_upwards [hd.window] with k h
  exact mul_le_mul_of_nonneg_left
    (add_le_add (distance_small hq hd h) (coverage_small hq hd h)) (by norm_num)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : Codec K)

theorem lemma_27 (hd : Critical (Fintype.card K) δ) (h : Window δ k) :
    (values c h.large).prob (fun H => ¬(Distant H (minimum δ k) ∧ Covers H (weightAt δ k))) ≤
    risk27 (Fintype.card K) δ k := by
  refine distance_coverage (x := δ-slack k) c h.large h.weight_range.1 h.weight_range.2
    ?_ (fun _ => minimum_upper h) h.fits
  have hp : 0 < slack k := by have := h.pos; unfold slack; positivity
  exact (show δ-slack k ≤ 1/2 from by linarith [hd.2.1]).trans (half_range Fintype.one_lt_card)

theorem distance_coverage_limit (hd : Critical (Fintype.card K) δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ h : 32 ≤ k, (values c h).prob
      (fun H => ¬(Distant H (minimum δ k) ∧ Covers H (weightAt δ k))) < ε := by
  filter_upwards [hd.window,(risk27_tends Fintype.one_lt_card hd).eventually
    (gt_mem_nhds hε)] with k h hk
  exact ⟨h.large,(lemma_27 c hd h).trans_lt hk⟩

end Juntas.Decoding
