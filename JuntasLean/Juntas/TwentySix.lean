import Juntas.UpperSpan

/-! The two directions of the restricted query exponent, for every
allowed growth sequence. The low-cost decoder is independent of the
precision used to express the limiting rate. -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace Juntas.Decoding
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] (c : Codec K)
    {k : ℕ → ℕ} {δ τ : ℝ}

def Achievable (c : Codec K) (k : ℕ → ℕ) (τ a : ℝ) :=
  ∃ (q : ℕ → ℕ) (e : ℕ → ℝ), AtRate k a (fun u => q u) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ u in atTop, ∃ hk : 32 ≤ k u,
      AvailableDecoder c hk u (threshold (Fintype.card K) τ u (k u)) (q u) (e u)

theorem upper_limit_26 (h : Regime k) (hd : Critical (Fintype.card K) δ) (hτ : 0 < τ) :
    Achievable c k τ (theta τ δ) := by
  have hQ : 2 ≤ Fintype.card K := Fintype.one_lt_card
  unfold theta
  rcases le_total τ (δ/4) with he|he
  · rw [min_eq_left he]
    refine ⟨fun u => readBudget (Fintype.card K) τ u (k u),fun u => exp (-(u:ℝ)),
      h.read_price hQ hτ,?_,?_⟩
    · simpa only [one_mul] using (exp_decay (by norm_num : (0:ℝ)<1)).tendsto
    exact (h.large hQ hτ).mono (fun _ hu => ⟨hu.high,reader c hu⟩)
  rw [min_eq_right he]
  refine ⟨fun u => spanBudget (Fintype.card K) τ δ u (k u),
    fun u => spanError (Fintype.card K) δ u (k u),h.span_price hQ hτ hd,
    span_error_tends h hQ hd,?_⟩
  filter_upwards [h.large hQ hτ,h.grows.eventually hd.window,
    (width_tends.comp h.grows).eventually (eventually_ge_atTop 8)] with u hu hw hm
  exact ⟨hu.high,(span_upper c hu hd hw hm).1⟩

theorem restricted_26 (h : Regime k) (hd : Critical (Fintype.card K) δ) (hτ : 0 < τ) :
    (∀ ε > 0, ∀ η > 0, ∀ᶠ u in atTop, LowSuccess c τ δ ε η u (k u)) ∧
      Achievable c k τ (theta τ δ) :=
  ⟨fun _ hε _ hη => lower_limit_26 c h hd hτ hε hη,upper_limit_26 c h hd hτ⟩

theorem full_matrix_26 (h : Regime k) (hd : Critical (Fintype.card K) δ) (hτ : 0 < τ) :
    AtRate k (δ/4) (fun u => (spanBudget (Fintype.card K) τ δ u (k u):ℝ)) ∧
    Tendsto (fun u => spanError (Fintype.card K) δ u (k u)) atTop (𝓝 0) ∧
    ∀ᶠ u in atTop, ∃ (hk : 32 ≤ k u)
      (hs : Nonempty (Weight (SupportIndex u) (trialSize (Fintype.card K) τ u (k u)))),
      ∀ S, @jointFailure K _ _ _ (k u) c hk u _ hs (trialCount δ u (k u)) S ≤
        spanError (Fintype.card K) δ u (k u) := by
  have hQ : 2 ≤ Fintype.card K := Fintype.one_lt_card
  refine ⟨h.span_price hQ hτ hd,span_error_tends h hQ hd,?_⟩
  filter_upwards [h.large hQ hτ,h.grows.eventually hd.window,
    (width_tends.comp h.grows).eventually (eventually_ge_atTop 8)] with u hu hw hm
  exact ⟨hu.high,(span_upper c hu hd hw hm).2⟩

end Juntas.Decoding
