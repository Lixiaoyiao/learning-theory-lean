import A4CHDiffuseFallbackMeasure
import A4CHPrefixRiskSuccess

/-! On diffuse training records the actual section-risk success predicate
matches the high score after deleting named test-null fallback matches. -/

open Lattice A4CodedNull A4SectionRisk
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedDiffusePrefixSuccess_off_testNull {Γ : B}
    (d : ModelRiskCutNames B) (U E H L atoms embed label default i t s : bSet B) (n : ℕ)
    (f : bSet B → bSet B) (hf : ∀ v w, (v =ᴮ w) ≤ f v =ᴮ f w)
    (hOrd : Γ ≤ bSet.Ord U) (hi : Γ ≤ i ∈ᴮ U)
    (hs : Γ ≤ s ∈ᴮ d.training) (hS : Γ ≤ bSet.is_func s)
    (hN : Γ ≤ sigmaIdealClosureValue d.testComplete)
    (hE : Γ ≤ bSet.is_func' d.testing d.labelCarrier embed) (hD : Γ ≤ default ∈ᴮ d.labelCarrier)
    (hLive : Γ ≤ diffuseTrainingValue d.testing atoms s n)
    (hOff : Γ ≤ (s ∈ᴮ namedDiffuseTrainingExceptional d.training d.testing d.labelCarrier
      atoms embed label d.testComplete n)ᶜ)
    (hF : Γ ≤ ⨅ q : bSet B, (q ∈ᴮ bSet.prod (bSet.prod d.training d.testing) d.obsCarrier) ⟹
      (f q ∈ᴮ d.labelCarrier))
    (hEval : Γ ≤ ⨅ (x : bSet B) (a : bSet B), ((x ∈ᴮ d.testing) ⊓ (a ∈ᴮ d.obsCarrier)) ⟹
      ((f (bSet.pair (bSet.pair s x) a) ∈ᴮ d.labelCarrier) ⊓
        diffuseFallbackValue d.testing atoms embed default s (f (bSet.pair (bSet.pair s x) a)) n))
    (hLabel : Γ ≤ bSet.is_func L) (hObs : Γ ≤ bSet.is_func d.obsGraph) (hLab : Γ ≤ bSet.is_func d.labelGraph)
    (hFixed : Γ ≤ ⨅ (x : bSet B) (y : bSet B),
      (bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ d.labelGraph) ⟹ (bSet.pair x y ∈ᴮ label)) :
    let D := bSet.prod (bSet.prod d.training d.testing) d.obsCarrier
    let rule := namedPrefixRule D U d.labelCarrier E H L f
    ∃ N : bSet B, Γ ≤ N ∈ᴮ d.testComplete ∧
      ∀ {Δ : B}, Δ ≤ Γ → ∀ (x a y : bSet B),
        Δ ≤ x ∈ᴮ d.testing → Δ ≤ a ∈ᴮ d.obsCarrier → Δ ≤ y ∈ᴮ d.labelCarrier →
        Δ ≤ (x ∈ᴮ N)ᶜ →
        Δ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ d.obsGraph →
        Δ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ d.labelGraph →
        Δ ≤ bSet.pair i (bSet.pair (bSet.pair s x) a) ∈ᴮ E →
        Δ ≤ bSet.pair (bSet.pair i (bSet.pair (bSet.pair s x) a)) y ∈ᴮ L →
        Δ ≤ (bSet.pair (bSet.pair s x) a ∈ᴮ namedBadUnion D i
          (namedPrefixIncompatibility U D d.labelCarrier E H L i))ᶜ →
        Δ ≤ biimp (successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x)
          (bSet.pair i (bSet.pair (bSet.pair s x) a) ∈ᴮ H) := by
  obtain ⟨N,hTest,hAway⟩ := namedDiffuseDecisionFallback_wrong_off_testNull n f hN hS hE hD hs hLive hOff hEval
  refine ⟨N,hTest,?_⟩
  intro Δ hΔ x a y hx ha hy hn hao hyt hEi hLi hg
  have hNativeLabel := (le_inf (hΔ.trans ((hFixed.trans (iInf_le _ x)).trans (iInf_le _ y))) hyt).trans
    bv_imp_elim
  have hWrong := (le_inf (hΔ.trans (((hAway.trans (iInf_le _ x)).trans (iInf_le _ a)).trans (iInf_le _ y)))
    (le_inf (le_inf (le_inf hx ha) hNativeLabel) hn)).trans bv_imp_elim
  exact namedPrefixRule_successAt_iff f (hΔ.trans hOrd) (hΔ.trans hi) (hΔ.trans hs) hx ha hy
    (hΔ.trans hF) hf (hΔ.trans hLabel) (hΔ.trans hObs) (hΔ.trans hLab) hao hyt hEi hLi hWrong hg

#print axioms namedDiffusePrefixSuccess_off_testNull

end A4CH

