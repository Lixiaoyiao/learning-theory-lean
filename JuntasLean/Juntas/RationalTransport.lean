import Juntas.Rational
import Juntas.ErrorLaw

/-! Exact rational distributions for both transports and the truncated
sparse error table. This proves rational realizability separately from
the quantitative approximation of public sampling. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
theorem rational_uniform (X : Type) [Fintype X] [Nonempty X] : RationalLaw (Law.uniform X) := by
  intro _
  exact ⟨1/(Fintype.card X:ℚ),by simp [Law.uniform]⟩

theorem RationalLaw.pi {μ : I → Law X} (h : ∀ i, RationalLaw (μ i)) :
    RationalLaw (Law.piLaw μ) := by
  choose a ha using h
  intro x
  exact ⟨∏ i, a i (x i),by simp [Law.piLaw,ha]⟩

theorem RationalLaw.iid {μ : Law X} (h : RationalLaw μ) (k : ℕ) :
    RationalLaw (μ.iid k) := RationalLaw.pi fun _ => h

theorem RationalLaw.bind {μ : Law X} {K : X → Law Y} (h : RationalLaw μ)
    (hk : ∀ x, RationalLaw (K x)) : RationalLaw (μ.bind K) := by
  choose a ha using h
  choose b hb using hk
  intro y
  exact ⟨∑ i, a i * b i y,by simp [Law.bind,Law.mean,ha,hb]⟩

theorem rational_balancing [DecidableEq X] [Nonempty X] (K : X → Law X)
    (h : ∀ x, RationalLaw (K x)) (hc : CloseColumns fun i => (K i).w) :
    ∃ π : Law X, RationalLaw π ∧ (∀ i, 0 < π.w i) ∧ π.bind K = Law.uniform _ := by
  obtain ⟨μ,hh,he⟩ := balanced_prior K hc
  have hr : RationalLaw (μ.bind K) := by rw [he]; exact rational_uniform _
  obtain ⟨π,hπ,hpos,heq⟩ := rational_mix μ K h hr
  exact ⟨π,hπ,fun i => (hpos i).mpr (hh i),heq.trans he⟩

namespace LWE
variable {B C H q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    {σ : Noise E B} (m : Moduli B C H q)

theorem lumpTable_rational {L : ℕ} {μ : Law (Small L)} (h : RationalLaw μ) (k : ℕ) :
    RationalLaw (lumpTable μ k) :=
  ((h.iid k).prod h).map _

theorem rational_nine (h : RationalLaw σ.μ) : RationalLaw (nineLaw σ) := by
  have hh := h.prod (h.prod h)
  exact hh.prod (hh.prod hh)

include m in
theorem rational_transport (h : RationalLaw σ.μ) (hp : 1/(2*C:ℝ) ≤ σ.p) (b : Bool) :
    ∃ ν : Law (Nine (ZMod q) → Nine (ZMod q)),
      RationalLaw ν ∧ (∀ L, 0 < ν.w L → IsAffine L) ∧
      ∀ x, (ν.bind (fun L => (nineLaw σ).map (fun e => L (input9 σ q e)))).w x =
        if label H x = b then (2:ℝ) / Fintype.card (Nine (ZMod q)) else 0 := by
  obtain ⟨μ,hμ,he⟩ := transport_pointwise m hp b
  let K (L : Nine (ZMod q) → Nine (ZMod q)) :=
    (nineLaw σ).map (fun e => L (input9 σ q e))
  have hr (L) : RationalLaw (K L) := (rational_nine h).map _
  have hy : RationalLaw (μ.bind K) := by
    intro x
    refine ⟨if label H x = b then 2/(Fintype.card (Nine (ZMod q)):ℚ) else 0,?_⟩
    unfold K
    rw [he]
    split <;> simp
  obtain ⟨ν,hν,hpos,hk⟩ := rational_mix μ K hr hy
  refine ⟨ν,hν,fun L hl => hμ L ((hpos L).mp hl),?_⟩
  intro x
  exact (congrArg (fun p => Law.w p x) hk).trans (he x)

end LWE
end Juntas
