import Juntas.EdgeTable

/-! Evaluate the public edge list against an arbitrary test. The
only term changed by redistribution is the all-zero error. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Template
open Formula AffineTable
variable {B C H q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)


section Algebra
variable {τ : Noise E B} (A : Half τ C H q)

theorem corrected_shear (hp : 1/(2*C:ℝ) ≤ τ.p) (w : ℝ → ℝ → ℝ)
    (b c : Fin H) (D F : ZMod q) (g : Tri (ZMod q) → ℝ) :
    (∑ a, (A.W b*A.W c/6 + adjustment m A w b c a/τ.p^9) *
      (nineLaw τ).mean (fun x => driftMean τ q (pairDraw τ C b c D F g) x a)) =
      A.W b*A.W c/6 * rawBlock τ C b c D F g +
      ∑ a, adjustment m A w b c a * g (a,low q b,low q c) := by
  let J := adjustment m A w b c
  let P (a : ZMod q) := fun g => (nineLaw τ).mean
    (fun x => driftMean τ q (pairDraw τ C b c D F g) x a)
  let f := pairDraw τ C b c D F g
  have hl : ∑ a, P a g = rawBlock τ C b c D F g := by
    refine Eq.trans (uniform_free τ f) ?_
    simp only [f,nineLaw,tripleLaw,Law.mean_prodLaw,pairDraw,rawBlock,Law.mean_const]
  have hj : ∑ a, J a * P a g = τ.p^9 * ∑ a, J a * g (a,low q b,low q c) := by
    refine Eq.trans (effect_of_change τ m J (adjustment_centered m A w b c) f) ?_
    simp only [f,pairDraw,show (origin τ).2.1 = rep3 τ.z from rfl,
      show (origin τ).2.2 = rep3 τ.z from rfl,constrained,embed_zero,word_zero]
  have ht := p_pos τ (NeZero.pos C) hp
  change (∑ a, (A.W b*A.W c/6 + J a/τ.p^9)*P a g) = _
  simp only [add_mul,sum_add_distrib,← mul_sum]
  rw [hl]
  have hs : ∑ a, J a / τ.p^9 * P a g = ∑ a, J a * g (a,low q b,low q c) := by
    simp only [div_mul_eq_mul_div,← sum_div,hj]
    field_simp
  rw [hs]

theorem corrected_pair (hp : 1/(2*C:ℝ) ≤ τ.p) (w : ℝ → ℝ → ℝ)
    (b c : Fin H) (g : Tri (ZMod q) → ℝ) :
    (A.rule b).mean (fun D => (A.rule c).mean (fun F =>
      ∑ a, (A.W b*A.W c/6 + adjustment m A w b c a/τ.p^9) *
        (nineLaw τ).mean (fun x => driftMean τ q (pairDraw τ C b c D F g) x a))) =
    A.W b*A.W c/6 * (A.channel b).mean (fun x => (A.channel c).mean fun y =>
        ∑ t, g (t,x,y)) +
      ∑ a, adjustment m A w b c a * g (a,low q b,low q c) := by
  simp_rw [corrected_shear m A hp]
  simp only [Law.mean_add,Law.mean_smul,Law.mean_const,Half.channel,
    Law.mean_bind,Law.mean_map,rawBlock]
  congr 2
  apply congrArg (A.rule b).mean
  funext D
  rw [Law.mean_comm]

theorem corrected_total (w : ℝ → ℝ → ℝ) (g : Tri (ZMod q) → ℝ) :
    (∑ b, ∑ c, (A.W b*A.W c/6 * (A.channel b).mean (fun x => (A.channel c).mean fun y =>
        ∑ t, g (t,x,y)) +
      ∑ a, adjustment m A w b c a * g (a,low q b,low q c))) =
    ∑ z, edgeTerm A w z g := by
  simp only [sum_add_distrib]
  rw [pair_channel A (fun x y => ∑ t, g (t,x,y))]
  rw [reverse_sum (fun z => edgeTerm A w z g)]
  rw [Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [sum_halves m,sum_halves m,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [edgeTerm,rev,low3,tripleMap,high1,adjustment_low,adjustment_high]
  ring

end Algebra

theorem edge_eval (i : Domain σ C) {w : ℝ → ℝ → ℝ} (hw : WeightOK w)
    (g : Tri (ZMod q) → ℝ) :
    (edge σ m hw).integrate i (nineLaw (source σ i)) (input9 σ q) (g ∘ observe9 q) =
      ∑ z, edgeTerm (realized σ m i) w z g := by
  rw [expand_edge,← corrected_total m]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl fun c _ => corrected_pair m (realized σ m i) i.property w b c g

end Juntas.LWE.Template
