import Juntas.StarEdge

/-! Exact signed correction of an edge using only nonnegative
sampling weights. The two constrained coordinates are averaged last. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {C H B q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
  {σ : Noise E B} (m : Moduli B C H q) (A : Half σ C H q)

def rawBlock (σ : Noise E B) (C : ℕ) (b c : Fin H) (D F : ZMod q)
    (g : Tri (ZMod q) → ℝ) :=
  (tripleLaw σ.μ).mean (fun x => (tripleLaw σ.μ).mean fun y =>
    ∑ t, g (t,constrained σ C b D x, constrained σ C c F y))

theorem edge_rule (hp : 1/(2*C:ℝ) ≤ σ.p) {w : ℝ → ℝ → ℝ} (hw : WeightOK w)
    (b c : Fin H) (D F : ZMod q) :
    Can9 σ q (fun g =>
      A.W b*A.W c/6 * rawBlock σ C b c D F g +
      ∑ a, adjustment m A w b c a * g (a,low q b,low q c)) := by
  let J := adjustment m A w b c
  let u := A.W b*A.W c/6
  let P (a : ZMod q) := fun g => (nineLaw σ).mean
    (fun x => driftMean σ q (pairDraw σ C b c D F g) x a)
  have he (a) : Can9 σ q (fun g => (u + J a / σ.p^9) * P a g) :=
    Attain.scale (reserve_nonneg m A hp hw b c a) (edge_single _ _ _ _ _ m)
  apply (Attain.sum he).congr
  intro g
  let f := pairDraw σ C b c D F g
  have hl : ∑ a, P a g = rawBlock σ C b c D F g := by
    refine Eq.trans (uniform_free σ f) ?_
    simp only [f,nineLaw,tripleLaw,Law.mean_prodLaw,pairDraw,rawBlock,Law.mean_const]
  have hj : ∑ a, J a * P a g = σ.p^9 * ∑ a, J a * g (a,low q b,low q c) := by
    refine Eq.trans (effect_of_change σ m J (adjustment_centered m A w b c) f) ?_
    simp only [f,pairDraw,show (origin σ).2.1 = rep3 σ.z from rfl,
      show (origin σ).2.2 = rep3 σ.z from rfl,constrained,embed_zero,word_zero]
  have ht := p_pos σ (NeZero.pos C) hp
  simp only [add_mul,sum_add_distrib,← mul_sum]
  rw [hl]
  have hs : ∑ a, J a / σ.p^9 * P a g = ∑ a, J a * g (a,low q b,low q c) := by
    simp only [div_mul_eq_mul_div,← sum_div,hj]
    field_simp
  rw [hs]

def Half.channel (a : Fin H) : Law (ZMod q) :=
  (A.rule a).bind fun D => (tripleLaw σ.μ).map (constrained σ C a D)

theorem Half.mean_channel (g : ZMod q → ℝ) :
    ∑ a, A.W a * (A.channel a).mean g = ∑ t, A.P t * g (low q t) := by
  simp only [Half.channel,Law.mean_bind,Law.mean_map]
  exact A.formula g

theorem edge_pair (hp : 1/(2*C:ℝ) ≤ σ.p) {w : ℝ → ℝ → ℝ} (hw : WeightOK w)
    (b c : Fin H) :
    Can9 σ q (fun g =>
      A.W b*A.W c/6 * (A.channel b).mean (fun x => (A.channel c).mean fun y =>
        ∑ t, g (t,x,y)) +
      ∑ a, adjustment m A w b c a * g (a,low q b,low q c)) := by
  let P (D F : ZMod q) (g : Tri (ZMod q) → ℝ) :=
    A.W b*A.W c/6 * rawBlock σ C b c D F g +
      ∑ a, adjustment m A w b c a * g (a,low q b,low q c)
  have h (D F : ZMod q) : Can9 σ q (P D F) := edge_rule m A hp hw b c D F
  have hu (D) : Can9 σ q (fun g => (A.rule c).mean (fun F => P D F g)) :=
    Attain.average _ (P := P D) (fun F _ => h D F)
  apply (Attain.average (A.rule b) (P := fun D g => (A.rule c).mean (fun F => P D F g))
    (fun D _ => hu D)).congr
  intro g
  simp only [P,Law.mean_add,Law.mean_smul,Law.mean_const,Half.channel,
    Law.mean_bind,Law.mean_map,rawBlock]
  congr 2
  apply congrArg (A.rule b).mean
  funext D
  rw [Law.mean_comm]


theorem pair_channel (g : ZMod q → ZMod q → ℝ) :
    (∑ b, ∑ c, A.W b * A.W c / 6 * (A.channel b).mean (fun x => (A.channel c).mean (g x))) =
    ∑ b, ∑ c, A.P b * A.P c / 6 * g (low q b) (low q c) := by
  have he (b : Fin H) :
      (∑ c, A.W b * A.W c / 6 * (A.channel b).mean (fun x => (A.channel c).mean (g x))) =
      A.W b * (A.channel b).mean (fun x => (∑ c, A.P c * g x (low q c)) / 6) := by
    simp_rw [← A.mean_channel]
    simp only [div_eq_mul_inv,Law.mean_mul,Law.mean_sum,Law.mean_smul,mul_sum,sum_mul]
    apply sum_congr rfl
    intro c _
    ring
  simp_rw [he]
  rw [A.mean_channel (fun x => (∑ c, A.P c * g x (low q c))/6)]
  simp only [div_eq_mul_inv,mul_sum,sum_mul]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  ring

end Juntas.LWE
