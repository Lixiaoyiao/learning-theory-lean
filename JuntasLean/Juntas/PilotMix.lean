import Juntas.TimedValidation
import Juntas.Exceptional
import Juntas.PathMap

/-! Transferring the pilot quantile through approximate support
sampling, and averaging over one shared pilot choice. -/
noncomputable section
open scoped Classical
namespace Juntas.Clock
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {B : ℕ}

theorem certified_pilot (V : Timed Y B) (p p' : Law X) (μ : X → Law Y) {δ : ℝ}
    (he : Close δ p p') (hd : 100*δ ≤ 1/100) :
    98/100 ≤ ((V.records p' μ).iid 100).prob
      (fun z => 19/20 ≤ covered (V.records p μ) V.time (cutoff V.time z)) := by
  have hr : Close δ (V.records p μ) (V.records p' μ) :=
    (he.bind (fun x => (μ x).iid (B+400))).product_right V.coins
  have hh := ((hr.iid 100).event
    (fun z => 19/20 ≤ covered (V.records p μ) V.time (cutoff V.time z)))
  rw [Nat.cast_ofNat,abs_le] at hh
  linarith only [hh.2,hd,good_pilot (V.records p μ) V.time]

theorem shared_choice (μ : Law X) (p q : Law Y) (f : X → Y → ℝ)
    (hf : ∀ x, Test (f x)) {good : X → Prop}
    (h : 98/100 ≤ μ.prob good)
    (hg : ∀ x, good x → 99/100 ≤ p.mean (f x) - q.mean (f x)) :
    95/100 ≤ p.mean (fun y => μ.mean fun x => f x y) -
      q.mean (fun y => μ.mean fun x => f x y) := by
  let G (x) := p.mean (f x)-q.mean (f x)+1
  have h₀ (x) : 0 ≤ G x := by
    unfold G
    linarith [(p.test_mean (hf x)).1,(q.test_mean (hf x)).2]
  have h₁ := Law.lower_of_good μ good (g := G) (p := 199/100) h₀
    (fun x hx => by unfold G; linarith [hg x hx])
  unfold G at h₁
  rw [Law.mean_add,Law.mean_sub,Law.mean_const] at h₁
  rw [← Law.mean_comm μ p f,← Law.mean_comm μ q f]
  linarith only [h₁,h]

end Juntas.Clock
