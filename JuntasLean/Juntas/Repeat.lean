import Juntas.Colors
import Juntas.Condition
import Juntas.Coordinate
import Mathlib.Algebra.Ring.GeomSum

/-! Guessing and repetition. A linear lower bound in the conditional
success avoids requiring a uniform-in-instance success guarantee. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

theorem Law.pi_marginal (K : I → Law X) (i : I) :
    (Law.piLaw K).map (fun z => z i) = K i := by
  apply Law.ext_mean
  intro f
  rw [Law.mean_map,Law.resample _ i]
  simp

theorem Law.exists_trials (μ : Law X) (P : X → Prop) (t : ℕ) :
    (μ.iid t).prob (fun z => ∃ i, P (z i)) = 1 - (1-μ.prob P)^t := by
  have he := μ.prob_iid_all (fun x => ¬P x) t
  have hq : (fun z : Fin t → X => ∀ i, ¬P (z i)) = (fun z => ¬∃ i, P (z i)) := by
    funext _; simp
  rw [hq,Law.prob_not,Law.prob_not] at he
  linarith

theorem repeat_mono {p q : ℝ} (_hp : 0 ≤ p) (h : p ≤ q) (hq : q ≤ 1) (t : ℕ) :
    1-(1-p)^t ≤ 1-(1-q)^t :=
  sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hq) (sub_le_sub_left h _) t) _

theorem geometric_chord {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) (hq : q ≤ 1) (t : ℕ) :
    (1-(1-q)^t)*p ≤ (1-(1-p)^t)*q := by
  have he (r : ℝ) : 1-(1-r)^t = (∑ i ∈ range t, (1-r)^i)*r := by
    have hx := geom_sum_mul (1-r) t
    linarith
  rw [he,he p]
  have hg : ∑ i ∈ range t, (1-q)^i ≤ ∑ i ∈ range t, (1-p)^i := by
    apply sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (sub_nonneg.mpr hq) (sub_le_sub_left h _) i
  linarith only [mul_le_mul_of_nonneg_right hg (mul_nonneg hp (hp.trans h))]

theorem repeat_linear {g p q : ℝ} (hg : 0 ≤ g) (hu : g ≤ 1)
    (hp : q*g ≤ p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1) (t : ℕ) :
    (1-(1-q)^t)*g ≤ 1-(1-p)^t := by
  have hn := mul_nonneg hq.le hg
  have hh := geometric_chord hn (mul_le_of_le_one_right hq.le hu) hq' t
  apply le_trans _ (repeat_mono hn hp hp' t)
  exact (mul_le_mul_iff_left₀ hq).mp (by linarith only [hh])

def many (K : I → Law (Option Y)) (select : (I → Option Y) → Option Y) :=
  (Law.piLaw K).map select

theorem many_win (K : I → Law (Option Y)) (select : (I → Option Y) → Option Y)
    (z : Y) (h : ∀ r, (∃ i, r i = some z) → select r = some z) (i : I) :
    (K i).w (some z) ≤ (many K select).w (some z) := by
  rw [many,Law.map_w,← Law.pi_marginal K i,Law.map_w]
  exact Law.prob_mono _ fun r hr => h r ⟨_,hr⟩

def repeatPick (μ : Law (Option Y)) (t : ℕ) (select : (Fin t → Option Y) → Option Y) :=
  (μ.iid t).map select

theorem repeated_pick (μ : Law (Option Y)) (t : ℕ)
    (select : (Fin t → Option Y) → Option Y) (z : Y)
    (h : ∀ r, (∃ i, r i = some z) → select r = some z) :
    1 - (1-μ.w (some z))^t ≤ (repeatPick μ t select).w (some z) := by
  rw [← μ.prob_point,← Law.exists_trials,repeatPick,Law.map_w]
  exact Law.prob_mono _ h

theorem guess_amplification (μ : Law X) (P : X → Prop) (hp : 0 < μ.prob P)
    (K : X → Law (Option Y)) (g : X → ℝ) (hg : Test g) (z : Y)
    (h : ∀ x, P x → g x ≤ (K x).w (some z)) (t : ℕ)
    (select : (Fin t → Option Y) → Option Y)
    (hs : ∀ r, (∃ i, r i = some z) → select r = some z) :
    (1 - (1-μ.prob P)^t) * (μ.condition P hp).mean g ≤
      (repeatPick (μ.bind K) t select).w (some z) := by
  have hv : μ.prob P * (μ.condition P hp).mean g ≤ (μ.bind K).w (some z) := by
    rw [Law.restrict_mean]
    apply Law.mean_mono
    intro x
    split
    · exact h x (by assumption)
    exact Law.nonneg _ _
  have ht := (μ.condition P hp).test_mean hg
  exact (repeat_linear ht.1 ht.2 hv (Law.w_le_one _ _) hp (μ.prob_le_one _) t).trans
    (repeated_pick _ _ _ _ hs)

end Juntas
