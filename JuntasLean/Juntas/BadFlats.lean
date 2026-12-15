import Juntas.Flats

/-! A high moment for every fixed system controls even the affine
subspace chosen after inspecting the sample. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding
variable {K X A Y : Type} [Fintype X] [Fintype A] [Field K] [Fintype K]
    [AddCommGroup Y] [Module K Y] [Fintype Y] {g t : ℕ} {d : ℝ}
    (μ : Law A) (ρ : Law X) (B : A → X → Y)

theorem high_markov (f : A → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hd : 0 < d) (h : μ.mean (fun a => f a ^ t) ≤ d^t) :
    μ.prob (fun a => 2*d < f a) ≤ 1/(2:ℝ)^t := by
  have he : μ.prob (fun a => 2*d < f a) * (2*d)^t ≤ d^t := by
    rw [Law.prob,← Law.mean_mul]
    refine le_trans (μ.mean_mono ?_) h
    intro a
    split
    · rw [one_mul]
      exact pow_le_pow_left₀ (by positivity) (by assumption : 2*d < f a).le _
    rw [zero_mul]
    exact pow_nonneg (hf a) _
  rw [mul_pow,← mul_assoc] at he
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by simpa using he : _ ≤ 1*d^t) (by positivity)

def FlatBound (K : Type) [Field K] {X Y : Type} [Fintype X] [AddCommGroup Y]
    [Module K Y] (ρ : Law X) (y : X → Y) (g : ℕ) (d : ℝ) :=
  ∀ P : Y → Prop, Flat K g P → ρ.prob (fun x => P (y x)) ≤ 2*d

def flatRisk (q r g t : ℕ) := (q:ℝ)^(g*(r+1)) / 2^t

theorem simultaneous (hd : 0 < d)
    (hm : ∀ c : System K Y g, Function.Surjective c.1 →
      μ.mean (fun a => ρ.prob (fun x => systemTest c (B a x)) ^ t) ≤ d^t) :
    μ.prob (fun a => ¬FlatBound K ρ (B a) g d) ≤
      flatRisk (Fintype.card K) (finrank K Y) g t := by
  let Q (c : System K Y g) (a : A) :=
    Function.Surjective c.1 ∧ 2*d < ρ.prob (fun x => systemTest c (B a x))
  have he (c : System K Y g) : μ.prob (Q c) ≤ 1/(2:ℝ)^t := by
    by_cases h : Function.Surjective c.1
    · exact le_trans (μ.prob_mono (fun _ hc => hc.2))
        (high_markov μ _ (fun _ => ρ.prob_nonneg _) hd (hm c h))
    simp [Q,h,Law.prob]
  refine le_trans (μ.prob_mono ?_) ((finite_union μ univ Q (fun c _ => he c)).trans ?_)
  · intro a ha
    unfold FlatBound at ha
    push Not at ha
    obtain ⟨P,hp,h⟩ := ha
    obtain ⟨c,hc,hh⟩ := dominates hp
    exact ⟨c,mem_univ _,hc,h.trans_le (ρ.prob_mono (fun _ hx => hh _ hx))⟩
  rw [card_univ,system_count,Nat.cast_pow,mul_one_div,flatRisk]

end Juntas.Decoding
