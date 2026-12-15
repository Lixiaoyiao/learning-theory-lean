import Juntas.Rejection
import Juntas.Condition

/-! Bounded rejection with a perturbed proposal, for sampling the
conditioning events in the LPN reduction. -/
noncomputable section
open scoped Classical
namespace Juntas.Sampling
variable {X : Type} [Fintype X] {μ ν : Law X} {ε : ℝ}

def keep (P : X → Prop) (x : X) : ℝ := if P x then 1 else 0
omit [Fintype X] in
theorem keep_test (P : X → Prop) : Test (keep P) :=
  fun _ => by unfold keep; split <;> norm_num

def conditioned (μ : Law X) (P : X → Prop) (base : X) (t : ℕ) :=
  tries μ (keep P) (keep_test P) (Law.point base) t

theorem tries_near {a : X → ℝ} (ha : Test a) (base : Law X)
    (h : Close ε μ ν) (t : ℕ) :
    Close (t*ε) (tries μ a ha base t) (tries ν a ha base t) := by
  induction t with
  | zero => exact Close.refl _ (by simp)
  | succ t ih =>
    rw [tries,tries,Nat.cast_succ,add_mul,one_mul,add_comm]
    apply h.bind_both
    intro x
    apply Close.under
    intro b
    cases b
    · exact ih
    have he : 0 ≤ ε := (abs_nonneg _).trans (h _ (fun _ => ⟨le_rfl,zero_le_one⟩))
    exact Close.refl _ (by positivity)

theorem conditioned_close (h : Close ε μ ν) (P : X → Prop) (hp : 0 < μ.prob P)
    (base : X) {s : ℕ} (hs : (1-μ.prob P)^s ≤ 1/2) (j : ℕ) :
    Close (1/(2:ℝ)^j + ↑(s*j)*ε) (μ.condition P hp) (conditioned ν P base (s*j)) := by
  have he (x : X) : μ.w x * keep P x = μ.prob P * (μ.condition P hp).w x := by
    by_cases hx : P x
    · simp only [keep,Law.condition,if_pos hx]
      field_simp
    simp [keep,Law.condition,hx]
  refine Close.trans (ν := conditioned μ P base (s*j)) ?_ (tries_near _ _ h _)
  apply (tries_close _ _ (μ.prob_le_one _) he (s*j)).symm.weaken
  rw [pow_mul]
  simpa only [div_pow,one_pow] using
    pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr (μ.prob_le_one P)) s) hs j

end Juntas.Sampling
