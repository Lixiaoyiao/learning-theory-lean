import Juntas.RandomColumns

/-! High moments with a shared sample. The event from the past need
not specify the actual values of the exposed columns. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

variable {N G Y X : Type} [DecidableEq N] [Fintype N] [AddCommGroup G]
  [Fintype G] [Fintype X] [Fintype Y] [AddCommGroup Y]

def Exposed (U : Finset N) (P : (N → G) → Prop) :=
  ∀ A D, (∀ i ∈ U, D i = 0) → (P (A+D) ↔ P A)

omit [Fintype N] [Fintype G] in
theorem exposed_join {U V : Finset N} {P R : (N → G) → Prop}
    (hp : Exposed U P) (hr : Exposed V R) :
    Exposed (U ∪ V) (fun x => P x ∧ R x) :=
  fun A D h => and_congr (hp A D fun _ hi => h _ (mem_union_left _ hi))
    (hr A D fun _ hi => h _ (mem_union_right _ hi))

theorem uniform_fresh {U : Finset N} {P : (N → G) → Prop} (hp : Exposed U P)
    (B : (N → G) → Y)
    (h : ∀ y, ∃ D, (∀ i ∈ U, D i = 0) ∧ ∀ A, B (A+D) = B A + y)
    (R : Y → Prop) :
    (Law.uniform _).prob (fun A => P A ∧ R (B A)) =
      (Law.uniform _).prob P * (Law.uniform _).prob R := by
  let f (A : N → G) (y : Y) := if P A ∧ R (B A + y) then (1:ℝ) else 0
  have he (y) : avg (fun A => f A y) = (Law.uniform _).prob (fun A => P A ∧ R (B A)) := by
    obtain ⟨D,hd,he⟩ := h y
    rw [Law.prob_uniform,mass]
    apply avg_equiv (Equiv.addRight D)
    intro A
    by_cases hA : P A <;> by_cases hy : R (B A + y) <;>
      simp [f,he,hp _ _ hd,hA,hy]
  have hr (A : N → G) : avg (f A) =
      (if P A then 1 else 0) * (Law.uniform _).prob R := by
    by_cases ha : P A
    · rw [if_pos ha,one_mul,Law.prob_uniform,mass]
      apply avg_equiv (Equiv.addLeft (B A))
      exact fun y => by simp [f,ha]
    simp [f,ha,avg_const]
  have ha := avg_comm f
  simp_rw [he,hr] at ha
  rw [avg_const,avg_mul_right] at ha
  rw [← ha,Law.prob_uniform P]
  rfl

variable (μ : Law (N → G)) (ρ : Law X) (region : X → Finset N)
  (hits : (N → G) → X → Prop)

omit [AddCommGroup G] in
theorem joint_step (P : (N → G) → Prop) (t : ℕ) :
    μ.mean (fun A => if P A then (ρ.prob (hits A))^(t+1) else 0) =
    ρ.mean (fun x => μ.mean (fun A => if P A ∧ hits A x then
      (ρ.prob (hits A))^t else 0)) := by
  rw [← Law.mean_comm μ ρ
    (fun A x => if P A ∧ hits A x then (ρ.prob (hits A))^t else 0)]
  apply congrArg μ.mean
  funext A
  by_cases hp : P A
  · rw [if_pos hp,pow_succ]
    conv_lhs => rhs; rw [Law.prob]
    rw [← Law.mean_smul]
    apply congrArg ρ.mean
    funext x
    by_cases hx : hits A x <;> simp [hp,hx]
  simp [hp]

theorem high_moment {k m : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (size : ∀ x, (region x).card ≤ k)
    (locality : ∀ x, Exposed (region x) (fun A => hits A x))
    (step : ∀ U : Finset N, U.card ≤ m → ∀ P : (N → G) → Prop, Exposed U P →
      ρ.mean (fun x => μ.prob (fun A => P A ∧ hits A x)) ≤ μ.prob P * d)
    (t : ℕ) {U : Finset N} {P : (N → G) → Prop}
    (hu : U.card+t*k ≤ m) (hp : Exposed U P) :
    μ.mean (fun A => if P A then (ρ.prob (hits A))^t else 0) ≤ μ.prob P*d^t := by
  induction t generalizing U P with
  | zero => simp [Law.prob]
  | succ t ih =>
    rw [joint_step]
    have he (x : X) := ih (U := U ∪ region x) (by
      rw [Nat.succ_mul] at hu
      have := card_union_le U (region x)
      have := size x
      omega) (exposed_join hp (locality x))
    refine le_trans (le_of_eq ?_) ((ρ.mean_mono he).trans ?_)
    · apply congrArg ρ.mean
      funext x
      apply congrArg μ.mean
      funext A
      by_cases h : P A ∧ hits A x <;> simp [h]
    rw [Law.mean_mul,pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (step U (by omega) P hp) (by positivity)

end Juntas.Decoding
