import Juntas.PilotOracle
import Juntas.StreamTest

/-! The preliminary time distribution is sampled by a conditional
expectation over one planted challenge and the actual training path. -/
noncomputable section
namespace Juntas.Clock.Stream
variable {X H R Ω : Type} [Fintype X] [Fintype R] [Fintype Ω] {B : ℕ}
    (A : Stream X H R Ω)

def timing (μ : Law (Example X)) (f : ℕ → ℝ) :=
  (A.seed.prodLaw (A.coins.iid 400)).mean fun w =>
    (μ.iid 400).mean fun y =>
      Online.expect μ (A.train w.1) (fun p => f (A.total p y w.2))

omit [Fintype X] in
theorem cost (h : A.Fits B) (x : Fin B → Example X) (y : Fin 400 → Example X)
    (w : Toss R Ω) :
    A.total ((A.train w.1).run (A.feed x)) y w.2 ≤ B := by
  let z : Runs (Example X) B := Fin.append y x ∘ Fin.cast (Nat.add_comm B 400)
  have hh : front B z = Fin.append y x := by
    funext i
    simp only [front,z,Function.comp_apply,Fin.cast_cast,Fin.cast_refl,id_eq]
  have he : first z = y := by rw [first_front,hh]; funext i; simp
  have hl : later z = x := by rw [later_front,hh]; funext i; simp
  have ht := h (z,w)
  change A.total ((A.train w.1).run (A.feed (later z))) (first z) w.2 ≤ B at ht
  rwa [he,hl] at ht

theorem timing_eq (h : A.Fits B) (μ : Law (Example X)) (f : ℕ → ℝ) :
    ((μ.iid (B+400)).prodLaw (A.seed.prodLaw (A.coins.iid 400))).mean
      (fun z => f (A.time z)) = A.timing μ f := by
  rw [Law.mean_prod_comm,timing]
  apply congrArg (Law.mean _)
  funext w
  let g := fun (y : Fin 400 → Example X) (x : Fin B → Example X) =>
    f (A.total ((A.train w.1).run (A.feed x)) y w.2)
  refine (mean_partition μ B g).trans ?_
  rw [Law.mean_comm]
  apply congrArg (Law.mean _)
  funext y
  refine Online.match_padded (A.train w.1) μ (fun p => f (A.total p y w.2))
    (A.feed (B := B)) ?_ ?_
  · intro z i
    rw [feed,dif_pos i.isLt]
  exact fun x => (Nat.le_add_right _ _).trans (A.cost h x y w)

variable {I : Type} [Fintype I] (π : Law I) (μ : I → Law (Example X))

def oneRun (f : ℕ → ℝ) := π.mean fun i => A.timing (μ i) f

theorem oneRun_eq (h : A.Fits B) (f : ℕ → ℝ) :
    ((A.timed h).records π μ).mean (fun z => f ((A.timed h).time z)) =
      A.oneRun π μ f := by
  unfold Timed.records Timed.clean oneRun
  rw [Law.mean_prodLaw,Law.mean_bind]
  apply congrArg π.mean
  funext i
  rw [← A.timing_eq h,Law.mean_prodLaw]
  rfl

def capped (t : ℕ) (z : Runs (Example X) t) :=
  (A.seed.prodLaw (A.coins.iid 400)).mean (A.limited t z)

omit [Fintype X] in
theorem capped_test (t : ℕ) : Test (A.capped t) :=
  fun z => Law.test_mean _ (A.limited_valid t z)

end Juntas.Clock.Stream
