import Juntas.Pilot
import Juntas.ValidateSharp

/-! A time cutoff is tested on complete runs: training, fresh
validation and all the evaluator's coins. The bound B is a proof
parameter. A stopped run is a test on the first t+400 examples,
so a learner that stops early need not read the larger tape.
The score can be a randomized acceptance probability. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Clock

abbrev Runs (Y : Type) (t : ℕ) := Fin (t+400) → Y

structure Timed (Y : Type) (B : ℕ) where
  R : Type
  [finite : Fintype R]
  coins : Law R
  time : (Runs Y B × R) → ℕ
  full : (Runs Y B × R) → ℝ
  valid : Test full
  cost : ∀ z, time z ≤ B
  halted : ∀ t, Runs Y t → R → ℝ
  bounded : ∀ t z, Test (halted t z)
  stopRule : ∀ (t) (h : t ≤ B) (z : Runs Y B) (r : R),
    halted t (z ∘ Fin.castLE (Nat.add_le_add_right h 400)) r =
      if time (z,r) ≤ t then full (z,r) else 0

attribute [instance] Timed.finite

namespace Timed
variable {X Y : Type} [Fintype X] [Fintype Y] {B : ℕ}
    (V : Timed Y B)
    (p : Law X) (μ : X → Law Y)

def test (t : ℕ) (z : Runs Y t) := V.coins.mean (V.halted t z)

def score (z : Runs Y B) := V.coins.mean (fun r => V.full (z,r))

omit [Fintype Y] in
theorem test_valid (t : ℕ) : Test (V.test t) :=
  fun z => V.coins.test_mean (V.bounded t z)

def clean (p : Law X) (μ : X → Law Y) (t : ℕ) :=
  p.bind fun x => (μ x).iid (t+400)

def records := (clean p μ B).prodLaw V.coins

theorem prefix_iid (q : Law Y) {a b : ℕ} (h : a ≤ b) :
    (q.iid b).map (fun z => z ∘ Fin.castLE h) = q.iid a := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  apply Law.ext_mean
  intro f
  rw [Law.mean_map,Law.iid_append,Law.mean_map,Law.mean_prodLaw]
  apply congrArg (q.iid a).mean
  funext z
  refine Eq.trans ?_ ((q.iid j).mean_const (f z))
  apply congrArg (q.iid j).mean
  funext y
  apply congrArg f
  funext i
  change Fin.append z y (Fin.castAdd j i) = _
  simp

theorem prefix_clean {t : ℕ} (h : t ≤ B) :
    (clean p μ B).map (fun z => z ∘ Fin.castLE (Nat.add_le_add_right h 400)) =
      clean p μ t := by
  rw [clean,clean,Law.map_bind]
  simp_rw [prefix_iid]

theorem mean_score (ν : Law (Runs Y B)) :
    ν.mean V.score = (ν.prodLaw V.coins).mean V.full := (ν.mean_prodLaw _ _).symm

theorem stop_clean {t : ℕ} (h : t ≤ B) :
    (clean p μ t).mean (V.test t) = (V.records p μ).mean (stop V.time t V.full) := by
  rw [← prefix_clean p μ h,Law.mean_map,records,Law.mean_prodLaw]
  apply congrArg (clean p μ B).mean
  funext z
  exact congrArg V.coins.mean (funext (V.stopRule t h z))

theorem stop_null (ν : Law Y) {t : ℕ} (h : t ≤ B) :
    (ν.iid (t+400)).mean (V.test t) ≤ (ν.iid (B+400)).mean V.score := by
  rw [← prefix_iid ν (Nat.add_le_add_right h 400),Law.mean_map]
  apply Law.mean_mono
  intro z
  apply Law.mean_mono
  intro r
  rw [V.stopRule t h]
  split
  · exact le_rfl
  exact (V.valid _).1

theorem good_average {t : ℕ} (ht : t ≤ B)
    (hh : 19/20 ≤ covered (V.records p μ) V.time t) (ν : Law Y)
    (h : 3/5 ≤ (clean p μ B).mean V.score - (ν.iid (B+400)).mean V.score) :
    11/20 ≤ (clean p μ t).mean (V.test t) - (ν.iid (t+400)).mean (V.test t) := by
  rw [V.mean_score] at h
  rw [V.stop_clean p μ ht]
  have he := (stopped (V.records p μ) V.time V.valid t).1
  unfold records at *
  linarith only [h,hh,he,V.stop_null ν ht]

end Timed
end Juntas.Clock
