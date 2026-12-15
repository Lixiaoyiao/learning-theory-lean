import Juntas.Online
import Juntas.Ahead

/-! Streaming training and 400 fresh, independently randomized
predictions. Timing is measured in oracle steps. The finite bound
is used in the analysis only. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Clock

structure Stream (X H R Ω : Type) [Fintype R] [Fintype Ω] where
  seed : Law R
  train : R → Online (Example X) H
  coins : Law Ω
  eval : H → X → Ω → Bool
  charge : H → X → Ω → ℕ
  blank : X

namespace Stream
variable {X H R Ω : Type} [Fintype R] [Fintype Ω] {B : ℕ}
    (A : Stream X H R Ω)

def feed (x : Fin B → Example X) (i : ℕ) :=
  if h : i < B then x ⟨i,h⟩ else (A.blank,false)

def predict (h : H) (y : Fin 400 → Example X) (c : Fin 400 → Ω) :=
  empirical (loss (A.eval h)) (fun i => (y i,c i)) < 3/8

def total (p : ℕ × H) (y : Fin 400 → Example X) (c : Fin 400 → Ω) :=
  p.1 + ∑ i, A.charge p.2 (y i).1 (c i)

def answer (h : H) (y : Fin 400 → Example X) (c : Fin 400 → Ω) : ℝ :=
  if A.predict h y c then 1 else 0

theorem answer_test (h : H) (y : Fin 400 → Example X) : Test (A.answer h y) :=
  fun _ => by unfold answer; split <;> norm_num

abbrev Toss (R Ω : Type) := R × (Fin 400 → Ω)

def play (z : Runs (Example X) B) (r : R) := (A.train r).run (A.feed (later z))

def time (v : Runs (Example X) B × Toss R Ω) :=
  A.total (A.play v.1 v.2.1) (first v.1) v.2.2

def payoff (v : Runs (Example X) B × Toss R Ω) :=
  A.answer (A.play v.1 v.2.1).2 (first v.1) v.2.2

def limited (t : ℕ) (z : Runs (Example X) t) (r : Toss R Ω) : ℝ :=
  match Online.stopAt t (A.train r.1) (later z) with
  | none => 0
  | some p =>
      if A.total p (first z) r.2 ≤ t then A.answer p.2 (first z) r.2 else 0

theorem limited_valid (t : ℕ) (z : Runs (Example X) t) : Test (A.limited t z) := by
  intro r
  unfold limited
  split
  · norm_num
  split
  · exact A.answer_test _ _ _
  norm_num

theorem prefix_run (t : ℕ) (h : t ≤ B) (z : Runs (Example X) B) (r : Toss R Ω) :
    A.limited t (z ∘ Fin.castLE (Nat.add_le_add_right h 400)) r =
      if A.time (z,r) ≤ t then A.payoff (z,r) else 0 := by
  have he : ∀ i : Fin t, later (z ∘ Fin.castLE (Nat.add_le_add_right h 400)) i =
      A.feed (later z) i.val := by
    intro i
    rw [feed,dif_pos (i.isLt.trans_le h)]
    rfl
  unfold limited
  rw [Online.prefix_run _ _ _ _ he,pre_first h]
  change (match (if (A.play z r.1).1 ≤ t then some (A.play z r.1) else none) with
    | none => 0
    | some p => if A.total p (first z) r.2 ≤ t then A.answer p.2 (first z) r.2 else 0) = _
  by_cases hn : (A.play z r.1).1 ≤ t
  · rw [if_pos hn]; rfl
  rw [if_neg hn]
  have hh : ¬ A.time (z,r) ≤ t := fun hu =>
    hn ((Nat.le_add_right _ _).trans hu)
  rw [if_neg hh]

def Fits (B : ℕ) := ∀ w : Runs (Example X) B × Toss R Ω, A.time w ≤ B

def timed (h : A.Fits B) : Timed (Example X) B where
  R := Toss R Ω
  coins := A.seed.prodLaw (A.coins.iid 400)
  time := A.time
  full := A.payoff
  valid z := A.answer_test (A.play z.1 z.2.1).2 (first z.1) z.2.2
  cost := h
  halted := A.limited
  bounded := A.limited_valid
  stopRule := A.prefix_run

end Stream
end Juntas.Clock
