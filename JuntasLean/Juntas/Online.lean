import Juntas.TimedValidation

/-! An oracle computation can spend time between reads and stop
adaptively. A prefix simulator takes no maximum runtime as advice.
Reading one example consumes one step. -/
namespace Juntas.Clock

inductive Online (Y H : Type) where
  | done : H → Online Y H
  | tick : Online Y H → Online Y H
  | read : (Y → Online Y H) → Online Y H

namespace Online
variable {Y H : Type}

def inc (h : ℕ × H) := (h.1+1,h.2)

def run : Online Y H → (ℕ → Y) → ℕ × H
  | .done h, _ => (0,h)
  | .tick p, x => inc (run p x)
  | .read p, x => inc (run (p (x 0)) (fun i => x (i+1)))

def stopAt : (t : ℕ) → Online Y H → (Fin t → Y) → Option (ℕ × H)
  | _, .done h, _ => some (0,h)
  | 0, .tick _, _ => none
  | 0, .read _, _ => none
  | t+1, .tick p, x => (stopAt t p (fun i => x i.castSucc)).map inc
  | t+1, .read p, x => (stopAt t (p (x 0)) (fun i => x i.succ)).map inc

theorem prefix_run (p : Online Y H) (t : ℕ) (z : Fin t → Y)
    (x : ℕ → Y) (h : ∀ i, z i = x i.val) :
    stopAt t p z = if (p.run x).1 ≤ t then some (p.run x) else none := by
  induction t generalizing p x with
  | zero => cases p <;> simp [stopAt,run,inc]
  | succ t ih =>
    cases p with
    | done a => simp [stopAt,run]
    | tick p =>
      rw [stopAt,ih p _ x (fun i => h i.castSucc),run]
      simp only [inc,Nat.add_le_add_iff_right]
      split <;> rfl
    | read p =>
      rw [stopAt,h 0,ih _ _ (fun i => x (i+1)) (fun i => h i.succ),run]
      simp only [inc,Nat.add_le_add_iff_right,Fin.val_zero]
      split <;> rfl

/-- A fixed-size training routine is the special case reading
exactly t examples before returning an answer. -/
def batch : (t : ℕ) → ((Fin t → Y) → H) → Online Y H
  | 0, f => .done (f (fun i => Fin.elim0 i))
  | t+1, f => .read fun y => batch t (fun z => f (Fin.cons y z))

theorem batch_run (t : ℕ) (f : (Fin t → Y) → H) (x : ℕ → Y) :
    (batch t f).run x = (t,f fun i => x i.val) := by
  induction t generalizing x with
  | zero =>
    rw [batch,run]
    congr 2
    funext i
    exact Fin.elim0 i
  | succ t ih =>
    rw [batch,run,ih]
    have he : Fin.cons (x 0) (fun i : Fin t => x (i.val+1)) =
        (fun i : Fin (t+1) => x i.val) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    simp only [he,inc]

end Online
end Juntas.Clock
