import Juntas.Observation
import Juntas.Reads

/-! Converting capped rejection and consecutive transitions into
bounded readers of a single independent tape. -/
noncomputable section
open scoped Classical
namespace Juntas.Reads
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {n t : ℕ}

theorem mix (ν : Law Y) (K : Y → Law X → Law Z) (h : ∀ y, Reads n (K y)) :
    Reads n (fun μ => ν.bind fun y => K y μ) := by
  simpa only [zero_add] using (free X 0 ν).bind h

theorem reject (a : X → ℝ) (ha : Test a) (base : Law X) (t : ℕ) :
    Reads t (fun μ => tries μ a ha base t) := by
  induction t with
  | zero => exact free X 0 base
  | succ t ih =>
    conv => lhs; rw [add_comm]
    simp only [tries]
    refine (sample X).bind (Q := fun z μ =>
      (coin (a z) (ha z).1 (ha z).2).bind
        (fun b => if b then Law.point z else tries μ a ha base t)) ?_
    intro z
    refine mix (coin (a z) (ha z).1 (ha z).2) (fun (b : Bool) μ => if b then Law.point z else tries μ a ha base t) ?_
    rintro (_|_)
    · exact ih
    exact free X _ _

variable {K : Law X → Y → Law Y} {P : Law X → Law Y}
    (hp : Reads n P) (hk : ∀ y, Reads t (fun μ => K μ y))

include hp hk in
theorem joint :
    Reads (n+t) (fun μ => jointStep (K μ) (P μ)) :=
  hp.bind (Q := fun y μ => (K μ y).map (fun z => (y,z)))
    (fun y => (hk y).map _)

include hp hk in
set_option maxHeartbeats 180000 in
theorem path (M : ℕ) :
    Reads (n+M*t) (fun μ => trajectory (K μ) 0 M (P μ)) := by
  induction M generalizing n P with
  | zero => simp only [trajectory]; exact free X _ _
  | succ M ih =>
    have hu : n+(M+1)*t = (n+t)+(0+M*t) := by ring
    let C (p : Y × Y) (z : Fin M → Y × Y) : Fin (M+1) → Y × Y := Fin.cons p z
    let R (p : Y × Y) (μ : Law X) : Law (Fin (M+1) → Y × Y) :=
      (trajectory (K μ) 0 M (Law.point p.2)).map (C p)
    have hh (p : Y × Y) : Reads (0+M*t) (R p) := by
      have ht := ih (n := 0) (P := fun _ => Law.point p.2) (free X 0 (Law.point p.2))
      exact ht.map (C p)
    have hb := (joint (K := K) (P := P) hp hk).bind (Q := R) hh
    rw [hu]
    simp only [trajectory,walk]
    exact hb

include hp hk in
theorem observations (M : ℕ) (mode : Mode) :
    Reads (n+M*(n+t)) (fun μ => observe mode (K μ) (P μ) M) := by
  cases mode with
  | pairs => exact ((joint (K := K) (P := P) hp hk).iid M).mono (Nat.le_add_left _ _)
  | path => exact (path (K := K) (P := P) hp hk M).mono (Nat.add_le_add le_rfl (Nat.mul_le_mul_left M (Nat.le_add_left _ _)))

end Juntas.Reads
