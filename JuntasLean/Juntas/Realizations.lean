import Juntas.RunningTime

/-! Conditional computational consequences.

An implementation model relates a *single family* of behaviors to
a worst-case clock. The family may have a different input type at
each dimension. This is an interface to, not a definition of, a
specific machine model. In particular no efficiency is inferred from
an arbitrary function on a finite type. The only closure used here
is weakening of an eventual upper bound, which is proved below. -/
noncomputable section
open Filter
namespace Juntas.Resource

structure Model (X : ℕ → Type) where
  runs : (∀ i, X i) → (ℕ → ℕ) → Prop

namespace Model
variable {X : ℕ → Type} (C : Model X) (f : ∀ i, X i)

def Within (bound : ℕ → ℕ) : Prop :=
  ∃ T, C.runs f T ∧ ∀ᶠ n in atTop, T n ≤ bound n

def PolynomialIn (size : ℕ → ℕ) : Prop :=
  ∃ p : ℕ, C.Within f (fun n => size n ^ p)

def Repeated (count size : ℕ → ℕ) : Prop :=
  ∃ p : ℕ, C.Within f (fun n => count n * size n ^ p)

def BelowScale (scale : ℕ → ℝ) : Prop :=
  ∃ T, C.runs f T ∧ Fast scale T

variable {C f} {B B' : ℕ → ℕ} {s : ℕ → ℝ}

theorem Within.mono (h : C.Within f B) (hb : ∀ᶠ i in atTop, B i ≤ B' i) :
    C.Within f B' := by
  obtain ⟨T,ht,hT⟩ := h
  exact ⟨T,ht,(hT.and hb).mono fun _ hh => hh.1.trans hh.2⟩

theorem Within.fast (h : C.Within f B) (hb : Fast s B) : C.BelowScale f s := by
  obtain ⟨T,ht,hT⟩ := h
  exact ⟨T,ht,hb.mono hT⟩

theorem PolynomialIn.fast (h : C.PolynomialIn f B)
    (hb : ∀ p : ℕ, Fast s (fun i => B i ^ p)) : C.BelowScale f s := by
  obtain ⟨p,hp⟩ := h
  exact hp.fast (hb p)

theorem PolynomialIn.cap (h : C.PolynomialIn f B)
    (hb : ∀ p : ℕ, ∀ᶠ i in atTop, B i ^ p ≤ B' i) : C.Within f B' := by
  obtain ⟨p,hp⟩ := h
  exact hp.mono (hb p)

end Model
end Juntas.Resource
