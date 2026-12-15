import Juntas.Ready

/-! A concrete interface to the core reader. It has to work for
*all* input laws, including ones not obtained from any junta.
The same adapter is used in both distinguishing experiments. -/
noncomputable section
open Filter
open scoped Classical Topology
namespace Juntas.Pairing
open LWE

structure PairMachine (n M : ℕ) where
  X : Type
  Ω : Type
  [outputs : Fintype X]
  [coins : Fintype Ω]
  ν : Law Ω
  eval : X → Cube (Fin n) → Ω → Bool
  run : Tape (Fin n) M → Law X

attribute [instance] PairMachine.outputs PairMachine.coins

variable {n a M t : ℕ} {ρ : ℝ} {mode : Mode}

structure Reader (mode : Mode) (ρ : ℝ) (n a t M : ℕ) where
  e : Fin a ⊕ Fin (n-a) ≃ Fin n
  h₀ : 0 ≤ ρ
  h₁ : ρ ≤ 1
  cost : Fintype.card (Fin a) * ρ ≤ 1
  K : (Fin (tapeLength t M) → Example (Cube (Fin a))) → Law (Tape (Fin n) M)
  reads : ∀ μ : Law (Example (Cube (Fin a))), (μ.iid (tapeLength t M)).bind K = generated e h₀ h₁ cost mode t M μ

theorem reader_exists (mode : Mode) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (hm : a ≤ n) (hp : a*ρ ≤ 1) (t M : ℕ) :
    Nonempty (Reader mode ρ n a t M) := by
  let e : Fin a ⊕ Fin (n-a) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  have he : Fintype.card (Fin a) * ρ ≤ 1 := by simpa only [Fintype.card_fin] using hp
  obtain ⟨K,hK⟩ := generated_reads e h₀ h₁ he mode t M
  exact ⟨⟨e,h₀,h₁,he,K,hK⟩⟩

def PairMachine.learns (A : PairMachine n M) (mode : Mode) (ρ : ℝ) (P : PAC.Concept n) :=
  ∃ (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1), ∀ f, P f → 2/3 ≤ succeeds h₀ h₁ mode A.ν A.eval A.run f

namespace Reader
variable (W : Reader mode ρ n a t M) (A : PairMachine n M)

def training : Learner (Cube (Fin a)) A.X (tapeLength t M) := fun z => (W.K z).bind A.run
def prediction (x : A.X) (y : Cube (Fin a)) (z : Cube (Fin (n-a)) × A.Ω) :=
  A.eval x (combine W.e (y,z.1)) z.2
def toss := (Law.uniform (Cube (Fin (n-a)))).prodLaw A.ν

theorem transfers {r : ℕ} {P : PAC.Concept n} (hloss : M*(3/4:ℝ)^t ≤ 1/20)
    (hP : PAC.junta n r ≤ P) (hl : A.learns mode ρ P)
    (f : Cube (Fin a) → Bool) (hf : IsJunta f r) :
    2/3-1/20 ≤ success (toss (a := a) A) (W.prediction A) (W.training A) (labeled f) (1/4) := by
  obtain ⟨_,_,hh⟩ := hl
  have hu : 2/3 ≤ succeeds W.h₀ W.h₁ mode A.ν A.eval A.run (expand W.e f) :=
    hh _ (hP _ (padded_junta W.e hf))
  have he := ((padded_error W.e W.h₀ W.h₁ W.cost mode t M f).bind A.run).event
    (fun x => risk (labeled (expand W.e f)) A.ν (A.eval x) ≤ 1/4)
  unfold success training
  rw [← Law.bind_assoc,W.reads]
  unfold prediction toss
  simp_rw [expanded_risk]
  unfold succeeds at hu
  linarith only [hu,(abs_le.mp he).1,hloss]

variable {d N k : ℕ} [NeZero (N.choose k)] {U : ℝ} {r : ℕ}

def distinguish (V : Device d a k N) :=
  V.decision (toss (a := a) A) (W.prediction A) (W.training A) (repetitions d (tapeLength t M))

theorem separates (V : Device d a k N)
    (hd : Ready d a N k r (tapeLength t M) U)
    {P : PAC.Concept n} (hloss : M*(3/4:ℝ)^t ≤ 1/20)
    (hP : PAC.junta n r ≤ P) (hl : A.learns mode ρ P) :
    Distinguishes d (modulus d) (Gaussian.wrap (zero_lt_one.trans_le hd.width) (modulus d))
      (99/100) (W.distinguish A V) :=
  hd.fixed V le_rfl _ _ _ (W.transfers A hloss hP hl)

end Reader
end Juntas.Pairing
