import Juntas.Timing
import Juntas.MaxPilot

/-! A reduction with no advice about a runtime bound. The table,
program, dimension and public parameters are the only inputs.
The proof can quantify over an arbitrary bound B. -/
noncomputable section
namespace Juntas.LWE
open Clock Gaussian

variable {d n k N r B : ℕ} {U : ℝ} [NeZero (N.choose k)]
    {H R Ω : Type} [Fintype H] [Fintype R] [Fintype Ω]
    (V : Device d n k N)
    (A : Clock.Stream (Cube (Fin n)) H R Ω)

namespace Device

def perTime (t : ℕ) :=
  finish k (V.test_post (A.capped_test t))

def auto (z : SourceLength d → Row (Fin d) (modulus d)) :=
  sampleMax (A.oneRun (Sampling.drawSupport N k (d^2)) V.onSupport) 100
    (fun t => V.perTime A t z)

omit [Fintype H] in
theorem pilot_eq (h : A.Fits B) : V.pilotTest (A.timed h) = V.auto A := by
  funext z
  exact sampleMax_law _ _ (A.oneRun_eq _ _ h) 100 (fun t => V.perTime A t z)

end Device

theorem Ready.auto (h : Ready d n N k r B U) (hf : A.Fits B)
    (hs : ∀ f : Cube (Fin n) → Bool, IsJunta f r →
      2/3-1/20 ≤ success A.coins A.eval (A.routine B) (labeled f) (1/4)) :
    Distinguishes d (modulus d) (wrap (zero_lt_one.trans_le h.width) (modulus d))
      (95/100) (V.auto A) := by
  rw [← V.pilot_eq A hf]
  exact h.streaming V A hf hs

end Juntas.LWE
