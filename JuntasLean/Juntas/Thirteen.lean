import Juntas.Dimensions
import Juntas.ToSparse
import Juntas.Amplification

/-! Quantitative form of Theorem 13. The three small-error conditions
are discharged asymptotically in the companion module. -/
noncomputable section
open Finset
namespace Juntas.LWE
open Gaussian
variable {d k N r m t : ℕ} {α X Ω : Type} [Fintype α] [DecidableEq α]
  [Fintype X] [Fintype Ω] {U : ℝ}

def tableLoss (d k m : ℕ) :=
  inputLoss m k (truncRadius d) (finitePrecision d) ((d:ℝ)^14)

def middleLoss (d N k m : ℕ) :=
  matrixGap d N (modulus d) k (costRows m) ((d:ℝ)^14)

def outputLoss (d N m t : ℕ) (U : ℝ) :=
  totalLoss d (modulus d) N (costRows m) t U

theorem reduction_13 (hd : 6 ≤ d) (hk : 1 ≤ k) (hkN : k ≤ N) (hkd : k ≤ d)
    (ht : 0 < t) (hU : 1 ≤ U)
    (hsize : 9*qBits d*(N+1) ≤ Fintype.card α) (hr : 9*qBits d*(k+1) ≤ r)
    (h₁ : tableLoss d k m ≤ 1/10) (h₂ : middleLoss d N k m ≤ 1/10)
    (h₃ : outputLoss d N m t U ≤ 2/3)
    (ν : Law Ω) (eval : X → Cube α → Ω → Bool) (A : Learner (Cube α) X m)
    (hs : ∀ f : Cube α → Bool, IsJunta f r → 2/3 - 1/20 ≤ success ν eval A (labeled f) (1/4)) :
    ∃ D, Distinguishes d (modulus d)
      (wrap (lt_of_lt_of_le zero_lt_one hU) (modulus d)) (1/3) D := by
  have hd' : 2 ≤ d := by omega
  have hV : 1 ≤ (d:ℝ)^14 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have hP : 0 < finitePrecision d := by unfold finitePrecision; positivity
  have hM := size_parameters hd'
  haveI : Nonempty (Weight (Fin N) k) := weight_inhabited (by simpa using hkN)
  obtain ⟨g,hg,hgap⟩ := learner_advantage (J := Fin N) (sigma_pos hd') hM ν eval A
    hV hP (bit_length d) (by simpa using hsize) (error_size hd hkd) hr hs h₁
  refine d_cubed_gap (lt_of_lt_of_le zero_lt_one hU) hM hd' hk hg hU ?_ ht hgap ?_ ?_
  · unfold costRows; positivity
  · rw [Fintype.card_fin]; exact h₂
  rw [Fintype.card_fin]; exact h₃

end Juntas.LWE
