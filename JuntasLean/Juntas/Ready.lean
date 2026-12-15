import Juntas.AutoCutoff
import Juntas.One
import Juntas.Two

/-! Uniform instantiation at the three source schedules. The fixed
clock version and the pilot-driven version share the same precomputed
transport, and are uniform over every shorter time cap. -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace Juntas.LWE
open Gaussian Clock

structure Ready (d n N k r B : ℕ) (U : ℝ) : Prop where
  large : 6 ≤ d
  active : 0 < k
  legal : k ≤ N
  narrow : k ≤ d
  width : 1 ≤ U
  target : 9*qBits d*(k+1) ≤ r
  fits : 9*qBits d*(N+1) ≤ n
  caps : ∀ m ≤ B, SafeCap d N k m U

variable {d n N k r B : ℕ} {U : ℝ}

theorem Ready.support (h : Ready d n N k r B U) : NeZero (N.choose k) :=
  ⟨Nat.choose_ne_zero h.legal⟩

theorem Ready.device (h : Ready d n N k r B U) : Nonempty (Device d n k N) :=
  device_exists h.large h.narrow h.fits

theorem Ready.fixed [NeZero (N.choose k)] (h : Ready d n N k r B U) (V : Device d n k N)
    {m : ℕ} (hm : m ≤ B) {Ω X : Type} [Fintype Ω] [Fintype X]
    (ν : Law Ω) (eval : X → Cube (Fin n) → Ω → Bool) (A : Learner (Cube (Fin n)) X m)
    (hs : ∀ f : Cube (Fin n) → Bool, IsJunta f r →
      2/3-1/20 ≤ success ν eval A (labeled f) (1/4)) :
    Distinguishes d (modulus d) (wrap (zero_lt_one.trans_le h.width) (modulus d))
      (99/100) (V.decision ν eval A (repetitions d m)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.caps m hm
  obtain ⟨hD,hP⟩ := V.effective_13 ν eval A (by have := h.large; omega) h.active
    h.narrow h.target (repetitions_positive (by have := h.large; omega : 0 < d) m)
    h.width hs (h₁.trans (by norm_num)) h₂
  exact ⟨hD,fun s => ((le_of_eq (by norm_num : (99:ℝ)/100=1-1/100)).trans
    (sub_le_sub_left h₃ 1)).trans (hP s)⟩

theorem Ready.pilot [NeZero (N.choose k)] (h : Ready d n N k r B U) (V : Device d n k N)
    (P : Timed (Device.Point n) B) {Ω X : Type} [Fintype Ω] [Fintype X]
    (ν : Law Ω) (eval : X → Cube (Fin n) → Ω → Bool) (A : Learner (Cube (Fin n)) X B)
    (hp : P.score = validator ν eval A 400)
    (hs : ∀ f : Cube (Fin n) → Bool, IsJunta f r →
      2/3-1/20 ≤ success ν eval A (labeled f) (1/4)) :
    Distinguishes d (modulus d) (wrap (zero_lt_one.trans_le h.width) (modulus d))
      (95/100) (V.pilotTest P) := by
  letI : Nonempty (Weight (Fin N) k) := weight_inhabited
    (by rw [Fintype.card_fin]; exact h.legal)
  exact V.pilot_gap P h.large h.active h.narrow h.width h.caps
    (V.validation_condition P ν eval A hp h.target hs)

section Limits
variable {a c ε : ℝ} {L j v R T : ℕ → ℕ}

theorem ready_eventually (hc : 1 ≤ c) (hN : Subexp L) (hT : Subexp T)
    (he : Entropy L j)
    (hk : ∀ᶠ d in atTop, 1 ≤ j d ∧ j d ≤ L d ∧ j d ≤ d)
    (hn : ∀ᶠ d in atTop, 9*qBits d*(L d+1) ≤ v d ∧ 9*qBits d*(j d+1) ≤ R d) :
    ∀ᶠ d in atTop, Ready d (v d) (L d) (j d) (R d) (T d) (c^2*d) := by
  have hs := Subexp.index.mono (hk.mono fun _ h => h.2.2)
  filter_upwards [eventually_ge_atTop 6,hk,hn,caps_eventually hc hN hT hs he]
    with d hd h₁ h₂ h₃
  have hu : 1 ≤ c^2*d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc)
    (by exact_mod_cast (by omega : 1 ≤ d))
  exact ⟨hd,h₁.1,h₁.2.1,h₁.2.2,hu,h₂.2,h₂.1,h₃⟩

theorem ready_log (hc : 1 ≤ c) (ht : Subexp T) :
    ∀ᶠ d in atTop, Ready d (logInput d) (logColumns d) (sparsity d)
      (logRelevance d) (T d) (c^2*d) := by
  have hn : Subexp logColumns :=
    logInput_small.mono ((eventually_ge_atTop 2).mono fun _ hd => (size_log hd).2.2)
  refine ready_eventually hc hn ht log_entropy ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with d hd
    exact ⟨by unfold sparsity; omega,(size_log hd).1,(sqrt_parameters (by omega : 1 ≤ d)).2.1⟩
  exact (eventually_ge_atTop 2).mono fun _ hd => ⟨le_rfl,(size_log hd).2.1⟩

theorem ready_tiny (hc : 1 ≤ c) (he : 0 < ε) (ht : Subexp T) :
    ∀ᶠ d in atTop, Ready d (Small.size ε d) (Small.columns ε d) (Small.chosen ε d)
      (Small.bound ε (Small.size ε d)) (T d) (c^2*d) := by
  refine ready_eventually (R := Small.bound ε ∘ Small.size ε) hc
    (Small.tiny_columns he) ht (Small.tiny_entropy ε) ?_ ?_
  · exact (Small.dimension_eventually ε).mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  exact (Small.fits_eventually he).mono fun d h => ⟨padding_lower (Small.original ε d),h⟩

open Pairing in
theorem ready_pairs (hc : 1 ≤ c) (ha : 0 < a) (ha' : a ≤ 1) (ht : Subexp T) :
    ∀ᶠ d in atTop, Ready d (coreSize a d) (columnsAt a d) (sparsityAt a d)
      (lengthAt a d) (T d) (c^2*d) :=
  ready_eventually hc (small_columns ha ha') ht (Pairing.entropy ha ha')
    ((large_eventually ha ha').mono fun _ h => h.sparsity)
    ((large_eventually ha ha').mono fun _ h => ⟨le_rfl,h.positions⟩)

end Limits
end Juntas.LWE
