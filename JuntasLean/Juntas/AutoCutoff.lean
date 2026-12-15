import Juntas.PilotMix
import Juntas.ClockCheck
import Juntas.FinishTest

/-! An unknown running time need not be used as advice. The pilot
is sampled once before any challenge, using the computed support
sampler. One and the same cutoff is used for every norm guess. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Device
open Clock Gaussian
variable {d n N k B : ℕ} [NeZero (N.choose k)]
    (V : Device d n k N) (P : Timed (Point n) B)

def stoppedTest (t : ℕ) :=
  finish k (V.test_post (P.test_valid t))

def preliminary :=
  (P.records (Sampling.drawSupport N k (d^2)) V.onSupport).iid 100

def pilotTest (z : SourceLength d → Row (Fin d) (modulus d)) :=
  (V.preliminary P).mean (fun a => V.stoppedTest P (cutoff P.time a) z)

theorem pilotTest_valid : Test (V.pilotTest P) :=
  fun z => Law.test_mean _ fun a => finish_valid (k := k) (V.test_post (P.test_valid (cutoff P.time a))) z

variable [Nonempty (Weight (Fin N) k)] {U : ℝ}

theorem stopped_gap (hd : 2 ≤ d) (hk : 0 < k) (hkd : k ≤ d)
    (hU : 1 ≤ U) (hs : ∀ m ≤ B, SafeCap d N k m U)
    (hg : 3/5 ≤ (V.pilotLaw B).mean P.score -
      ((Law.uniform _).iid (B+400)).mean P.score)
    {t : ℕ} (ht : t ≤ B)
    (hh : 19/20 ≤ covered (P.records (Law.uniform _) V.onSupport) P.time t) :
    Distinguishes d (modulus d) (wrap (zero_lt_one.trans_le hU) (modulus d))
      (99/100) (V.stoppedTest P t) := by
  have he := P.good_average (Law.uniform _) V.onSupport ht hh (Law.uniform _) hg
  have ha := V.test_advantage hd (P.test_valid t) he (hs t ht).1
  exact finish_gap (V.test_post (P.test_valid t)) hd hk hkd hU (hs t ht) ha

theorem pilot_gap (hd : 6 ≤ d) (hk : 0 < k) (hkd : k ≤ d)
    (hU : 1 ≤ U) (hs : ∀ m ≤ B, SafeCap d N k m U)
    (hg : 3/5 ≤ (V.pilotLaw B).mean P.score -
      ((Law.uniform _).iid (B+400)).mean P.score) :
    Distinguishes d (modulus d) (wrap (zero_lt_one.trans_le hU) (modulus d))
      (95/100) (V.pilotTest P) := by
  have hh : 100*(1/(2:ℝ)^(d^2)) ≤ 1/100 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact le_trans (by norm_num : (100:ℝ)*100 ≤ 2^14)
      (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  have ht := certified_pilot P _ _ V.onSupport (Sampling.draw_support N k (d^2)) hh
  refine ⟨V.pilotTest_valid P,fun s => ?_⟩
  refine shared_choice (V.preliminary P) _ _ (fun a => V.stoppedTest P (cutoff P.time a))
    (fun _ => finish_valid (k := k) (V.test_post (P.test_valid _))) ht ?_
  intro a ha
  exact (V.stopped_gap P (by omega) hk hkd hU hs hg (cutoff_le P.time P.cost a) ha).2 s

omit [NeZero (N.choose k)] in
theorem validation_condition {Ω X : Type} [Fintype Ω] [Fintype X] {r : ℕ}
    (ν : Law Ω) (eval : X → Cube (Fin n) → Ω → Bool)
    (A : Learner (Cube (Fin n)) X B) (hp : P.score = validator ν eval A 400)
    (hr : 9*qBits d*(k+1) ≤ r)
    (h : ∀ f : Cube (Fin n) → Bool, IsJunta f r →
      2/3-1/20 ≤ success ν eval A (labeled f) (1/4)) :
    3/5 ≤ (V.pilotLaw B).mean P.score - ((Law.uniform _).iid (B+400)).mean P.score := by
  rw [hp,pilotLaw,Timed.clean,Law.mean_bind,le_sub_iff_add_le]
  refine le_trans (le_of_eq ((Law.uniform (Weight (Fin N) k)).mean_const _).symm) ?_
  apply Law.mean_mono
  intro S
  obtain ⟨T,ht,he⟩ := (V.code.planted S.val (mem_powersetCard.mp S.property).2).1
  rw [validator_mean,validator_mean,← le_sub_iff_add_le]
  exact sharp_gap ν eval A _ (h _ ⟨T,ht.trans hr,he⟩)

end Juntas.LWE.Device
