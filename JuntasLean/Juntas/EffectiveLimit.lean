import Juntas.Effective
import Juntas.AdaptiveDraws

/-! The full finite-precision version of Theorem 13. All extra errors
are discharged under the hypotheses already needed by the ideal
proof. The resulting test has advantage at least 99/100 for each
fixed source secret. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Juntas.LWE
open Gaussian
variable {N k n r m : ℕ → ℕ} {c : ℝ}

theorem bit_decay : ExpDecay (fun d : ℕ => 1/(2:ℝ)^(d^2)) := by
  simpa only [Nat.cast_one] using Sampling.binary_errors (Subexp.constant 1)

theorem setup_decay (hk : Subexp k) (hm : Subexp m) :
    ExpDecay (fun d => setupLoss d (k d) (m d)) := by
  have he := (bit_decay.times (hm.add (Subexp.constant 400))).times (Subexp.constant 2)
  simpa only [setupLoss,implementationLoss,Nat.cast_ofNat] using (table_decay hk hm).add he

theorem row_decay (hN : Subexp N) (hm : Subexp m) :
    ExpDecay (fun d => rowError d (N d) (m d)) := by
  have he := (aux_decay.times (hN.add (Subexp.constant 1))).times
    ((Subexp.constant 2).mul hm)
  have hh := bit_decay.times (Subexp.constant 2)
  simpa only [rowError,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using he.add hh

theorem hybrid_limit (hN : Subexp N) (hm : Subexp m) (he : Entropy N k) :
    Tendsto (fun d => hybridLoss d (N d) (k d) (m d)) atTop (𝓝 0) := by
  have hh := (row_decay hN (rows_small hm)).times ((Subexp.constant 4).mul (rows_small hm))
  simpa only [hybridLoss,zero_add,Nat.cast_mul,Nat.cast_ofNat] using
    (middle_tendsto hN hm he).add hh.tendsto

theorem finite_decay (hN : Subexp N) (hm : Subexp m) (hc : 1 ≤ c) :
    ExpDecay (fun d => finiteLoss d (N d) (m d) (repetitions d (m d)) (c^2*d)) := by
  have h₁ := aux_decay.times ((Subexp.index.pow 3).add (Subexp.constant 1))
  have h₂ := h₁.times ((repetitions_growth hm).mul (hN.add (Subexp.constant 1)))
  have h₃ := (h₂.times ((Subexp.index.pow 5).add (Subexp.constant 1))).times
    (Subexp.constant 2)
  simpa only [finiteLoss,finiteReuseLoss,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_one,Nat.cast_ofNat] using (output_decay hN hm hc).add h₃

def Compiled (d n N r k m : ℕ) (U : ℝ) :=
  ∃ (V : Device d n k N) (_h : NeZero (N.choose k)) (hu : 0 < U),
    ∀ (Ω X : Type) [Fintype Ω] [Fintype X] (ν : Law Ω)
      (eval : X → Cube (Fin n) → Ω → Bool) (A : Learner (Cube (Fin n)) X m),
      (∀ f : Cube (Fin n) → Bool, IsJunta f r →
        2/3-1/20 ≤ success ν eval A (labeled f) (1/4)) →
      Distinguishes d (modulus d) (wrap hu (modulus d)) (99/100)
        (V.decision ν eval A (repetitions d m))

theorem effective_eventually (hc : 1 ≤ c)
    (hN : Subexp N) (hm : Subexp m) (he : Entropy N k)
    (h₀ : ∀ᶠ d in atTop, 1 ≤ k d ∧ k d ≤ N d ∧ k d ≤ d)
    (hs : ∀ᶠ d in atTop, 9*qBits d*(N d+1) ≤ n d ∧ 9*qBits d*(k d+1) ≤ r d) :
    ∀ᶠ d in atTop, Compiled d (n d) (N d) (r d) (k d) (m d) (c^2*d) := by
  have hk : Subexp k := Subexp.index.mono (h₀.mono fun _ h => h.2.2)
  have e₁ := shrink_eventually (setup_decay hk hm).tendsto (by norm_num : (0:ℝ) < 1/10)
  have e₂ := shrink_eventually (hybrid_limit hN hm he) (by norm_num : (0:ℝ) < 1/10)
  have e₃ := shrink_eventually (finite_decay hN hm hc).tendsto (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [eventually_ge_atTop 6,h₀,hs,e₁,e₂,e₃] with d hd h₁ h₂ h₃ h₄ h₅
  have hU : 1 ≤ c^2*d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc)
    (by exact_mod_cast (show 1 ≤ d by omega))
  obtain ⟨V⟩ := device_exists hd h₁.2.2 h₂.1
  letI hi : NeZero ((N d).choose (k d)) := ⟨Nat.choose_ne_zero h₁.2.1⟩
  refine ⟨V,hi,zero_lt_one.trans_le hU,?_⟩
  intro Ω X _ _ ν eval A ha
  obtain ⟨hD,hP⟩ := V.effective_13 ν eval A (by omega : 2 ≤ d) h₁.1 h₁.2.2 h₂.2
    (repetitions_positive (by omega : 0 < d) (m d)) hU ha h₃ h₄
  have hh := (le_of_eq (by norm_num : (99:ℝ)/100=1-1/100)).trans (sub_le_sub_left h₅ 1)
  exact ⟨hD,fun s => hh.trans (hP s)⟩

end Juntas.LWE
