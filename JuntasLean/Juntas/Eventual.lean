import Juntas.Asymptotics
import Juntas.HashDecay

/-! The polynomial-sample reduction at width c√d, with its small-error
side conditions discharged along every allowed parameter sequence. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Juntas.LWE
open Gaussian

def repetitions (d m : ℕ) := 200 * (costRows m)^2 * d

theorem repetitions_positive {d : ℕ} (hd : 0 < d) (m : ℕ) : 0 < repetitions d m := by
  unfold repetitions costRows
  positivity

theorem repetitions_growth {m : ℕ → ℕ} (hm : Subexp m) :
    Subexp (fun d => repetitions d (m d)) :=
  ((Subexp.constant 200).mul ((rows_small hm).pow 2)).mul Subexp.index

theorem amp_exact (d m : ℕ) :
    ampLoss (repetitions d m) (1 / (10*costRows m)) = exp (-(1*d:ℝ)) := by
  have hm : 0 < costRows m := by unfold costRows; positivity
  unfold ampLoss repetitions
  push_cast
  congr 1
  field_simp
  ring

theorem output_decay {N m : ℕ → ℕ} (hN : Subexp N) (hm : Subexp m)
    {c : ℝ} (hc : 1 ≤ c) :
    ExpDecay (fun d => outputLoss d (N d) (m d) (repetitions d (m d)) (c^2*d)) := by
  have h₁ := exp_decay (by norm_num : (0:ℝ) < 1)
  have hM := (repetitions_growth hm).mul (hN.add (Subexp.constant 1))
  have h₂ := plant_decay.times hM
  have h₃ := (small_cut_decay c hc).times (Subexp.index.pow 3)
  have h₄ := (h₁.add (null_decay.times hM)).times ((Subexp.index.pow 5).add (Subexp.constant 1))
  simpa only [outputLoss,totalLoss,amp_exact,Nat.cast_pow] using ((h₁.add h₂).add h₃).add h₄

def Learns (n r m : ℕ) : Prop :=
  ∃ (Ω X : Type) (_hΩ : Fintype Ω) (_hX : Fintype X)
    (ν : Law Ω) (eval : X → Cube (Fin n) → Ω → Bool) (A : Learner (Cube (Fin n)) X m),
    ∀ f : Cube (Fin n) → Bool, IsJunta f r →
      2/3-1/20 ≤ success ν eval A (labeled f) (1/4)

def SourceGap (d : ℕ) (U : ℝ) (γ : ℝ) : Prop :=
  ∃ (h : 0 < U) (D : (SourceLength d → Row (Fin d) (modulus d)) → ℝ),
    Distinguishes d (modulus d) (wrap h (modulus d)) γ D

theorem reduction_eventually {N k n r m : ℕ → ℕ} {c : ℝ} (hc : 1 ≤ c)
    (hN : Subexp N) (hm : Subexp m) (he : Entropy N k)
    (h₀ : ∀ᶠ d in atTop, 1 ≤ k d ∧ k d ≤ N d ∧ k d ≤ d)
    (hs : ∀ᶠ d in atTop, 9*qBits d*(N d+1) ≤ n d ∧ 9*qBits d*(k d+1) ≤ r d) :
    ∀ᶠ d in atTop, Learns (n d) (r d) (m d) → SourceGap d (c^2*d) (1/3) := by
  have hk : Subexp k := Subexp.index.mono (h₀.mono fun _ h => h.2.2)
  have e₁ := shrink_eventually (table_decay hk hm).tendsto (by norm_num : (0:ℝ) < 1/10)
  have e₂ := shrink_eventually (middle_tendsto hN hm he) (by norm_num : (0:ℝ) < 1/10)
  have e₃ := shrink_eventually (output_decay hN hm hc).tendsto (by norm_num : (0:ℝ) < 2/3)
  filter_upwards [eventually_ge_atTop 6,h₀,hs,e₁,e₂,e₃] with d hd h₁ h₂ h₃ h₄ h₅
  rintro ⟨Ω,X,hΩ,hX,ν,eval,A,hA⟩
  have hU : 1 ≤ c^2*d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc)
    (by exact_mod_cast (show 1 ≤ d by omega))
  refine ⟨zero_lt_one.trans_le hU,?_⟩
  exact reduction_13 hd h₁.1 h₁.2.1 h₁.2.2 (repetitions_positive (by omega) (m d))
    hU (by simpa using h₂.1) h₂.2 h₃ h₄ h₅ ν eval A hA

end Juntas.LWE
