import Juntas.EffectiveLimit

/-! The guesses below a clock may depend on the preliminary tape.
Uniformity in that clock follows by selecting a counterexample at
each failing dimension. -/
noncomputable section
open Filter
open scoped Classical
namespace Juntas

theorem uniform_below (T : ℕ → ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ m : ℕ → ℕ, (∀ d, m d ≤ T d) → ∀ᶠ d in atTop, P d (m d)) :
    ∀ᶠ d in atTop, ∀ t ≤ T d, P d t := by
  let Q (d : ℕ) := ∃ t ≤ T d, ¬ P d t
  let m (d : ℕ) := if he : Q d then he.choose else 0
  have hm (d) : m d ≤ T d := by
    unfold m
    split
    · exact Exists.choose_spec ‹Q d› |>.1
    exact Nat.zero_le _
  filter_upwards [h m hm] with d hd
  intro t ht
  by_contra hn
  have he : Q d := ⟨t,ht,hn⟩
  rw [show m d = he.choose from dif_pos he] at hd
  exact he.choose_spec.2 hd

namespace LWE

def SafeCap (d N k m : ℕ) (U : ℝ) :=
  setupLoss d k m ≤ 1/20 ∧ hybridLoss d N k m ≤ 1/10 ∧
    finiteLoss d N m (repetitions d m) U ≤ 1/100

theorem caps_eventually {N k T : ℕ → ℕ} {c : ℝ}
    (hc : 1 ≤ c) (hN : Subexp N) (hT : Subexp T) (hk : Subexp k)
    (he : Entropy N k) :
    ∀ᶠ d in atTop, ∀ m ≤ T d, SafeCap d (N d) (k d) m (c^2*d) := by
  apply uniform_below
  intro m hm
  have ht := hT.mono (Eventually.of_forall hm)
  have e₁ := shrink_eventually (setup_decay hk ht).tendsto (by norm_num : (0:ℝ)<1/20)
  have e₂ := shrink_eventually (hybrid_limit hN ht he) (by norm_num : (0:ℝ)<1/10)
  have e₃ := shrink_eventually (finite_decay hN ht hc).tendsto (by norm_num : (0:ℝ)<1/100)
  filter_upwards [e₁,e₂,e₃] with d h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end LWE
end Juntas
