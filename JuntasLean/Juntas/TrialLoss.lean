import Juntas.TrialEnvelope
import Juntas.LpnSampling
import Juntas.DrawView

noncomputable section
namespace Juntas.Decoding

theorem auxiliary_sum {x : ℝ} (hx : 1 ≤ x) :
    x*(x+x*x) ≤ 2*x^4 ∧ (10+2*x*x*x+2*x+2*x)*x ≤ 16*x^4 := by
  have hh (k : ℕ) (hk : k ≤ 4) : x^k ≤ x^4 := pow_le_pow_right₀ hx hk
  constructor <;> linarith only [hh 1 (by decide),hh 2 (by decide),hh 3 (by decide)]

theorem finite_risk {u k m n : ℕ} (hu : 512 ≤ u) (hk : k ≤ 8*u)
    (hm : m ≤ challengeCap u) (hn : n ≤ population u) :
    trialError (population u) (guesses k) k m (population u) ≤ 1/100 ∧
      (viewPenalty m n (population u) + outerPenalty (population u) k (population u))*m ≤ 1/100 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := envelope_cap hu hk hm
  let X : ℝ := envelopeSize u
  let N : ℝ := population u
  let C : ℝ := colorTries k
  let G : ℝ := guesses k
  have hX : 1 ≤ X := by unfold X; exact_mod_cast h₁
  have hN : N ≤ X := by unfold N X; exact_mod_cast h₂
  have hM : (m:ℝ) ≤ X := by unfold X; exact_mod_cast h₃
  have hG : G ≤ X := by unfold G X; exact_mod_cast h₄
  have hC : C ≤ X := by unfold C X; exact_mod_cast h₅
  have hO : (n:ℝ) ≤ X := by unfold X; exact_mod_cast hn.trans h₂
  have hb : 4096*X^4 ≤ (2:ℝ)^population u := by unfold X; exact_mod_cast slack_envelope hu
  obtain ⟨ha,hb'⟩ := auxiliary_sum hX
  have hx : 0 ≤ X := zero_le_one.trans hX
  have he : C*(N+G*m) ≤ X*(X+X*X) := by
    unfold N G C at *
    gcongr
  have hf : (10+2*C*N*N+2*n+2*m)*m ≤ (10+2*X*X*X+2*X+2*X)*X := by
    unfold N C at *
    gcongr
  constructor
  · rw [show trialError (population u) (guesses k) k m (population u) =
        C*(N+G*m) / 2^population u by unfold trialError C N G; ring]
    rw [div_le_iff₀ (by positivity)]
    linarith only [ha,he,hb,pow_nonneg hx 4]
  rw [show (viewPenalty m n (population u) + outerPenalty (population u) k (population u))*m =
      (10+2*C*N*N+2*n+2*m)*m / 2^population u by
        unfold viewPenalty outerPenalty hybridPenalty colorError C N
        push_cast
        ring]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hb',hf,hb,pow_nonneg hx 4]

end Juntas.Decoding
