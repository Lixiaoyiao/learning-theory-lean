import Juntas.BoundedMatrix
import Juntas.FiniteReuse
import Juntas.Prepared
import Juntas.Eventual

/-! A named distinguisher. All of its Gaussian draws are generated
from integer tickets by a rational calculation. Support and hybrid
index draws use at most d² attempts. The learner and evaluator are
the supplied oracles. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
open Gaussian
variable {d n N k m r t : ℕ} {U : ℝ} {X Ω : Type} [Fintype X] [Fintype Ω]

def setupLoss (d k m : ℕ) := tableLoss d k m + 2*implementationLoss m (d^2)
def hybridLoss (d N k m : ℕ) :=
  middleLoss d N k m + 4*costRows m*rowError d N (costRows m)
def finiteLoss (d N m t : ℕ) (U : ℝ) :=
  outputLoss d N m t U + 2*finiteReuseLoss d (t*(N+1))

instance rowsNonzero (m : ℕ) : NeZero (costRows m) :=
  ⟨by unfold costRows; positivity⟩

namespace Device
variable [NeZero (N.choose k)]
    (V : Device d n k N) (ν : Law Ω) (eval : X → Cube (Fin n) → Ω → Bool)
    (A : Learner (Cube (Fin n)) X m)

def row := (boundedOptions d N (modulus d) (costRows m) k).run (I := Fin d) (V.test ν eval A)

theorem row_valid (P : Public (Fin d) (Fin N) (modulus d)) : Test (V.row ν eval A P) :=
  Options.run_test _ (V.valid ν eval A) P

def aggregate (t : ℕ) :=
  boost (V.row_valid ν eval A) (cutBatches t (Fin N)) (1/(10*costRows m))

def decision (t : ℕ) := finiteAny (V.aggregate ν eval A t)

theorem decision_valid (t : ℕ) : Test (V.decision ν eval A t) :=
  finiteAny_test (boost_valid _ _ _)

theorem effective_13 (hd : 2 ≤ d) (hk : 0 < k) (hkd : k ≤ d)
    (hr : 9*qBits d*(k+1) ≤ r) (ht : 0 < t) (hU : 1 ≤ U)
    (hs : ∀ f : Cube (Fin n) → Bool, IsJunta f r →
      2/3-1/20 ≤ success ν eval A (labeled f) (1/4))
    (h₁ : setupLoss d k m ≤ 1/10) (h₂ : hybridLoss d N k m ≤ 1/10) :
    Distinguishes d (modulus d) (wrap (zero_lt_one.trans_le hU) (modulus d))
      (1-finiteLoss d N m t U) (V.decision ν eval A t) := by
  letI : Nonempty (Weight (Fin N) k) := weight_inhabited
    (by rw [Fintype.card_fin]; exact Nat.choose_ne_zero_iff.mp (NeZero.ne _))
  have h₀ : 0 < 1/(10*(costRows m:ℝ)) := by
    have := NeZero.pos (costRows m)
    positivity
  have hg := V.gap ν eval A hd hr hs h₁
  have hD := finite_advantage hd hk hkd (V.valid ν eval A) hg h₂
  have hv : Test (V.aggregate ν eval A t) := boost_valid _ _ _
  have hn : ((Law.uniform _).iid _).mean (V.aggregate ν eval A t) ≤
      ampLoss t (1/(10*costRows m)) :=
    boost_null (V.row_valid ν eval A) (cutBatches t (Fin N)) ht h₀
  have hp (s : Fin d → ZMod (modulus d)) :
      1-ampLoss t (1/(10*costRows m)) ≤
      ((ordinary s (wrap (sigma_pos hd) _)).iid _).mean (V.aggregate ν eval A t) := by
    apply boost_planted _ _ _ _ ht h₀
    rw [show 2*(1/(10*(costRows m:ℝ)))=1/(5*costRows m) by ring]
    exact hD
  have he := finite_guesses hv (size_parameters hd) hd (zero_lt_one.trans_le hU) hU hn hp
  simp only [batchLength,Fintype.card_fin] at he
  rw [finiteLoss,← sub_sub]
  exact he

end Device
end Juntas.LWE
