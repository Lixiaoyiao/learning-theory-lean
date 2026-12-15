import Juntas.BinaryBudget

/-! Quantitative learner reductions for the two sample regimes,
including transcript enumeration. -/
noncomputable section
open Real
open scoped Classical
namespace Juntas.Trade
variable {N r m q : ℕ} {s : ℝ}

def AdmissibleSamples (N r : ℕ) (s : ℝ) (m : ℕ) :=
  (m:ℝ) ≤ ((N^2:ℕ):ℝ)^s ∧ (m:ℝ) ≤ ((N^2:ℕ):ℝ)^(expense r s/4096)

def Win (N r : ℕ) (s : ℝ) (M : ℕ) :=
  SparseGap (noise_nonneg N) (noise_le N) (Fin N) (blocks r s) (weight r s) M (5/12)

namespace Fits
variable (h : Fits N r s)
include h

theorem loss {M : ℕ} (hm : AdmissibleSamples N r s m)
    (hM : M ≤ m+checkCount q+2000) (hq : q ≤ N^2) :
    M*binaryLoss (blocks r s) (noise N) ≤ (1:ℝ)/12 := by
  obtain ⟨hv,hb,he⟩ := h.sample_price
  have hn : (1:ℝ) ≤ ((N^2:ℕ):ℝ) := by
    exact_mod_cast one_le_pow₀ (n := 2) (by have := h.enough; omega : 1 ≤ N)
  have hx : (m:ℝ) ≤ ((N^2:ℕ):ℝ)^sampleExponent r s := by
    rcases he with he|he
    · rw [he]; exact hm.1
    exact hm.2.trans (rpow_le_rpow_of_exponent_le hn (by linarith))
  have hh := binary_loss_budget h.noise_ok.1 (precision_bound N)
    (budget_power h.enough hv hb hx hM hq)
  push_cast at hh
  unfold noise
  linarith

theorem familyLayout :
    Nonempty (Layout (Fin (blocks r s)) (Fin N)
      (Fin (N^2-blocks r s*(N+1))) (Fin (N^2))) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,mul_comm]
  have := h.pad
  omega

variable {H Ω : Type} [Fintype H] [Fintype Ω] (ν : Law Ω)
    (eval : H → Cube (Fin (N^2)) → Ω → Bool)

theorem passive (hm : AdmissibleSamples N r s m)
    (A : Learner (Cube (Fin (N^2))) H m)
    (hs : ∀ F : Family (Fin (N^2)), EqualBlocks F r →
      2/3 ≤ success ν eval A (labeled (threshold F)) (1/4)) : Win N r s (m+400) := by
  obtain ⟨e⟩ := h.familyLayout
  have he := passive_tradeoff (noise_nonneg N) (noise_le N) e ν eval A (odd r s)
    h.sparse.2.1 (binary_diagonal h.noise_ok.2) hs
  exact he.weaken (by linarith only [h.loss (q := 0) (M := m+400) hm (by omega) (by omega)])

theorem hybrid {R : Type} [Fintype R] (hm : AdmissibleSamples N r s m) (hq : q ≤ N^2)
    (coins : Law R)
    (A : (Fin m → Example (Cube (Fin (N^2)))) → R → Plan (Fin (N^2)) H q)
    (hs : ∀ F : Family (Fin (N^2)), EqualBlocks F r →
      2/3 ≤ hybridSuccess eval ν coins A (labeled (threshold F)) (threshold F)) :
    Win N r s (m+checkCount q+2000) := by
  obtain ⟨e⟩ := h.familyLayout
  have he := hybrid_tradeoff (noise_nonneg N) (noise_le N) e ν eval coins A (odd r s)
    h.sparse.2.1 (binary_diagonal h.noise_ok.2) hs
  exact he.weaken (by linarith only [h.loss hm le_rfl hq])

end Fits
end Juntas.Trade
