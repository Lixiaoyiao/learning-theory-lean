import Juntas.ParityMap
import Juntas.Condition
import Juntas.Bernoulli

/-! Section 3. An encoder which only reads the public rows. The
conditioning used in the proof is not an argument to the encoder. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)

theorem truncated_noise (t : ℕ) (hd : (Fintype.card ι : ℝ) * η < 1) :
    ∃ μ : Law (Cube ι),
      1 - Fintype.card ι * η ≤ μ.w (zeros _) ∧
      (∀ e, 0 < μ.w e → wt e ≤ t) ∧
      Close (2^Fintype.card ι * η^(t+1)) (errors ι η h₀ h₁) μ := by
  let P (e : Cube ι) := wt e ≤ t
  have hz : P (zeros _) := by simp [P]
  let ν := errors ι η h₀ h₁
  have hl := errors_zero_lb h₀ h₁ ι
  have hp : 0 < ν.prob P := by
    have hh : ν.w (zeros _) ≤ ν.prob P := by
      rw [← ν.prob_point]
      exact ν.prob_mono fun e he => he.symm ▸ hz
    exact lt_of_lt_of_le (sub_pos.mpr hd) (hl.trans hh)
  refine ⟨ν.condition P hp,hl.trans (Law.cond_w hz),
    fun _ he => Law.cond_pos (P := P) he,(ν.close_condition P hp).weaken ?_⟩
  simpa only [P,not_le,ν] using errors_tail h₀ h₁ ι t

def binaryLoss (b : ℕ) (η : ℝ) : ℝ := 2^b * η^(b/64+1)

theorem binary_simulator (ho : oddSize ι)
    (hd : (2:ℝ)^Fintype.card ι * (Fintype.card ι * η) < 1/2) :
    ∃ K : BinaryInput ι J → Law (BinaryInput ι J × Bool),
      (Law.uniform _).bind K = Law.uniform _ ∧
      ∀ S : Finset J, ∀ m : ℕ,
        Close (m * binaryLoss (Fintype.card ι) η)
          (((plantedRows S (errors ι η h₀ h₁)).bind K).iid m)
          ((cleanRows S).iid m) := by
  have h : (Fintype.card ι : ℝ) * η < 1 := by
    have h' : (1:ℝ) ≤ 2^Fintype.card ι := one_le_pow₀ (by norm_num)
    linarith [le_mul_of_one_le_left (show (0:ℝ) ≤ Fintype.card ι * η by positivity) h']
  obtain ⟨μ,hz,hs,hc⟩ := truncated_noise h₀ h₁ (Fintype.card ι/64) h
  have hh : (Fintype.card (Cube ι) : ℝ) * (1 - μ.w (zeros ι)) < 1/2 := by
    simp only [Cube,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hd
  obtain ⟨L,π,_,_,hp,hn⟩ := uniform_disjoint_parities (J := J) ho μ hh hs
  refine ⟨encodeRow L π,hn,?_⟩
  intro S m
  rw [← hp S]
  apply Close.iid
  apply Close.bind
  exact hc.bind _

end Juntas
