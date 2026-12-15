import Juntas.Tickets
import Mathlib.Algebra.Order.Floor.Ring

/-! Executable dyadic counts. Sum of floors is at most the total
number of tickets. Every unused ticket is returned to the designated
fallback entry. -/
open Finset
namespace Juntas.Sampling
variable {X : Type} [Fintype X] [DecidableEq X]

def entries (p : X → ℚ) (B : ℕ) (x : X) : ℕ := ⌊p x * B⌋₊
def counts (p : X → ℚ) (z : X) (B : ℕ) (x : X) :=
  entries p B x + if x = z then B - ∑ i, entries p B i else 0

noncomputable section

omit [Fintype X] [DecidableEq X] in
theorem entries_bounds (p : X → ℚ) (B : ℕ) (x : X) (h : 0 ≤ p x) :
    (entries p B x:ℝ) ≤ p x * (B:ℝ) ∧
      p x * (B:ℝ) < (entries p B x:ℝ)+1 := by
  have h₁ : (entries p B x:ℚ) ≤ p x * B := Nat.floor_le (by positivity)
  have h₂ : p x * B < (entries p B x:ℚ)+1 := Nat.lt_floor_add_one _
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem count_approx (μ : Law X) {p : X → ℚ} (hp : ∀ x, μ.w x = p x) (z : X)
    {B : ℕ} (hB : 0 < B) :
    ∃ ν : Law X, (∀ x, ν.w x = counts p z B x / (B:ℝ)) ∧
      Close (Fintype.card X / (B:ℝ)) μ ν := by
  let m := entries p B
  let a (x : X) := (m x:ℝ)/B
  have hh (x) : a x ≤ μ.w x ∧ μ.w x-a x ≤ 1/(B:ℝ) := by
    have hx : 0 ≤ p x := by
      have he := μ.nonneg x
      rw [hp] at he
      exact_mod_cast he
    obtain ⟨h₁,h₂⟩ := entries_bounds p B x hx
    rw [hp]
    unfold a m
    refine ⟨(div_le_iff₀ (by positivity)).mpr h₁,?_⟩
    field_simp
    linarith
  have hm : ∑ i, a i ≤ 1 := (sum_le_sum (fun i _ => (hh i).1)).trans_eq μ.total
  have hs : ∑ i, m i ≤ B := by
    unfold a at hm
    rw [← sum_div,div_le_one (by positivity)] at hm
    exact_mod_cast hm
  let t := 1 - ∑ i, a i
  have ht : 0 ≤ t := sub_nonneg.mpr hm
  have he : ∑ i, (μ.w i - a i) = t := by rw [sum_sub_distrib,μ.total]
  have hb : t ≤ Fintype.card X / (B:ℝ) := by
    rw [← he]
    refine le_trans (sum_le_sum (fun i _ => (hh i).2)) ?_
    simp [div_eq_mul_inv]
  let ν : Law X := {
    w i := a i + if i = z then t else 0
    nonneg i := add_nonneg (by unfold a; positivity) (by split <;> simp [ht])
    total := by simp [sum_add_distrib,t] }
  refine ⟨ν,fun i => ?_,?_⟩
  · by_cases hi : i = z
    · change a i + (if i = z then t else 0) = ((m i + if i=z then B-∑ j, m j else 0:ℕ):ℝ)/B
      rw [if_pos hi,if_pos hi,Nat.cast_add,Nat.cast_sub hs,Nat.cast_sum]
      unfold t a
      rw [← sum_div]
      field_simp
    simp [ν,a,m,counts,hi]
  intro f hf
  let b := ∑ i, (μ.w i-a i)*f i
  have h₁ : 0 ≤ b :=
    sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hh i).1) (hf i).1)
  have h₂ : b ≤ t := by
    rw [← he]
    exact sum_le_sum (fun i _ => mul_le_of_le_one_right
      (sub_nonneg.mpr (hh i).1) (hf i).2)
  have h₃ : μ.mean f - ν.mean f = b-t*f z := by
    simp only [Law.mean,ν,b,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,ite_mul,
      zero_mul,sum_ite_eq',mem_univ,if_true]
    ring
  rw [h₃,abs_le]
  constructor <;> linarith [mul_nonneg ht (hf z).1,mul_le_of_le_one_right ht (hf z).2]

end
end Juntas.Sampling
