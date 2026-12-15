import Juntas.GridLaw
import Juntas.ErrorLaw

/-! Passing from separately written rational probabilities to a
common denominator, and tracking the bit cost of the finite
convolution before applying the nine-coordinate transport. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {X : Type} [Fintype X] {μ : Law X} {D : ℕ}
theorem rational_grid (h : RationalLaw μ) : ∃ D : ℕ, 0 < D ∧ Grid D μ := by
  choose p hp using h
  let d := ∏ x, (p x).den
  have hd : 0 < d := prod_pos (fun x _ => Rat.den_pos _)
  refine ⟨d,hd,fun x => ?_⟩
  obtain ⟨m,hm⟩ := (dvd_prod_of_mem (fun x => (p x).den) (mem_univ x) :
    (p x).den ∣ d)
  change d = (p x).den * m at hm
  have hh : 0 ≤ (p x).num := by
    have he := μ.nonneg x
    rw [hp,Rat.cast_def] at he
    have ht : (0:ℝ) < (p x).den := by exact_mod_cast Rat.den_pos _
    rw [le_div_iff₀ ht,zero_mul] at he
    exact_mod_cast he
  refine ⟨(p x).num.toNat*m,?_⟩
  rw [hp,Rat.cast_def,hm,Nat.cast_mul,Nat.cast_mul]
  have he : ((p x).num.toNat:ℝ) = (p x).num := by
    exact_mod_cast Int.toNat_of_nonneg hh
  rw [he]
  have ht : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hd)
  field_simp

theorem joint_grid {d : X → ℕ} (h : ∀ i, ∃ m n : ℕ, 0 < n ∧ n ≤ 2^(d i) ∧
    μ.w i = m/(n:ℝ)) : ∃ D : ℕ, 0 < D ∧ D ≤ 2^(∑ i, d i) ∧ Grid D μ := by
  choose m n hn hb he using h
  refine ⟨∏ i, n i,prod_pos fun i _ => hn i,?_,?_⟩
  · rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' (fun i _ => hb i)
  intro i
  have hi := hn i
  obtain ⟨k,hk⟩ := dvd_prod_of_mem n (mem_univ i)
  have hp := prod_pos (s := univ) (f := n) fun i _ => hn i
  rw [hk] at hp
  have ht : 0 < k := Nat.pos_of_mul_pos_left hp
  refine ⟨m i*k,?_⟩
  rw [he,hk,Nat.cast_mul,Nat.cast_mul]
  field_simp

namespace LWE
variable {L : ℕ} {ν : Law (Small L)}

theorem lump_grid (h : Grid D ν) (k : ℕ) : Grid (D^(k+1)) (lumpTable ν k) := by
  rw [pow_succ]
  exact ((h.iid k).prod h).map _

theorem lump_precision (h : Grid (2^(2*D^2)) ν) (k : ℕ) :
    Grid (2^(2*D^2*(k+1))) (lumpTable ν k) := by
  rw [pow_mul]
  exact lump_grid h k

end LWE
end Juntas
