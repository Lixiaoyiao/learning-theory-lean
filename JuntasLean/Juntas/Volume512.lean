import Juntas.Monomials
import Juntas.Volume

/-! Exact Hamming ball sizes. Evaluation of the closed integer
certificates uses kernel reduction only. -/
open Finset
namespace Juntas

theorem ball_size (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    (ball ι t).card = dimPoly (Fintype.card ι) t := by
  rw [← dim_monomials]
  apply card_bij (fun x _ => supp x)
  · exact fun _ hx => mem_monomials.mpr (mem_filter.mp hx).2
  · intro x _ y _ he
    simpa using congrArg mask he
  intro B hB
  exact ⟨mask B,mem_filter.mpr ⟨mem_univ _,by
    simpa only [wt,supp_mask] using mem_monomials.mp hB⟩,supp_mask B⟩

namespace Decoding

def binSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => binSum n j + Nat.descFactorial n j / Nat.factorial j

theorem bins (n t : ℕ) : ∑ i ∈ range t, n.choose i = binSum n t := by
  induction t with
  | zero => simp [binSum]
  | succ j ih => rw [sum_range_succ,ih,binSum,Nat.choose_eq_descFactorial_div_factorial]

theorem size11 : dimPoly 512 11 = 14569377936313478970945 := by
  rw [dimPoly,bins]
  decide +kernel

theorem size26 : dimPoly 512 26 = 37914307744889692302713595086602431300221281 := by
  rw [dimPoly,bins]
  decide +kernel

theorem size11_odd : Odd (dimPoly 512 11) := by
  rw [size11,Nat.odd_iff]

theorem size26_bound : dimPoly 512 26 ≤ 2^150 := by
  rw [size26]
  decide

end Decoding
end Juntas
