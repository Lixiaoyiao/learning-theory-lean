import Juntas.Rejection
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin

/-! Bounded rejection from fair binary integers. Draws outside
[0,m) are discarded; after t failures the output is zero. -/
open Finset
open scoped Classical
namespace Juntas.Sampling
variable {B m : ℕ} [NeZero B] [NeZero m]

def bounded (m : ℕ) [NeZero m] : (t : ℕ) → (Fin t → Fin B) → Fin m
  | 0, _ => 0
  | t+1, x => if h : (x 0).val < m then ⟨_,h⟩ else bounded m t (Fin.tail x)

noncomputable section

theorem one_attempt (h : m ≤ B) (g : Fin m → ℝ) (z : ℝ) :
    (Law.uniform (Fin B)).mean
      (fun i => if h' : i.val < m then g ⟨_,h'⟩ else z) =
      (m:ℝ)/B * (Law.uniform (Fin m)).mean g + (1-(m:ℝ)/B)*z := by
  let f (i : ℕ) := if h' : i < m then g ⟨_,h'⟩ else z
  have hs : (∑ i ∈ range B, f i) = (∑ i : Fin m, g i) + (B-m:ℝ)*z := by
    have he : ∑ i ∈ range m, f i = ∑ i : Fin m, g i := by
      rw [← Fin.sum_univ_eq_sum_range f]
      exact sum_congr rfl fun i _ => dif_pos i.isLt
    have hl : ∑ i ∈ range (B-m), f (m+i) = (B-m:ℝ)*z := by
      simp only [f,Nat.not_lt.mpr (Nat.le_add_right _ _),dite_false,
        sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h]
    conv_lhs => rw [← Nat.add_sub_of_le h,sum_range_add,he,hl]
  rw [Law.mean_uniform,Law.mean_uniform,avg,avg,Fintype.card_fin,Fintype.card_fin]
  change (∑ i : Fin B, f i.val)/(B:ℝ) = _
  rw [Fin.sum_univ_eq_sum_range f,hs]
  have hb := NeZero.pos B
  have hm := NeZero.pos m
  field_simp

theorem bounded_mean (h : m ≤ B) (t : ℕ) (g : Fin m → ℝ) :
    ((Law.uniform (Fin B)).iid t).mean (fun z => g (bounded m t z)) =
      (Law.uniform _).mean g +
        (1-(m:ℝ)/B)^t * (g 0-(Law.uniform _).mean g) := by
  induction t with
  | zero =>
    simp [bounded]
  | succ t ih =>
    rw [Law.mean_iid_succ]
    let z := ((Law.uniform (Fin B)).iid t).mean (fun z => g (bounded m t z))
    refine Eq.trans ?_ ((one_attempt h g z).trans ?_)
    · apply congrArg (Law.mean _)
      funext i
      by_cases hi : i.val < m
      · simp [bounded,hi]; exact ((Law.uniform (Fin B)).iid t).mean_const (g ⟨i.val,hi⟩)
      simp [bounded,hi,z]
    unfold z
    rw [ih,pow_succ]
    ring

theorem bounded_uniform (h : m ≤ B) (hh : B ≤ 2*m) (t : ℕ) :
    Close (1/(2:ℝ)^t) (((Law.uniform (Fin B)).iid t).map (bounded m t))
      (Law.uniform _) := by
  intro g hg
  have hb := NeZero.pos B
  rw [Law.mean_map,bounded_mean h,add_sub_cancel_left,abs_mul]
  have hz : (1:ℝ)/2 ≤ (m:ℝ)/B := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
    exact_mod_cast hh
  have hu : (m:ℝ)/B ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
  have hl : |g 0 - (Law.uniform _).mean g| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := (Law.uniform _).test_mean hg
    rw [abs_le]
    constructor <;> linarith [(hg 0).1,(hg 0).2]
  rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hu) _)]
  refine (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hu) _) hl).trans ?_
  rw [show 1/(2:ℝ)^t=(1/2:ℝ)^t by rw [div_pow,one_pow]]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem bits_enough (m : ℕ) [NeZero m] :
    m ≤ 2^Nat.clog 2 m ∧ 2^Nat.clog 2 m ≤ 2*m := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  by_cases h : m = 1
  · simp [h]
  have hp : 1 < m := by have := NeZero.pos m; omega
  have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hp
  rw [Nat.pred_eq_sub_one] at hl
  by_cases he : Nat.clog 2 m = 0
  · rw [he,pow_zero]; omega
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.clog 2 m),pow_succ]
  omega

end
end Juntas.Sampling
