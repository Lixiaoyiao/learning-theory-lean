import Juntas.Signed
import Juntas.Bernoulli

/-! Signed inversion of the product Bernoulli kernel on the binary group. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def conv (a b : Cube ι → ℝ) (x : Cube ι) := ∑ y, a y * b (shift y x)

theorem conv_total (a b : Cube ι → ℝ) :
    ∑ x, conv a b x = (∑ x, a x) * ∑ x, b x := by
  have hh (y : Cube ι) : ∑ x, b (shift y x) = ∑ x, b x := by
    apply Fintype.sum_equiv (shift_involutive y).toPerm
    intro x
    exact congrArg b (shift_comm _ _)
  unfold conv
  rw [sum_comm]
  simp_rw [← mul_sum,hh]
  rw [sum_mul]

theorem conv_comm (a b : Cube ι → ℝ) : conv a b = conv b a := by
  funext x
  apply Fintype.sum_equiv (shift_involutive x).toPerm
  intro y
  change _ = b (shift y x)*a (shift (shift y x) x)
  rw [shift_assoc,shift_cancel,shift_zeros,mul_comm]

theorem conv_assoc (a b c : Cube ι → ℝ) : conv a (conv b c) = conv (conv a b) c := by
  funext x
  unfold conv
  simp only [mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply Fintype.sum_equiv (shift_involutive y).toPerm
  intro z
  change _ = a y*b (shift y (shift z y))*c (shift (shift z y) x)
  have hz : shift y (shift z y) = z := by rw [shift_comm z y,← shift_assoc,shift_cancel,zeros_shift]
  rw [hz,← shift_assoc,mul_assoc]

def delta (x : Cube ι) : ℝ := if x = zeros _ then 1 else 0

theorem conv_delta (a : Cube ι → ℝ) : conv delta a = a := by
  funext x
  simp [delta,conv,ite_mul]

theorem conv_young (a b : Cube ι → ℝ) :
    absMass (conv a b) ≤ absMass a * absMass b := by
  rw [absMass,absMass,absMass,← conv_total (fun x => |a x|) (fun y => |b y|)]
  apply sum_le_sum
  intro x _
  unfold conv
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => abs_mul _ _)

theorem conv_deviation (a b c : Cube ι → ℝ) (h : conv a b = delta) :
    absMass (conv a c) ≤ 1 + absMass a * absMass (fun x => c x - b x) := by
  have he (x) : conv a c x = delta x + conv a (fun y => c y - b y) x := by
    rw [← h]
    simp only [conv,mul_sub,sum_sub_distrib]; ring
  refine le_trans ?_ (add_le_add (le_refl _) (conv_young a _))
  have hd : absMass (delta (ι := ι)) = 1 := by simp [absMass,delta,apply_ite abs]
  rw [← hd,absMass,absMass,absMass,← sum_add_distrib]
  exact sum_le_sum fun x _ => by rw [he]; exact abs_add_le _ _

def invBit (η : ℝ) (b : Bool) := (if b then -η else 1-η) / (1-2*η)
def inverseNoise (η : ℝ) (x : Cube ι) := ∏ i, invBit η (x i)

variable {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hη : η < 1/2)

include hη in
theorem inv_mass : ∑ x : Cube ι, inverseNoise η x = 1 := by
  have h : ∑ x, invBit η x = 1 := by
    have hn : 0 < 1 - 2*η := by linarith
    rw [Fintype.sum_bool]
    simp only [invBit,if_true,Bool.false_eq_true,if_false]
    rw [← add_div,div_eq_iff hn.ne']
    ring
  unfold inverseNoise
  rw [← Fintype.prod_sum (fun _ : ι => invBit η)]
  simp only [h,prod_const_one]

include h₀ hη in
theorem inv_norm : absMass (inverseNoise (ι := ι) η) =
    (1/(1-2*η))^Fintype.card ι := by
  have he : ∑ x, |invBit η x| = 1/(1-2*η) := by
    have hn : 0 < 1 - 2*η := by linarith
    rw [Fintype.sum_bool]
    simp only [invBit,if_true,Bool.false_eq_true,if_false,abs_div,abs_neg,
      abs_of_nonneg h₀,abs_of_pos hn,abs_of_nonneg (show 0 ≤ 1-η by linarith)]
    ring
  simp only [absMass,inverseNoise,Finset.abs_prod]
  rw [← Fintype.prod_sum (fun _ : ι => fun x => |invBit η x|)]
  simp only [he,prod_const,card_univ]

include hη in
theorem inv_coin (y : Bool) :
    ∑ x, (coin η h₀ h₁).w x * invBit η (x ^^ y) = if y then 0 else 1 := by
  have hn : 0 < 1 - 2*η := by linarith
  rw [Fintype.sum_bool]
  cases y <;> simp only [coin,invBit,Bool.true_xor,Bool.false_xor,Bool.not_false,
    Bool.not_true,Bool.false_eq_true,if_false,if_true,← mul_div_assoc,← add_div]
    <;> rw [div_eq_iff hn.ne'] <;> ring

include hη in
theorem inverse_identity : conv (errors ι η h₀ h₁).w (inverseNoise η) = delta := by
  funext x
  simp only [conv,errors,Law.piLaw,inverseNoise,shift,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => (coin η h₀ h₁).w y * invBit η (y ^^ x i))]
  simp_rw [inv_coin h₀ h₁ hη]
  by_cases hx : x = zeros _
  · simp [hx,zeros,delta]
  rw [delta,if_neg hx]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have he : x i = true := by simpa [zeros] using hi
  exact prod_eq_zero (mem_univ i) (if_pos he)

end Juntas.Decoding
