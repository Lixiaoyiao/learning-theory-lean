import Juntas.GaussianTail
import Juntas.Wrapped
import Juntas.Moduli

/-! Anti-concentration of the parity vector, including an explicit
period-two error term. -/
noncomputable section
open Real
open scoped Classical
namespace Juntas.Gaussian
variable {V : ℝ} (hv : 0 < V)

theorem mod_two_weight (z : ZMod 2) :
    (wrap hv 2).w z = theta (V/4) (-((z.val:ℝ)/2)) / Z V := by
  let r : ℤ := z.val
  let f (n : ℤ) := @ite ℝ ((n:ZMod 2) = z) (Classical.propDecidable _) ((D hv).w n) 0
  have he : Function.support f ⊆ Set.range (location 2 r) := by
    intro n hn
    have hz : (n:ZMod 2) = z := by
      by_contra hh
      exact hn (by simp [f,hh])
    have hr : (r : ZMod 2) = (n:ZMod 2) := by simp [r,hz]
    obtain ⟨i,hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp hr
    refine ⟨i,?_⟩
    unfold location
    norm_num at hi
    linarith
  change ∑' n, f n = _
  rw [← (location_injective (by decide : (2:ℤ) ≠ 0) r).tsum_eq he,theta,← tsum_div_const]
  apply tsum_congr
  intro i
  have h : (location 2 r i : ZMod 2) = z := by
    have hh : (2:ZMod 2) = 0 := by decide
    simp [location,r,hh]
  rw [show f (location 2 r i) = (D hv).w (location 2 r i) from if_pos h,D_w,raw]
  congr 2
  unfold location r
  push_cast
  ring

def parityBound (V : ℝ) := 1/2 + 6 * exp (-π*(V/4))

theorem mod_two_bound (hV : 4 ≤ V) (z : ZMod 2) :
    (wrap hv 2).w z ≤ parityBound V := by
  let r := ratio (V/4)
  have h₁ : 1 ≤ V/4 := by linarith
  have h₂ : 1 ≤ V := by linarith
  have hr : 0 < r := exp_pos _
  have hs : r < 1/8 := ratio_small h₁
  have hp : ratio V ≤ r := exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr pi_pos.le))
  have hx : (1-3*r)*√V ≤ Z V := by
    rw [partition_theta,← le_div_iff₀ (by positivity)]
    have hh := (abs_le.mp (theta_relative h₂ 0)).1
    unfold ratio at hp
    linarith
  have hy : theta (V/4) (-((z.val:ℝ)/2)) ≤ (1+3*r)*(√V/2) := by
    have he : √V / 2 = √(V/4) := by
      rw [Real.sqrt_div hv.le,show Real.sqrt 4 = 2 by
        rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    rw [he,← div_le_iff₀ (by positivity)]
    have hh := (abs_le.mp (theta_relative h₁ (-((z.val:ℝ)/2)))).2
    unfold r ratio
    linarith
  rw [mod_two_weight,div_le_iff₀ (Z_pos hv)]
  change _ ≤ (1/2 + 6*r)*Z V
  refine hy.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 1/2+6*r)))
  have h : (1+3*r)/2 ≤ (1/2+6*r)*(1-3*r) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg V)]

variable {q : ℕ} [NeZero q]

def mod2 (hd : 2 ∣ q) : ZMod q →+* ZMod 2 := ZMod.castHom hd _

theorem wrap_parity (hd : 2 ∣ q) : (wrap hv q).map (mod2 hd) = wrap hv 2 := by
  rw [wrap,Discrete.project_apply,wrap]
  apply congrArg (D hv).project
  funext n
  simp

theorem parity_unit {B C H : ℕ} (m : LWE.Moduli B C H q) (hd : 2 ∣ q)
    {x y : ZMod q} (h : mod2 hd x ≠ mod2 hd y) : IsUnit (x-y) := by
  have he : mod2 hd (x-y) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr h
  have ho : Odd (x-y).val := by
    rcases Nat.even_or_odd (x-y).val with ⟨k,hk⟩|hk
    · exfalso
      have hz : (2:ZMod 2) = 0 := by decide
      apply he
      rw [← ZMod.natCast_zmod_val (x-y),hk,← two_mul]
      rw [map_natCast,Nat.cast_mul,Nat.cast_ofNat,hz,zero_mul]
    exact hk
  obtain ⟨k,hk⟩ := ho
  rw [← ZMod.natCast_zmod_val (x-y),hk]
  push_cast
  rw [add_comm]
  exact m.odd_unit _

end Juntas.Gaussian
