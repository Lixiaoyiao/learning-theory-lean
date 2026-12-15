import Juntas.Basic
import Mathlib.Tactic.Ring

/-! A factorized telescoping decomposition of the discrepancy on the
four admissible high-bit blocks. The free coordinate comes first. -/
noncomputable section
namespace Juntas.LWE

def outside (x y z : ℝ) := 1 - (5/6)*x*y*z - y*z/6
def weightA (_ _ : ℝ) : ℝ := 11/3
def weightB (_ z : ℝ) : ℝ := 3*z + (z+1)/3
def weightC (x y : ℝ) : ℝ := 3*x*y + (x+y)/3

def WeightOK (w : ℝ → ℝ → ℝ) :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ 2 → 0 ≤ y → y ≤ 2 → |w x y| ≤ 16

theorem weightA_ok : WeightOK weightA := by
  intro x y _ _ _ _
  norm_num [weightA]

theorem weightB_ok : WeightOK weightB := by
  intro x y _ _ h h'
  rw [weightB,abs_le]
  constructor <;> linarith

theorem weightC_ok : WeightOK weightC := by
  intro x y hx hx' hy hy'
  rw [weightC,abs_le]
  constructor <;> nlinarith [mul_nonneg hx hy]

def inside (w : ℝ → ℝ → ℝ) (x y z : ℝ) := (1-x)*w y z - outside x y z

theorem central_identity (x y z : ℝ) :
    1/2*x*y*z + (y*z/6 + inside weightA x y z) +
      (z*x/6 + inside weightB y z x) + (x*y/6 + inside weightC z x y) = 1 := by
  unfold inside weightA weightB weightC outside
  ring

theorem outer_identity (x y z : ℝ) :
    5/6*x*y*z + (y*z/6+outside x y z) = 1 := by unfold outside; ring

theorem within_two {x δ : ℝ} (hδ : δ ≤ 1/2) (h : |x-1| ≤ δ) : 0 ≤ x ∧ x ≤ 2 := by
  rw [abs_le] at h
  constructor <;> linarith

theorem two_error {x y δ : ℝ} (hδ : δ ≤ 1/2) (hx : |x-1| ≤ δ) (hy : |y-1| ≤ δ) :
    |x*y-1| ≤ 3*δ := by
  have hu : |x| ≤ 2 := by
    obtain ⟨h,h'⟩ := within_two hδ hx
    rwa [abs_of_nonneg h]
  rw [show x*y-1 = x*(y-1)+(x-1) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul]
  linarith [mul_le_mul hu hy (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

theorem three_error {x y z δ : ℝ} (hδ : δ ≤ 1/2)
    (hx : |x-1| ≤ δ) (hy : |y-1| ≤ δ) (hz : |z-1| ≤ δ) : |x*y*z-1| ≤ 7*δ := by
  have hu : |x| ≤ 2 := by
    obtain ⟨h,h'⟩ := within_two hδ hx
    rwa [abs_of_nonneg h]
  rw [show x*y*z-1 = x*(y*z-1)+(x-1) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul]
  linarith [mul_le_mul hu (two_error hδ hy hz) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

theorem outside_bound {x y z δ : ℝ} (hδ : δ ≤ 1/2)
    (hx : |x-1| ≤ δ) (hy : |y-1| ≤ δ) (hz : |z-1| ≤ δ) :
    |outside x y z| ≤ 7*δ := by
  have h := abs_le.mp (three_error hδ hx hy hz)
  have h' := abs_le.mp (two_error hδ hy hz)
  rw [abs_le,outside]
  constructor <;> linarith

theorem inside_bound {w : ℝ → ℝ → ℝ} {x y z δ : ℝ} (hw : WeightOK w) (hδ : δ ≤ 1/2)
    (hx : |x-1| ≤ δ) (hy : |y-1| ≤ δ) (hz : |z-1| ≤ δ) :
    |inside w x y z| ≤ 23*δ := by
  have hu := hw y z (within_two hδ hy).1 (within_two hδ hy).2
    (within_two hδ hz).1 (within_two hδ hz).2
  unfold inside
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul,abs_sub_comm 1 x]
  have hn := (abs_nonneg _).trans hx
  linarith [outside_bound hδ hx hy hz,mul_le_mul hx hu (abs_nonneg _) hn]

theorem corrected_nonneg {δ p v b c : ℝ} (hv : |v| ≤ 23*δ) (hb : 1/2 ≤ b)
    (hc : 1/2 ≤ c) (hp : 0 < p) (hs : 1000*δ ≤ p^9) :
    0 ≤ b*c/6 + v / p^9 := by
  have hbc : 1/24 ≤ b*c/6 := by nlinarith
  have hh : -(1/24) ≤ v/p^9 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [(abs_le.mp hv).1,(abs_nonneg _).trans hv]
  linarith

end Juntas.LWE
