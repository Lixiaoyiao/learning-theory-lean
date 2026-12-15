import Juntas.DecoderSchedule

/-! Between a given clock and log N, the geometric mean chooses a
growing sublinear weight. All ceilings are retained. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding

def middle (t u : ℕ) := ⌈√((t:ℝ)*(8*u))⌉₊
def units (u T : ℕ) := max 1 ⌈log T/sizeLog u⌉₊

variable {t : ℕ → ℕ}

theorem middle_sq (t u : ℕ) : (t:ℝ)*(8*u) ≤ (middle t u:ℝ)^2 := by
  have hh : √((t:ℝ)*(8*u)) ≤ (middle t u:ℝ) := Nat.le_ceil _
  exact (sqrt_le_iff.mp hh).2

theorem middle_ceiling (t u : ℕ) :
    (middle t u:ℝ) ≤ √((t:ℝ)*(8*u))+1 :=
  (Nat.ceil_lt_add_one (sqrt_nonneg _)).le

theorem middle_grows (hp : ∀ u, 1 ≤ t u) :
    Tendsto (fun u => middle (t u) u) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop (a^2)] with u hu
  have he : a^2 ≤ middle (t u) u ^ 2 := by
    have h₁ : (u:ℝ) ≤ (t u:ℝ)*(8*u) := by
      have ht : 1 ≤ (t u:ℝ) := by exact_mod_cast hp u
      nlinarith [Nat.cast_nonneg (α := ℝ) u]
    exact hu.trans (by exact_mod_cast h₁.trans (middle_sq _ _))
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) he

theorem middle_less (ht : Little (fun u => (t u:ℝ)) (fun u => 8*u)) :
    Little (fun u => (middle (t u) u:ℝ)) (fun u => 8*u) := by
  intro ε he
  filter_upwards [ht ((ε/2)^2) (by positivity),eventual_real (1/ε)] with u hu hh
  rw [div_le_iff₀ he] at hh
  have hs : √((t u:ℝ)*(8*u)) ≤ ε/2*(8*u) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 8*(u:ℝ))]
  linarith [middle_ceiling (t u) u]

theorem middle_more (ht : Little (fun u => (t u:ℝ)) (fun u => 8*u)) :
    Little (fun u => (t u:ℝ)) (fun u => (middle (t u) u:ℝ)) := by
  intro ε he
  filter_upwards [ht (ε^2) (by positivity)] with u hu
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (middle_sq (t u) u) (sq_nonneg ε))
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (t u))]

theorem middle_regime (hp : ∀ u, 1 ≤ t u) (ht : Little (fun u => (t u:ℝ)) (fun u => 8*u)) :
    Regime (fun u => middle (t u) u) ∧
    ∀ᶠ u in atTop, juntaSize (middle (t u) u) ≤ logarithmic (bitLength u) := by
  have hh : ∀ᶠ u in atTop, 1024*middle (t u) u ≤ 8*u := by
    filter_upwards [middle_less ht (1/1024) (by norm_num)] with u hu
    have he : 1024*(middle (t u) u:ℝ) ≤ 8*u := by linarith
    exact_mod_cast he
  refine ⟨⟨middle_grows hp,hh.mono fun _ hu => by omega⟩,?_⟩
  filter_upwards [hh] with u hu
  rw [logarithmic,input_log]
  have := weight_le (middle (t u) u)
  omega

end Juntas.Decoding
