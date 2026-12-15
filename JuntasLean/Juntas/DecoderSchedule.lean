import Juntas.DecoderCost
import Juntas.Threshold

/-! The two fixed schedules in Corollary 25. All constants in this
file use b=512. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding

def logarithmic (n : ℕ) := Nat.log 2 n
def iterated (n : ℕ) := Nat.log 2 (Nat.log 2 n)
def fractional (c : ℝ) (u : ℕ) := ⌊c*(8*u)⌋₊
def slowWeight (u : ℕ) := iterated (bitLength u)/1024

structure Schedule (r k : ℕ → ℕ) : Prop extends Regime k where
  relevant : ∀ᶠ u in atTop, juntaSize (k u) ≤ r (bitLength u)
  comparable : ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in atTop, (r (bitLength u):ℝ) ≤ C*k u

variable {c : ℝ} {r k : ℕ → ℕ}

theorem fractional_grows (hc : 0 < c) : Tendsto (fractional c) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventual_real (n/(8*c))] with u hu
  rw [div_le_iff₀ (by positivity)] at hu
  exact Nat.le_floor (show (n:ℝ) ≤ c*(8*u) from by linarith)

theorem fractional_bound (hc : 0 < c) (u : ℕ) :
    (fractional c u:ℝ) ≤ c*(8*u) := Nat.floor_le (by positivity)

theorem fractional_fit (hc : 0 < c) (hc' : c < 1/1024) (u : ℕ) :
    1024*fractional c u ≤ 8*u := by
  have hh : 1024*(fractional c u:ℝ) ≤ 8*u := by
    linarith only [fractional_bound hc u,mul_le_mul_of_nonneg_right hc'.le
      (by positivity : 0 ≤ (u:ℝ))]
  exact_mod_cast hh

theorem log_schedule (hc : 0 < c) (hc' : c < 1/1024) :
    Schedule logarithmic (fractional c) := by
  refine ⟨⟨fractional_grows hc,Eventually.of_forall fun u => ?_⟩,
    Eventually.of_forall fun u => ?_,2/c+10,by positivity,?_⟩
  · have := fractional_fit hc hc' u
    omega
  · rw [logarithmic,input_log]
    have := fractional_fit hc hc' u
    have := weight_le (fractional c u)
    omega
  filter_upwards [(fractional_grows hc).eventually (eventually_ge_atTop 1)] with u hu
  have hp : (1:ℝ) ≤ fractional c u := by exact_mod_cast hu
  have he : c*(8*u) < fractional c u+1 := Nat.lt_floor_add_one _
  rw [logarithmic,input_log]
  push_cast
  have hb : 8*(u:ℝ) ≤ 2/c*fractional c u := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith
  linarith

theorem slow_grows : Tendsto slowWeight atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  have hh : Tendsto (fun u => iterated (bitLength u)) atTop atTop :=
    log2_tends.comp (log2_tends.comp bits_tend)
  filter_upwards [hh.eventually (eventually_ge_atTop (n*1024))] with u hu
  exact (Nat.le_div_iff_mul_le (by decide)).mpr hu

theorem iterated_schedule : Schedule iterated slowWeight := by
  refine ⟨⟨slow_grows,?_⟩,?_,2048,by norm_num,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with u hu
    unfold slowWeight iterated
    rw [input_log]
    have := Nat.log_le_self 2 (8*u+10)
    omega
  · filter_upwards with u
    have := weight_le (slowWeight u)
    unfold slowWeight at *
    omega
  filter_upwards [slow_grows.eventually (eventually_ge_atTop 1)] with u hu
  have he : iterated (bitLength u) ≤ 2048*slowWeight u := by unfold slowWeight at *; omega
  exact_mod_cast he

theorem slow_sublinear : Little (fun u => (slowWeight u:ℝ)) (fun u => 8*u) := by
  intro ε he
  have hp := ((Subexp.constant 8).mul Subexp.index).add (Subexp.constant 10)
  filter_upwards [hp (4*ε) (by positivity)] with u hu
  have h₁ := (integer_log_bounds (by omega : 2 ≤ 8*u+10)).1
  have h₂ := (log_le_iff_le_exp (by positivity : 0 < ((8*u+10:ℕ):ℝ))).mpr hu
  have h₃ : slowWeight u ≤ Nat.log 2 (8*u+10) := by
    rw [slowWeight,iterated,input_log]
    exact Nat.div_le_self _ _
  have h₄ : (slowWeight u:ℝ) ≤ Nat.log 2 (8*u+10) := by exact_mod_cast h₃
  linarith only [h₄,h₁,h₂,mul_le_mul_of_nonneg_left natural_log_two
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (8*u+10)))]

end Juntas.Decoding
