import Juntas.Endpoint
import Juntas.RunningTime
import Juntas.Polynomial

/-! Source dimension clocks, including the polynomial overhead in
input length, dimension, prediction and training. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.LWE
variable {β : ℝ} {N T : ℕ → ℕ}

def sourceScale (β : ℝ) (d : ℕ) := (d:ℝ)^β

theorem source_grows (hb : 0 < β) : Tendsto (sourceScale β) atTop atTop :=
  (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop

theorem dimension_fast (hb : 0 < β) : Fast (sourceScale β) (fun d => d) := by
  apply Fast.of_log
  intro ε he
  have hl := (isLittleO_log_rpow_atTop hb).bound he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl] with d hd
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
    (rpow_nonneg (Nat.cast_nonneg d) β)] at hd
  exact (le_abs_self _).trans hd

theorem compose_poly (ht : Poly T) (hN : Tendsto N atTop atTop)
    (hf : Fast (sourceScale β) N) (hb : 0 < β) :
    Fast (sourceScale β) (T ∘ N) := by
  obtain ⟨p,hp⟩ := ht
  exact (hf.pow p (source_grows hb)).mono (hN.eventually hp)

theorem source_poly (hb : 0 < β) (hn : Below β N) (ht : Below β T) (p : ℕ) :
    Below β (fun d => (N d + d + T d)^p) := by
  have hx : Fast (sourceScale β) N := hn
  have hy : Fast (sourceScale β) T := ht
  exact ((hx.add (dimension_fast hb) (source_grows hb)).add hy (source_grows hb)).pow p
    (source_grows hb)

theorem below_one (h : Subexp T) : Below 1 T := by
  intro ε he
  simpa only [rpow_one] using h ε he

theorem log_input_below (hb : 1/2 < β) : Below β logInput := by
  simpa only [pow_one] using poly_rate 1 hb

theorem source_mono (h : Below β T) {m : ℕ → ℕ}
    (hm : ∀ᶠ d in atTop, m d ≤ T d) : Below β m :=
  Fast.mono (a := sourceScale β) h hm

end Juntas.LWE
