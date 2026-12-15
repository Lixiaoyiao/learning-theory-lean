import Juntas.Coverage
import Juntas.DistanceWindow

/-! Keep the floor in the code dimension and charge one full factor q
for it. The error still decays exponentially in k^(3/4). -/
noncomputable section
open Real Filter
open scoped Topology
namespace Juntas.Decoding
variable {k q : ℕ} {δ : ℝ}

def fading (q k : ℕ) := exp (-(entropySlope q / 2)*width k)
def risk27 (q : ℕ) (δ : ℝ) (k : ℕ) :=
  codeRisk q k (weightAt δ k) (δ-slack k)

theorem half_dimension (k : ℕ) :
    (k:ℝ)/2 - 1 ≤ ((k/2:ℕ):ℝ) ∧ ((k/2:ℕ):ℝ) ≤ (k:ℝ)/2 := by
  have h₁ : (k:ℝ) ≤ 2*((k/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : k ≤ 2*(k/2)+1)
  have h₂ : 2*((k/2:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : 2*(k/2) ≤ k)
  constructor <;> linarith

theorem distance_small (hq : 2 ≤ q) (hd : Critical q δ) (h : Window δ k) :
    distanceFailure q k (k/2) (δ-slack k) ≤ (k+1:ℝ)*fading q k := by
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hz (r : ℕ) : exp (r*log q) = (q:ℝ)^r := by rw [exp_nat_mul,exp_log hq₀]
  have hl : 0 < log q := log_pos (by exact_mod_cast (by omega : 1 < q))
  have hk : 0 < (k:ℝ) := by exact_mod_cast h.pos
  have hs : 0 < slack k := by unfold slack; positivity
  have he : ((k/2:ℕ):ℝ)*log q + k*qaryEntropy q (δ-slack k) - k*log q ≤
      -(entropySlope q / 2)*width k := by
    have ha := hd.left hq h.left (sub_le_self _ hs.le)
    rw [← scale_width h.pos]
    linarith only [mul_le_mul_of_nonneg_right (half_dimension k).2 hl.le,
      mul_le_mul_of_nonneg_left ha hk.le,mul_pos (mul_pos (slope_positive hq) hk) hs]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
    (by positivity : 0 ≤ (k:ℝ)+1))
  rw [distanceFailure,ballCost,exp_sub,exp_add,hz,hz]
  ring

theorem coverage_small (hq : 2 ≤ q) (hd : Critical q δ) (h : Window δ k) :
    coverageFailure q k (k/2) (weightAt δ k) ≤ (q:ℝ)^2*k^2*(k+1:ℝ)*fading q k := by
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hz (r : ℕ) : exp (r*log q) = (q:ℝ)^r := by rw [exp_nat_mul,exp_log hq₀]
  have hl : 0 < log q := log_pos (by exact_mod_cast (by omega : 1 < q))
  have hk : 0 < (k:ℝ) := by exact_mod_cast h.pos
  have hs : 0 < slack k := by unfold slack; positivity
  let y := (weightAt δ k:ℝ)/k
  obtain ⟨h₁,h₂⟩ := h.weight_sandwich
  have he : k*log q - ((k/2:ℕ):ℝ)*log q - k*qaryEntropy q y ≤
      log q + -(entropySlope q / 2)*width k := by
    have ha := hd.right hq ((le_add_of_nonneg_right (by positivity)).trans h₁) h₂.le
    rw [← scale_width h.pos]
    unfold y
    linarith only [mul_le_mul_of_nonneg_right (half_dimension k).1 hl.le,
      mul_le_mul_of_nonneg_left ha hk.le,
      mul_le_mul_of_nonneg_left h₁ (mul_pos (slope_positive hq) hk).le]
  have hh := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
    (by positivity : 0 ≤ (q:ℝ)*(k:ℝ)^2*(k+1:ℝ))
  rw [exp_sub,exp_sub,hz,hz,exp_add,exp_log hq₀] at hh
  unfold coverageFailure expectedFloor fading
  unfold y at hh
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem fades (hq : 2 ≤ q) (n : ℕ) :
    Tendsto (fun k : ℕ => (k:ℝ)^n * fading q k) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((n:ℝ)*4/3) (entropySlope q/2) (half_pos (slope_positive hq))).comp width_tends
  refine hh.congr' ?_
  filter_upwards with k
  simp only [Function.comp_apply,fading,width]
  rw [← rpow_mul (by positivity),show 3/4*((n:ℝ)*4/3) = n by ring,Real.rpow_natCast]

end Juntas.Decoding
