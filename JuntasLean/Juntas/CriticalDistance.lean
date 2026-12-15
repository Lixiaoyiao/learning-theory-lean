import Juntas.QarySize
import Mathlib.Topology.Order.IntermediateValue

/-! The entropy threshold in the paper, using natural logarithms.
Strict concavity gives a uniform positive linear rate on either side
of the threshold, without an asymptotic Taylor expansion. -/
noncomputable section
open Set Real
namespace Juntas.Decoding
variable {q : ℕ} {δ x : ℝ}

def Critical (q : ℕ) (δ : ℝ) :=
  0 < δ ∧ δ < 1/2 ∧ qaryEntropy q δ = log q / 2

def entropySlope (q : ℕ) := qaryEntropy q (1/2) - log q / 2

theorem slope_positive (hq : 2 ≤ q) : 0 < entropySlope q := by
  have hh : (2:ℝ) ≤ q := by exact_mod_cast hq
  have he : log (q:ℝ) < log ((q-1:ℝ)*(2:ℝ)^2) :=
    log_lt_log (by linarith) (by linarith)
  rw [log_mul (by linarith) (by norm_num),log_pow] at he
  rw [entropySlope,qaryEntropy,one_div,binEntropy_two_inv]
  push_cast at *
  linarith

theorem critical_exists (hq : 2 ≤ q) : ∃ δ, Critical q δ := by
  have hh : 0 < log (q:ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  have hu := slope_positive hq
  unfold entropySlope at hu
  have hm : log q / 2 ∈ Icc (qaryEntropy q 0) (qaryEntropy q (1/2)) :=
    ⟨by simp; linarith,by linarith⟩
  obtain ⟨x,⟨hx,hy⟩,he⟩ :=
    intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) qaryEntropy_continuous.continuousOn hm
  refine ⟨x,lt_of_le_of_ne hx ?_,lt_of_le_of_ne hy ?_,he⟩
  · rintro rfl
    rw [qaryEntropy_zero] at he
    linarith
  rintro rfl
  linarith

theorem half_range (hq : 2 ≤ q) : 1/2 ≤ 1-1/(q:ℝ) := by
  have hh : (2:ℝ) ≤ q := by exact_mod_cast hq
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hh]

theorem Critical.unique (h : Critical q δ) (hq : 2 ≤ q)
    (hx : 0 < x) (hx' : x < 1 - 1/(q:ℝ)) (he : qaryEntropy q x / log q = 1/2) :
    x = δ := by
  apply (qaryEntropy_strictMonoOn hq).injOn ⟨hx.le,hx'.le⟩
    ⟨h.1.le,h.2.1.le.trans (half_range hq)⟩
  rw [h.2.2]
  have hh : 0 < log (q:ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  rw [div_eq_iff hh.ne'] at he
  linarith

theorem chord {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    (c-b)*qaryEntropy q a + (b-a)*qaryEntropy q c ≤ (c-a)*qaryEntropy q b := by
  by_cases h : a = c
  · have h' : a = b := by linarith
    rw [← h,← h']
    simp
  have hp : 0 < c-a := sub_pos.mpr (lt_of_le_of_ne (hab.trans hbc) h)
  have he := (strictConcaveOn_qaryEntropy (q := q)).concaveOn.2
    (show a ∈ Icc (0:ℝ) 1 from ⟨ha,by linarith⟩) (show c ∈ Icc (0:ℝ) 1 from
      ⟨by linarith,hc⟩)
    (div_nonneg (sub_nonneg.mpr hbc) hp.le)
    (div_nonneg (sub_nonneg.mpr hab) hp.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at he
  rw [show (c-b)/(c-a)*a + (b-a)/(c-a)*c = b by field_simp; ring] at he
  field_simp at he
  linarith

theorem Critical.left (h : Critical q δ) (hq : 2 ≤ q) (hx : 0 ≤ x) (hxd : x ≤ δ) :
    qaryEntropy q x ≤ log q / 2 - entropySlope q * (δ-x) := by
  have hu := chord (q := q) hx hxd h.2.1.le (by norm_num)
  have hs := mul_nonneg (slope_positive hq).le (sub_nonneg.mpr hxd)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h.2.1)
  rw [h.2.2] at hu
  have hh := mul_nonneg hs (by linarith [h.1] : 0 ≤ 1-(1/2-δ))
  unfold entropySlope at *
  linarith only [hu,hh]

theorem Critical.right (h : Critical q δ) (hq : 2 ≤ q) (hxd : δ ≤ x) (hx : x ≤ 1/2) :
    log q / 2 + entropySlope q * (x-δ) ≤ qaryEntropy q x := by
  have hu := chord (q := q) h.1.le hxd hx (by norm_num)
  have hs := mul_nonneg (slope_positive hq).le (sub_nonneg.mpr hxd)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h.2.1)
  rw [h.2.2] at hu
  have hh := mul_nonneg hs (by linarith [h.1] : 0 ≤ 1-(1/2-δ))
  unfold entropySlope at *
  linarith only [hu,hh]

end Juntas.Decoding
