import Juntas.TradeLower
import Juntas.RunningTime

/-! The sparse weight grows and remains legal even if the budget
crosses the square-root threshold infinitely often. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Juntas.Trade

structure Sequence (r : ℕ → ℕ) (s : ℕ → ℝ) : Prop where
  grows : Tendsto r atTop atTop
  upper : ∀ᶠ N in atTop, 2^r N ≤ N^2
  budget : ∀ᶠ N in atTop, 1 ≤ s N

def sparse (r : ℕ → ℕ) (s : ℕ → ℝ) (N : ℕ) := weight (r N) (s N)
def learnerScale (r : ℕ → ℕ) (s : ℕ → ℝ) (N : ℕ) :=
  expense (r N) (s N) * log ((N^2:ℕ):ℝ)
def sparseScale (r : ℕ → ℕ) (s : ℕ → ℝ) (N : ℕ) := sparse r s N * log (N:ℝ)

theorem expense_le {r : ℕ} {s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    expense r s ≤ r := by
  have he : (1:ℝ) ≤ r := by exact_mod_cast hr
  apply max_le
  · exact (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
  rw [div_le_iff₀ (by linarith : 0 < s)]
  exact le_mul_of_one_le_right (by positivity) hs

theorem log_lower : 1/2 ≤ log 2 := by
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at he
  linarith

variable {r : ℕ → ℕ} {s : ℕ → ℝ} {M Q T : ℕ → ℕ}
namespace Sequence
variable (h : Sequence r s)
include h

theorem fits : ∀ᶠ N in atTop, Fits N (r N) (s N) := by
  filter_upwards [h.grows.eventually (eventually_ge_atTop (131072^2)),h.upper,
    h.budget,eventually_ge_atTop 100000] with N hr hu hs hn
  exact ⟨⟨hr,hs⟩,hn,hu⟩

theorem weight_grows : Tendsto (sparse r s) atTop atTop := by
  apply tendsto_atTop.mpr
  intro i
  filter_upwards [h.fits,h.grows.eventually (eventually_ge_atTop ((4100*i)^2))]
    with N hn hi
  have he : 4100*(i:ℝ) ≤ √(r N:ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast hi)
  have ht := (le_max_left (√(r N:ℝ)) (r N/s N)).trans hn.exponent.1
  have hl : (i:ℝ) ≤ weight (r N) (s N) := by linarith
  exact_mod_cast hl

theorem sparse_legal : ∀ᶠ N in atTop, sparse r s N ≤ Nat.log 2 N :=
  h.fits.mono (fun _ hn => hn.secret_size)

theorem sparse_large : Tendsto (sparseScale r s) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.weight_grows.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with N hw hn
  exact le_mul_of_one_le_left (log_nonneg (by exact_mod_cast hn)) (by exact_mod_cast hw)

theorem expense_to_weight :
    ∀ᶠ N in atTop, learnerScale r s N ≤ 8200*sparseScale r s N := by
  filter_upwards [h.fits,eventually_ge_atTop 1] with N hn hp
  unfold learnerScale sparseScale sparse
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hn.exponent.1
    (log_nonneg (by exact_mod_cast hp : 1 ≤ (N:ℝ)))]

theorem base_time : Fast (sparseScale r s) (fun N => N) :=
  logScale_index _ (tendsto_natCast_atTop_atTop.comp h.weight_grows)

theorem run_time (ht : Fast (learnerScale r s) T) : Fast (sparseScale r s) T :=
  ht.rescale (by norm_num : (0:ℝ) < 8200) h.expense_to_weight

theorem query_time (hq : Little (fun N => Q N) (learnerScale r s)) :
    Fast (sparseScale r s) (fun N => 2^Q N) := h.run_time (Fast.tape hq)

theorem query_count (hq : Little (fun N => Q N) (learnerScale r s)) :
    ∀ᶠ N in atTop, Q N ≤ N^2 := by
  filter_upwards [h.fits,hq (1/8) (by norm_num),eventually_ge_atTop 1] with N hn hh hp
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hp
  have hu := log_le_log (by positivity : (0:ℝ) < 2^r N)
    (by exact_mod_cast hn.relevance : (2:ℝ)^r N ≤ N^2)
  rw [log_pow,log_pow,Nat.cast_ofNat] at hu
  have hl : expense (r N) (s N) ≤ 4*N := by
    apply le_trans (expense_le (by have := hn.large; omega) hn.nontrivial)
    linarith [mul_le_mul_of_nonneg_left log_lower (Nat.cast_nonneg (α := ℝ) (r N)),
      Real.log_le_sub_one_of_pos (by linarith : 0 < (N:ℝ))]
  have ht : log ((N^2:ℕ):ℝ) ≤ 2*N := by
    rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (N:ℝ))]
  have hx := mul_le_mul hl ht (log_nonneg (by exact_mod_cast one_le_pow₀ (n := 2) hp : (1:ℝ) ≤ ((N^2:ℕ):ℝ))) (by positivity)
  unfold learnerScale at hh
  have he : (Q N:ℝ) ≤ (N:ℝ)^2 := by linarith only [hh,hx]
  exact_mod_cast he

omit h in
theorem sample_ok (hM : ∀ᶠ N in atTop, (M N:ℝ) ≤ ((N^2:ℕ):ℝ)^(s N))
    (ht : Fast (learnerScale r s) M) :
    ∀ᶠ N in atTop, AdmissibleSamples N (r N) (s N) (M N) := by
  filter_upwards [hM,ht (1/4096) (by norm_num),eventually_ge_atTop 1] with N hm hh hp
  refine ⟨hm,hh.trans_eq ?_⟩
  rw [rpow_def_of_pos (by positivity),learnerScale]
  congr 1
  ring

end Sequence
end Juntas.Trade
