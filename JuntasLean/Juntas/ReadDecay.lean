import Juntas.QuarterCore
import Juntas.FirstUpper
import Juntas.QueryRates

noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
variable {Q u k : ℕ} {τ : ℝ}

theorem SizeOK.read_small (h : SizeOK Q τ u k) :
    readRisk Q (population u) (height u k) k ≤ exp (-(u:ℝ)) := by
  let n := population u
  have hn : 0 < (n:ℝ) := by exact_mod_cast population_pos u
  have hu : (4:ℝ) ≤ u := by exact_mod_cast h.large
  have hk : 0 < k := by have := h.high; omega
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast (by have := h.field; omega : 0 < Q)
  have hn' : log ((n:ℝ)+1) ≤ 9*u := by
    have ht : 1 ≤ (n:ℝ) := by exact_mod_cast (population_pos u)
    have hh := log_le_log (show 0 < (n:ℝ)+1 by positivity)
      (by linarith : (n:ℝ)+1 ≤ 2*n)
    rw [log_mul (by norm_num) hn.ne'] at hh
    have he : log n ≤ 8*u := (size_sandwich u).2
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hs : log ((n+1:ℝ)*Q) ≤ 10*u := by
    rw [log_mul (by positivity) hQ.ne']
    linarith [h.coeff,le_max_right τ 4]
  have hh : 2*(k:ℝ) ≤ 16*u := by linarith [show (k:ℝ) ≤ 8*u by exact_mod_cast h.bound]
  have hd : 4096*(u:ℝ)^3 ≤ height u k := by
    exact_mod_cast (dimension_cubic h.large).trans (Nat.le_add_right _ (512*k))
  have he := (mul_le_mul_of_nonneg_right (log_field h.field)
    (show 0 ≤ (height u k:ℝ) by positivity))
  have hm := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(k:ℝ))).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
  have ht : (u:ℝ) ≤ (u:ℝ)^2 := by nlinarith
  have ht' : (u:ℝ)^2 ≤ (u:ℝ)^3 := by nlinarith
  unfold readRisk
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (relation_bound n Q (2*k))) (by positivity)) ?_
  push_cast
  rw [← log_le_iff_le_exp (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [he,hd,hm,ht,ht',hh,hu,log_le_sub_one_of_pos (by positivity : 0 < 2*(k:ℝ))]

def nBlocks (Q : ℕ) (τ : ℝ) (u k : ℕ) :=
  (height u k*(k/2)+threshold Q τ u k-1)/threshold Q τ u k

theorem SizeOK.block_count (h : SizeOK Q τ u k) :
    height u k*(k/2) ≤ nBlocks Q τ u k * threshold Q τ u k ∧
    nBlocks Q τ u k ≤ height u k*(k/2) := by
  let d := height u k*(k/2)
  let g := threshold Q τ u k
  have hp : 0 < g := h.geometry.1
  change d ≤ ((d+g-1)/g)*g ∧ (d+g-1)/g ≤ d
  constructor
  · have := Nat.mod_lt (d+g-1) hp
    have := Nat.div_add_mod' (d+g-1) g
    omega
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
  have := Nat.le_mul_of_pos_right d hp
  omega

end Juntas.Decoding
