import Juntas.LogRates
import Juntas.RunningTime
import Juntas.Polynomial
import Juntas.ClassesPAC

/-! The exact entropy hypothesis of Theorem 13, including arbitrary
rates of divergence. The logarithmic statement is in bits. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.LWE

def surplus (d n k : ℕ) :=
  log (n.choose k) / log 2 - (d:ℝ)*qBits d

theorem entropy_ratio {d n k : ℕ} (h : k ≤ n) :
    (modulus d:ℝ)^d / (n.choose k:ℝ) = exp (-(surplus d n k * log 2)) := by
  have hq := NeZero.pos (modulus d)
  have h₁ := Nat.choose_pos h
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (exp_pos _))
  rw [log_div (by positivity) (by positivity),log_pow,bit_length,Nat.cast_pow,
    Nat.cast_ofNat,log_pow,log_exp,surplus,sub_mul,div_mul_cancel₀ _ hl.ne']
  ring

variable {N k n r m T : ℕ → ℕ} {c : ℝ}

theorem entropy_condition (h : ∀ᶠ d in atTop, k d ≤ N d)
    (he : Tendsto (fun d => surplus d (N d) (k d)) atTop atTop) :
    Entropy N k := by
  have hh := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (he.atTop_mul_const (log_pos (by norm_num : (1:ℝ)<2))))
  exact hh.congr' (h.mono fun _ hd => (entropy_ratio hd).symm)

theorem entropy_diverges (h : ∀ᶠ d in atTop, k d ≤ N d)
    (he : Entropy N k) : Tendsto (fun d => surplus d (N d) (k d)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  unfold Entropy at he
  filter_upwards [h,he.eventually (gt_mem_nhds (exp_pos (-(B*log 2))))] with d hd hh
  rw [entropy_ratio hd,exp_lt_exp,neg_lt_neg_iff] at hh
  exact (lt_of_mul_lt_mul_right hh (log_pos (by norm_num)).le).le

theorem poly_reduction_13 (hc : 1 ≤ c)
    (hk : ∀ᶠ d in atTop, 1 ≤ k d ∧ k d ≤ N d ∧ k d ≤ d)
    (hs : ∀ᶠ d in atTop, 9*qBits d*(N d+1) ≤ n d ∧ 9*qBits d*(k d+1) ≤ r d)
    (he : Tendsto (fun d => surplus d (N d) (k d)) atTop atTop)
    (ht : Little (fun d => log ((n d + T d:ℕ):ℝ)) (fun d => (d:ℝ)))
    (hm : ∀ᶠ d in atTop, m d ≤ T d)
    (hl : ∀ᶠ d in atTop, PAC.Passive (PAC.junta (n d) (r d)) (m d)) :
    ∀ᶠ d in atTop, SourceGap d (c^2*d) (1/3) := by
  have ha : Subexp (fun d => n d + T d) := Fast.of_log ht
  have hN : Subexp N := ha.mono (by
    filter_upwards [hs] with d hd
    have hh : N d+1 ≤ 9*qBits d*(N d+1) :=
      Nat.le_mul_of_pos_left _ (by have := qBits_pos d; omega)
    omega)
  have hM : Subexp m := ha.mono (hm.mono fun d hd => hd.trans (Nat.le_add_left _ _))
  have h := reduction_eventually hc hN hM (entropy_condition
    (hk.mono fun _ hd => hd.2.1) he) hk hs
  filter_upwards [h,hl] with d hh hp
  exact hh (hp.as_junta le_rfl)

end Juntas.LWE
