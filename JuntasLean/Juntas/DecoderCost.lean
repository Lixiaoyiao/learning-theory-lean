import Juntas.TwentyOne
import Juntas.QueryRates
import Juntas.RunningTime
import Juntas.LogScales

/-! Operation budgets for the decoding argument. We count guesses,
colorings, input slots, learner calls and predictor probes explicitly.
A fixed polynomial per branch preserves the displayed exponent. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
variable {u k m : ℕ}

def probes (u k : ℕ) := 200*bitLength u * 2^(2*juntaSize k+3)
def guesses (k : ℕ) := 2^(512*k*(k/2))
def branches (k : ℕ) := guesses k * colorTries k
def branchData (u k t m : ℕ) :=
  bitLength u + 2^(juntaSize k + 4) + t + m + 2*bitLength u*probes u k

theorem input_bits (u : ℕ) : bitLength u = 2^(8*u+10) := by
  rw [pow_add,mul_comm,bitLength,population]
  rfl

theorem input_log (u : ℕ) : Nat.log 2 (bitLength u) = 8*u+10 := by
  rw [input_bits,Nat.log_pow (by decide)]

theorem bits_tend : Tendsto bitLength atTop atTop := by
  refine tendsto_atTop_mono (fun i => ?_) tendsto_id
  rw [input_bits]
  change i ≤ _
  exact le_trans (by omega : i ≤ 8*i+10) (Nat.lt_two_pow_self).le

theorem probe_cap (u k : ℕ) : ProbeCap (bitLength u) (juntaSize k) (probes u k) := by
  have hp : 0 < bitLength u := by rw [input_bits]; positivity
  refine ⟨by unfold probes; positivity,?_⟩
  rw [probes,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (by positivity)]
  exact (log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)

theorem guess_count {K : Type} [Field K] [Fintype K] (c : Codec K) (k : ℕ) :
    Fintype.card (Fin k → Fin (k/2) → K) = guesses k := by
  rw [Fintype.card_fun,Fintype.card_fun,c.cardinal,Fintype.card_fin,Fintype.card_fin,
    ← pow_mul,← pow_mul,guesses]
  congr 1
  ring

theorem probe_simple (k : ℕ) : 2*juntaSize k + 3 ≤ 2048*k + 4 := by unfold juntaSize; omega

theorem weight_le (k : ℕ) : juntaSize k ≤ 1024*k := by unfold juntaSize; omega

variable {j : ℕ → ℕ} {T M : ℕ → ℕ}

theorem as_rate (h : Fast (fun u => scale u (j u)) T) :
    AtRate j 0 (fun u => (T u:ℝ)) := by
  intro ε he
  filter_upwards [h ε he] with u hu
  rw [abs_of_nonneg (by positivity),zero_add]
  exact hu

theorem rate_fast (h : AtRate j 0 (fun u => (T u:ℝ))) :
    Fast (fun u => scale u (j u)) T := by
  intro ε he
  filter_upwards [h ε he] with u hu
  simpa only [budget,zero_add,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (T u))] using hu

namespace Regime
variable (h : Regime j)
include h

theorem input_rate : AtRate j 0 (fun u => (bitLength u:ℝ)) := by
  simp only [bitLength,Nat.cast_mul,Nat.cast_ofNat]
  exact (h.constant (2*512)).mul_zero h.population

theorem pow_linear (a b : ℕ) :
    AtRate j 0 (fun u => ((2^(a*j u+b):ℕ):ℝ)) := by
  simp only [pow_add,pow_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have he := (linear_power (k := j) (2^a) (by positivity)).mul_zero (h.constant ((2:ℝ)^b))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using he

theorem inverse_accuracy : AtRate j 0 (fun u => ((2^(juntaSize (j u)+4):ℕ):ℝ)) := by
  apply (h.pow_linear 1024 4).le (Eventually.of_forall fun _ => by positivity)
  exact Eventually.of_forall fun _ => by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right (weight_le _) 4)

theorem probe_rate : AtRate j 0 (fun u => (probes u (j u):ℝ)) := by
  have hp := (h.pow_linear 2048 4).le
    (g := fun u => ((2^(2*juntaSize (j u)+3):ℕ):ℝ))
    (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun u => (Nat.cast_le (α := ℝ)).mpr
      (Nat.pow_le_pow_right (by decide : 0 < 2) (probe_simple (j u))))
  simp only [probes,Nat.cast_mul,Nat.cast_ofNat]
  exact ((h.constant 200).mul_zero h.input_rate).mul_zero hp

theorem color_rate : AtRate j 0 (fun u => (colorTries (j u):ℝ)) := by
  simp only [colorTries,Nat.cast_mul]
  exact (h.constant (6:ℕ)).mul_zero (by simpa only [Nat.cast_pow] using
    (linear_power (k := j) 3 (by decide)))

theorem branch_rate (ht : AtRate j 0 (fun u => (T u:ℝ)))
    (hm : AtRate j 0 (fun u => (M u:ℝ))) (p : ℕ) :
    AtRate j 0 (fun u => ((branchData u (j u) (T u) (M u)^p:ℕ):ℝ)) := by
  have he := (((h.input_rate.add h.inverse_accuracy h).add ht h).add hm h).add
    (((h.constant 2).mul_zero h.input_rate).mul_zero h.probe_rate) h
  have hu : AtRate j 0 (fun u => (branchData u (j u) (T u) (M u):ℝ)) := by
    simpa only [branchData,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using he
  exact as_rate ((rate_fast hu).pow p h.scale_tends)

end Regime
end Juntas.Decoding
