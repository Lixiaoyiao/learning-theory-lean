import Juntas.DrawTree
import Juntas.FairSampling
import Juntas.Growth

/-! Compiling adaptive tables to fixed-length fair bit tapes.
The error is uniform over the entire script, including branches
of zero probability under an ideal table. -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace Juntas.Sampling
variable {I Y : Type} {X : I → Type} [∀ i, Fintype (X i)] [Fintype Y] {s m : ℕ}

theorem common_precision {Z : Type} [Fintype Z] (μ : Law Z) (x : Z) (d : ℕ)
    (h : Fintype.card Z ≤ s) :
    let b := precision s d
    ∃ n : Z → ℕ, (∀ i, n i ≤ 2^b) ∧
      (∀ k, comparisons n Finset.univ.toList k ≤ s) ∧
      Close (1/(2:ℝ)^d) ((Law.uniform _).map (fairTable b x n)) μ := by
  let b := precision s d
  obtain ⟨ν,hν,hh,_,_⟩ := grid_round μ x (by positivity : 0 < (2:ℕ)^b)
  obtain ⟨n,h₁,h₂,he⟩ := exact_bits hν x
  refine ⟨n,h₁,fun k => (h₂ k).trans h,?_⟩
  change Close _ ((Law.uniform _).map (fairTable b x n)) _
  rw [he]
  apply hh.symm.weaken
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hs := h.trans (Nat.le_pow_clog (by decide : 1 < 2) s)
  have hx : Fintype.card Z * 2^d ≤ 2^b := by
    apply le_trans (Nat.mul_le_mul_right _ hs)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold b precision; omega)
  exact_mod_cast hx

theorem bounded_script (μ : ∀ i, Law (X i)) (x : ∀ i, X i) (d : ℕ)
    (h : ∀ i, Fintype.card (X i) ≤ s) :
    ∃ n : ∀ i, X i → ℕ, (∀ i j, n i j ≤ 2^precision s d) ∧
      (∀ i k, comparisons (n i) Finset.univ.toList k ≤ s) ∧
      ∀ P : Script I X Y m, Close (m/(2:ℝ)^d)
        (((Law.uniform _).iid m).map (Script.run (fun i => fairTable (precision s d) (x i) (n i)) P))
        (Script.law μ P) := by
  choose n hn hc he using fun i => common_precision (μ i) (x i) d (h i)
  refine ⟨n,hn,hc,fun P => ?_⟩
  rw [Script.realized,← mul_one_div]
  exact Script.stable (by positivity) he P

theorem binary_errors {M : ℕ → ℕ} (hm : Subexp M) :
    ExpDecay (fun d => M d/(2:ℝ)^(d^2)) := by
  have hh : ExpDecay (fun d => 1/(2:ℝ)^(d^2)) := by
    refine ⟨log 2,log_pos (by norm_num),?_⟩
    filter_upwards with d
    rw [abs_of_pos (by positivity),exp_neg,mul_comm,exp_nat_mul,exp_log (by norm_num),← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow (by decide) _))
  simpa only [mul_one_div] using hh.times hm

theorem binary_errors_relative {M T : ℕ → ℕ} (hm : Subexp M) (ht : Subexp T) :
    Tendsto (fun d => (T d:ℝ)*(M d/(2:ℝ)^(d^2))) atTop (𝓝 0) :=
  ((binary_errors hm).times ht).tendsto

end Juntas.Sampling
