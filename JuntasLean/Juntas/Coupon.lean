import Juntas.Recovery
import Juntas.Probability
import Mathlib.Algebra.Order.Ring.Pow

/-! Theorem 7, statistical and membership-query bounds. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

/-- Missing one atom of probability at least 1/d in d independent trials. -/
theorem miss_block {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 1/(d:ℝ) ≤ p) (hp' : p ≤ 1) :
    (1-p)^d ≤ 1/2 := by
  have he : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : 0 ≤ p := (by positivity : (0:ℝ) ≤ 1 / d).trans hp
  have hh := one_add_mul_le_pow (by linarith : -2 ≤ p) d
  have hd' : 2 ≤ (1+p)^d := by
    have : 1 ≤ p*d := (div_le_iff₀ he).mp hp
    linarith
  have h0 := pow_nonneg (by linarith : (0:ℝ) ≤ 1-p) d
  have h1 : (1-p)^d * (1+p)^d ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  nlinarith

def draws (r : ℕ) := 2^r * (r+2)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem uncovered_le (S : Finset ι) {r : ℕ} (hS : S.card ≤ r) :
    mass (fun xs : Fin (draws r) → Cube ι => ¬ Covers xs S) ≤ 1/4 := by
  let P := fun (xs : Fin (draws r) → Cube ι) (z : Cube S) =>
    ∀ i, (fun l : S => xs i l) ≠ z
  have hpoint (z : Cube S) :
      mass (fun xs => P xs z) ≤ (1/2 : ℝ)^(r+2) := by
    let A := fun y : Cube ι => (fun l : S => y l) = z
    have hle : 1 / ((2^r : ℕ) : ℝ) ≤ mass A := by
      unfold A
      rw [cylinder_mass, Nat.cast_pow, Nat.cast_ofNat]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hS)
    have hneg := mass_nonneg (fun y => ¬ A y)
    rw [mass_not] at hneg
    change mass (fun xs : Fin (draws r) → Cube ι => ∀ i, ¬ A (xs i)) ≤ _
    rw [mass_all (fun y => ¬ A y) (draws r),mass_not,draws,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hneg _) (miss_block (by positivity) hle (by linarith)) _
  calc
    _ ≤ mass (fun xs => ∃ z, P xs z) := by
      apply mass_mono
      intro xs hn
      unfold Covers at hn
      exact not_forall.mp hn |>.elim fun z hz => ⟨z,fun i hi => hz ⟨i,hi⟩⟩
    _ ≤ _ := mass_exists_le P
    _ ≤ ∑ _ : Cube S, (1/2 : ℝ)^(r+2) := sum_le_sum fun z _ => hpoint z
    _ = 2^S.card * (1/2 : ℝ)^(r+2) := by simp
    _ ≤ 2^r * (1/2 : ℝ)^(r+2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS) (by positivity)
    _ = 1/4 := by rw [pow_add,div_pow,one_pow]; field_simp; norm_num

/-- Before seeing the target, choose the learner. Uniform sampling is over
all length-2^r(r+2) tapes. Prediction is a function of a fresh point only. -/
theorem hybrid_exact (r : ℕ) :
    ∃ L : DiscoveryLearner ι (draws r) (r * Nat.clog 2 (Fintype.card ι)),
      ∀ f : Cube ι → Bool, IsJunta f r →
        3/4 ≤ mass (fun xs => (L xs (f ∘ xs)).run f = f) := by
  obtain ⟨L,hL⟩ := exists_discovery (ι := ι) r (draws r)
  refine ⟨L,?_⟩
  rintro f ⟨S,hr,hs⟩
  have h := uncovered_le S hr
  rw [mass_not] at h
  exact le_trans (show (3:ℝ)/4 ≤ mass (fun xs : Fin (draws r) → Cube ι => Covers xs S)
    by linarith) (mass_mono (hL f S hr hs))

end Juntas
