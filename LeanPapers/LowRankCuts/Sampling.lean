import LeanPapers.LowRankCuts.ReadDNF
import LeanPapers.LowRankCuts.WeakPrediction

/-!
Uniform independent samples and the Chebyshev block guarantee used in Appendix A.3.
The product of the finite sample spaces represents the independent random draws.
-/

namespace LeanPapers.LowRankCuts

noncomputable section

universe u

def Samples (Ω : Type u) : ℕ → Type u
  | 0 => PUnit
  | m + 1 => Ω × Samples Ω m

instance samplesFintype {Ω : Type*} [Fintype Ω] : (m : ℕ) → Fintype (Samples Ω m)
  | 0 => inferInstanceAs (Fintype PUnit)
  | m + 1 =>
    letI : Fintype (Samples Ω m) := samplesFintype m
    inferInstanceAs (Fintype (Ω × Samples Ω m))

instance samplesNonempty {Ω : Type*} [Nonempty Ω] : (m : ℕ) → Nonempty (Samples Ω m)
  | 0 => inferInstanceAs (Nonempty PUnit)
  | m + 1 =>
    letI : Nonempty (Samples Ω m) := samplesNonempty m
    inferInstanceAs (Nonempty (Ω × Samples Ω m))

def sampleSum {Ω : Type*} (f : Ω → ℝ) :
    (m : ℕ) → Samples Ω m → ℝ
  | 0, _ => 0
  | m + 1, z => f z.1 + sampleSum f m z.2

def sampleMean {Ω : Type*} (f : Ω → ℝ) (m : ℕ) (z : Samples Ω m) : ℝ :=
  sampleSum f m z / (m : ℝ)

def eventMass {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℝ := average (indicator p)

theorem sampleSum_average {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (m : ℕ) :
    average (sampleSum f m) = (m : ℝ) * average f := by
  induction m with
  | zero => simp [sampleSum, average_const]
  | succ k ih =>
    change average (fun p : Ω × Samples Ω k => f p.1 + sampleSum f k p.2) = _
    rw [average_prod]
    simp_rw [average_add, average_const, ih]
    push_cast
    ring

theorem secondMoment_sum_independent {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    [Nonempty Y] (f : X → ℝ) (g : Y → ℝ) :
    l2Sq (fun p : X × Y => f p.1 + g p.2) =
      l2Sq f + 2 * (average f * average g) + l2Sq g := by
  have h : (fun p : X × Y => (f p.1 + g p.2) ^ 2) =
      (fun p : X × Y => f p.1 ^ 2 + 2 * (f p.1 * g p.2) + g p.2 ^ 2) := by
    funext p
    ring
  unfold l2Sq
  rw [h, average_add, average_add, average_const_mul, average_prod_mul f g]
  have hleft : average (fun p : X × Y => f p.1 ^ 2) = average (fun x => f x ^ 2) := by
    rw [average_prod]
    simp only [average_const]
  have hright : average (fun p : X × Y => g p.2 ^ 2) = average (fun y => g y ^ 2) := by
    rw [average_prod]
    exact average_const (Ω := X) (average fun y : Y => g y ^ 2)
  rw [hleft, hright]

theorem sampleSum_secondMoment_centered {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hf : average f = 0) (m : ℕ) :
    l2Sq (sampleSum f m) = (m : ℝ) * l2Sq f := by
  induction m with
  | zero => simp [l2Sq, sampleSum, average_const]
  | succ k ih =>
    change l2Sq (fun p : Ω × Samples Ω k => f p.1 + sampleSum f k p.2) = _
    rw [secondMoment_sum_independent, ih, hf]
    push_cast
    ring

theorem sampleSum_centered {Ω : Type*} (f : Ω → ℝ) (a : ℝ) (m : ℕ)
    (z : Samples Ω m) :
    sampleSum (fun x => f x - a) m z = sampleSum f m z - (m : ℝ) * a := by
  induction m with
  | zero => simp [sampleSum]
  | succ k ih =>
    change f z.1 - a + sampleSum (fun x => f x - a) k z.2 =
      f z.1 + sampleSum f k z.2 - (↑(k + 1) : ℝ) * a
    rw [ih]
    push_cast
    ring

theorem sampleMean_squared_error {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {m : ℕ} (hm : 0 < m) :
    l2Sq (fun z => sampleMean f m z - average f) =
      (l2Sq f - (average f) ^ 2) / (m : ℝ) := by
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  let centered (x : Ω) := f x - average f
  have hmean : average centered = 0 := by
    unfold centered
    rw [average_sub, average_const, sub_self]
  have hvar : l2Sq centered = l2Sq f - (average f) ^ 2 := by
    have hh := l2Sq_sub_scaled f (fun _ => 1) (average f)
    simp only [mul_one, correlation, l2Sq, one_pow, average_const] at hh
    unfold centered l2Sq
    linarith
  have hp (z : Samples Ω m) :
      sampleMean f m z - average f = sampleSum centered m z / (m : ℝ) := by
    unfold sampleMean centered
    rw [sampleSum_centered]
    field_simp
  calc
    _ = (l2Sq (sampleSum centered m)) / (m : ℝ) ^ 2 := by
      unfold l2Sq
      simp_rw [hp, div_pow, div_eq_mul_inv]
      rw [average_mul_const]
    _ = _ := by rw [sampleSum_secondMoment_centered _ hmean, hvar]; field_simp

theorem eventMass_abs_exceeds {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {t : ℝ}
    (ht : 0 < t) :
    eventMass (fun z => t < |f z|) ≤ l2Sq f / t ^ 2 := by
  have ht₂ : 0 < t ^ 2 := by positivity
  rw [le_div_iff₀ ht₂, eventMass, ← average_mul_const]
  apply average_mono
  intro z
  classical
  unfold indicator
  by_cases h : t < |f z|
  · rw [if_pos h, one_mul, ← sq_abs (f z)]
    exact (sq_le_sq₀ ht.le (abs_nonneg _)).mpr h.le
  · rw [if_neg h, zero_mul]
    exact sq_nonneg _

/-- Under a unit bound on the second moment of one observation, the block
size from A.3 bounds the probability of an inaccurate block by one sixteenth. -/
theorem block_mean_failure_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hf : l2Sq f ≤ 1) {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    (hsize : 64 / t ^ 2 ≤ (m : ℝ)) :
    eventMass (fun z => t / 2 < |sampleMean f m z - average f|) ≤ 1 / 16 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht' : 0 < (t / 2) ^ 2 := by positivity
  have hbad := eventMass_abs_exceeds (fun z => sampleMean f m z - average f)
    (show 0 < t / 2 by positivity)
  rw [sampleMean_squared_error f hm] at hbad
  have hmt : 64 ≤ (m : ℝ) * t ^ 2 := (div_le_iff₀ (by positivity)).mp hsize
  refine hbad.trans ?_
  rw [div_div, div_le_iff₀ (mul_pos hm' ht')]
  nlinarith [sq_nonneg (average f)]

end

end LeanPapers.LowRankCuts
