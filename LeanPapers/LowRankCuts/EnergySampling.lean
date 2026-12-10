import LeanPapers.LowRankCuts.NoiseEnergy
import LeanPapers.LowRankCuts.Sampling
import LeanPapers.DirectSums.Risk.Finite

/-! Finite independent sampling for the observable energies of B.9. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

open LeanPapers.DirectSums.Risk (Law)

noncomputable section

private theorem lawExpect_add {Ω : Type*} [Fintype Ω] (p : Law Ω) (f g : Ω → ℝ) :
    p.expect (fun x => f x + g x) = p.expect f + p.expect g := by
  simp only [Law.expect, mul_add, Finset.sum_add_distrib]

private theorem lawExpect_sub {Ω : Type*} [Fintype Ω] (p : Law Ω) (f g : Ω → ℝ) :
    p.expect (fun x => f x - g x) = p.expect f - p.expect g := by
  simp only [Law.expect, mul_sub, Finset.sum_sub_distrib]

private theorem lawExpect_mul_const {Ω : Type*} [Fintype Ω] (p : Law Ω) (f : Ω → ℝ)
    (c : ℝ) : p.expect (fun x => f x * c) = p.expect f * c := by
  simp only [Law.expect, Finset.sum_mul, mul_assoc]

private theorem lawExpect_const_mul {Ω : Type*} [Fintype Ω] (p : Law Ω) (f : Ω → ℝ)
    (c : ℝ) : p.expect (fun x => c * f x) = c * p.expect f := by
  simp only [Law.expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

private theorem lawExpect_prod_mul {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X)
    (q : Law Y) (f : X → ℝ) (g : Y → ℝ) :
    (p.prod q).expect (fun z => f z.1 * g z.2) = p.expect f * q.expect g := by
  simp only [Law.expect, Law.prod, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset X))]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem lawExpect_prod_fst {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Law X) (q : Law Y) (f : X → ℝ) :
    (p.prod q).expect (fun z => f z.1) = p.expect f := by
  simpa only [mul_one, Law.expect_const] using lawExpect_prod_mul p q f (fun _ => 1)

private theorem lawExpect_prod_snd {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Law X) (q : Law Y) (g : Y → ℝ) :
    (p.prod q).expect (fun z => g z.2) = q.expect g := by
  simpa only [one_mul, Law.expect_const] using lawExpect_prod_mul p q (fun _ => 1) g

/-- Independent draws from an arbitrary finite law, on the same sample type
as the uniform estimates in Appendix A. -/
def sampleLaw {Ω : Type*} [Fintype Ω] (p : Law Ω) : (m : ℕ) → Law (Samples Ω m)
  | 0 => Law.point PUnit.unit
  | m+1 => p.prod (sampleLaw p m)

private theorem lawSampleSum_centered_square {Ω : Type*} [Fintype Ω] (p : Law Ω)
    (f : Ω → ℝ) (hf : p.expect f = 0) (m : ℕ) :
    (sampleLaw p m).expect (fun z => sampleSum f m z ^ 2) =
      (m : ℝ) * p.expect (fun x => f x ^ 2) := by
  induction m with
  | zero => simp [sampleSum]
  | succ m ih =>
    change (p.prod (sampleLaw p m)).expect
      (fun z => (f z.1 + sampleSum f m z.2)^2) = _
    have he : (fun z : Ω × Samples Ω m => (f z.1 + sampleSum f m z.2)^2) =
        (fun z => f z.1^2 + 2*(f z.1 * sampleSum f m z.2) + (sampleSum f m z.2)^2) := by
      funext z
      ring
    rw [he, lawExpect_add, lawExpect_add, lawExpect_const_mul, lawExpect_prod_mul,
      lawExpect_prod_fst p (sampleLaw p m) (fun x => f x^2),
      lawExpect_prod_snd p (sampleLaw p m) (fun z => sampleSum f m z^2), ih, hf]
    push_cast
    ring

/-- Weighted Chebyshev for independent bounded observations. -/
theorem sampleLaw_mean_bad_le {Ω : Type*} [Fintype Ω] (p : Law Ω) (f : Ω → ℝ)
    (hf : IsBounded f) {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    (sampleLaw p m).expect (indicator (fun z => η < |sampleMean f m z - p.expect f|)) ≤
      1 / ((m : ℝ) * η^2) := by
  let μ := p.expect f
  let centered (x : Ω) := f x - μ
  have hmean : p.expect centered = 0 := by
    unfold centered
    rw [lawExpect_sub, Law.expect_const]
    simp [μ]
  have hvar : p.expect (fun x => centered x ^ 2) ≤ 1 := by
    have he : (fun x => centered x ^ 2) = (fun x => f x ^ 2 - (2*μ)*f x + μ^2) := by
      funext x
      unfold centered
      ring
    rw [he, lawExpect_add, lawExpect_sub, lawExpect_const_mul, Law.expect_const]
    have hh : p.expect (fun x => f x ^ 2) ≤ 1 :=
      p.expect_le_one _ (fun x => by
        rw [← sq_abs]
        simpa only [one_pow] using (sq_le_sq₀ (abs_nonneg (f x)) zero_le_one).2 (hf x))
    change _ ≤ (1 : ℝ)
    change p.expect (fun x => f x ^ 2) - (2 * μ) * μ + μ^2 ≤ 1
    nlinarith [sq_nonneg μ]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have heq (z : Samples Ω m) : sampleMean f m z - μ = sampleSum centered m z / m := by
    unfold sampleMean centered
    rw [sampleSum_centered]
    field_simp
  have hsq : (sampleLaw p m).expect (fun z => (sampleMean f m z - μ)^2) ≤ 1/(m : ℝ) := by
    simp_rw [heq, div_pow, div_eq_mul_inv]
    rw [lawExpect_mul_const, lawSampleSum_centered_square p centered hmean]
    calc
      _ ≤ ((m : ℝ) * 1) * (((m : ℝ)^2)⁻¹) := by gcongr
      _ = _ := by field_simp
  rw [div_mul_eq_div_div, le_div_iff₀ (by positivity : 0 < η^2)]
  rw [← lawExpect_mul_const]
  refine (Law.expect_mono _ ?_).trans hsq
  intro z
  classical
  unfold indicator
  by_cases hz : η < |sampleMean f m z - μ|
  · rw [if_pos hz, one_mul, ← sq_abs (sampleMean f m z - μ)]
    exact (sq_le_sq₀ hη.le (abs_nonneg _)).2 hz.le
  · rw [if_neg hz, zero_mul]
    exact sq_nonneg _

def cubeNoiseLaw {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ)
    (h₀ : -1 ≤ α) (h₁ : α ≤ 1) : Law (I → Bool × Bool) :=
  ⟨noisePairMass α, noisePairMass_nonneg h₀ h₁, noisePairMass_sum α⟩

def energyObservation {I : Type*} (f : Cube I → ℝ) (p : I → Bool × Bool) : ℝ :=
  f (fun i => (p i).1) * f (fun i => (p i).2)

theorem energyObservation_bounded {I : Type*} {f : Cube I → ℝ} (hf : IsBounded f) :
    IsBounded (energyObservation f) := by
  intro p
  unfold energyObservation
  rw [abs_mul]
  exact (mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem energyObservation_expect {I : Type*} [Fintype I] [DecidableEq I] {α : ℝ}
    (h₀ : -1 ≤ α) (h₁ : α ≤ 1) (f : Cube I → ℝ) :
    (cubeNoiseLaw α h₀ h₁).expect (energyObservation f) = noiseCorrelation α f f := by
  simp only [Law.expect, cubeNoiseLaw, energyObservation, noiseCorrelation, mul_assoc]

/-- Joint confidence for many bounded measurements on the same tape.
Independence is used for the draws, and estimates may share draws. -/
theorem sampleLaw_joint_bad_le {Ω Q : Type*} [Fintype Ω] [Fintype Q]
    (p : Law Ω) (f : Q → Ω → ℝ) (hf : ∀ q, IsBounded (f q))
    {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    (sampleLaw p m).expect (indicator (fun z => ∃ q, η < |sampleMean (f q) m z - p.expect (f q)|)) ≤
      (Fintype.card Q : ℝ) / ((m : ℝ) * η^2) := by
  classical
  let bad (q : Q) (z : Samples Ω m) := η < |sampleMean (f q) m z - p.expect (f q)|
  have hp (z : Samples Ω m) : indicator (fun z => ∃ q, bad q z) z ≤ ∑ q, indicator (bad q) z := by
    by_cases hz : ∃ q, bad q z
    · obtain ⟨q, hq⟩ := hz
      have hh : ∃ q, bad q z := ⟨q, hq⟩
      have hsum : indicator (bad q) z ≤ ∑ i, indicator (bad i) z :=
        Finset.single_le_sum (f := fun i => indicator (bad i) z)
          (fun i _ => by
            change 0 ≤ indicator (bad i) z
            unfold indicator
            split <;> norm_num) (Finset.mem_univ q)
      simpa [indicator, hq, hh] using hsum
    · rw [indicator, if_neg hz]
      exact Finset.sum_nonneg (fun q _ => by unfold indicator; split <;> norm_num)
  refine ((sampleLaw p m).expect_mono hp).trans ?_
  rw [Law.expect_sum]
  calc
    _ ≤ ∑ _q : Q, 1/((m : ℝ)*η^2) :=
      Finset.sum_le_sum (fun q _ => sampleLaw_mean_bad_le p (f q) (hf q) hm hη)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

theorem vertices_joint_energy_confidence {I : Type*} [Fintype I] [DecidableEq I]
    {α : ℝ} (h₀ : -1 ≤ α) (h₁ : α ≤ 1) {f : Cube I → ℝ} (hf : IsBounded f)
    {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    (sampleLaw (cubeNoiseLaw α h₀ h₁) m).expect (indicator (fun z =>
      ∃ i, η < |sampleMean (energyObservation (queryDerivative i f)) m z - vertexEnergy α f i|)) ≤
      (Fintype.card I : ℝ) / ((m : ℝ) * η^2) := by
  have he (i : I) :
      (cubeNoiseLaw α h₀ h₁).expect (energyObservation (queryDerivative i f)) = vertexEnergy α f i :=
    (energyObservation_expect h₀ h₁ _).trans (noiseCorrelation_queryDerivative α f i)
  simpa only [he] using sampleLaw_joint_bad_le (cubeNoiseLaw α h₀ h₁)
    (fun i => energyObservation (queryDerivative i f))
    (fun i => energyObservation_bounded (queryDerivative_bounded i hf)) hm hη

theorem pairs_joint_energy_confidence {I : Type*} [Fintype I] [DecidableEq I]
    {α : ℝ} (h₀ : -1 ≤ α) (h₁ : α ≤ 1) {f : Cube I → ℝ} (hf : IsBounded f)
    {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    (sampleLaw (cubeNoiseLaw α h₀ h₁) m).expect (indicator (fun z =>
      ∃ p : I × I, η <
        |sampleMean (energyObservation (queryDerivative p.1 (queryDerivative p.2 f))) m z -
          pairEnergy α f p.1 p.2|)) ≤
      (Fintype.card I : ℝ)^2 / ((m : ℝ) * η^2) := by
  have he (p : I × I) :
      (cubeNoiseLaw α h₀ h₁).expect (
        energyObservation (queryDerivative p.1 (queryDerivative p.2 f))) = pairEnergy α f p.1 p.2 :=
    (energyObservation_expect h₀ h₁ _).trans (noiseCorrelation_queryDerivative_pair α f p.1 p.2)
  simpa only [he, Fintype.card_prod, Nat.cast_mul, pow_two] using
    sampleLaw_joint_bad_le (cubeNoiseLaw α h₀ h₁)
      (fun p : I × I => energyObservation (queryDerivative p.1 (queryDerivative p.2 f)))
      (fun p => energyObservation_bounded (queryDerivative_bounded p.1
        (queryDerivative_bounded p.2 hf))) hm hη

end
end LeanPapers.LowRankCuts

