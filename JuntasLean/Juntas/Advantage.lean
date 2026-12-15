import Juntas.Validation
import Juntas.BinarySimulation

/-! Explicit statistical gaps, including the 400 and 2,000 sample tests. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas
variable {X Y H Ω : Type} [Fintype X] [Nonempty X] [Fintype Ω] [Fintype H]
  [Fintype Y] {m : ℕ} (ν : Law Ω) (eval : H → X → Ω → Bool) (A : Learner X H m)

theorem exp_le_small {x : ℝ} (h : x ≤ -12) : exp x ≤ 1/13 := by
  rw [← neg_neg x,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (-x)])

theorem validation_gap {v : ℕ} {δ : ℝ} (hv : 400 ≤ v) (hd : 0 < δ)
    (hvδ : 6 ≤ (v:ℝ)*δ^2)
    (μ : Law (Example X)) (hs : 2/3-1/100 ≤ success ν eval A μ (3/8-δ)) :
    1/2 < validation ν eval A μ v - validation ν eval A (Law.uniform _) v := by
  have h₀ : 0 < v := by omega
  have h' : (400:ℝ) ≤ v := by exact_mod_cast hv
  have ht := validation_lb ν eval A μ h₀ hd
  have hl : (2/3-1/100:ℝ) * (1 - 1/13) ≤ validation ν eval A μ v := by
    refine le_trans (mul_le_mul hs ?_ (by norm_num) (by linarith)) ht
    exact sub_le_sub_left (exp_le_small (by ring_nf; linarith)) _
  have hu := (validation_null ν eval A h₀).trans (exp_le_small (by linarith))
  linarith

def sourceTest (K : Y → Law (Example X)) (v : ℕ) (x : Fin (m+v) → Y) : ℝ :=
  (Law.piLaw fun i => K (x i)).mean (validator ν eval A v)

omit [Nonempty X] [Fintype Y] in
theorem source_test (K : Y → Law (Example X)) (v : ℕ) :
    Test (sourceTest ν eval A K v) :=
  fun _ => Law.test_mean _ (validator_test _ _ _ _)

omit [Nonempty X] in
theorem source_mean (K : Y → Law (Example X)) (v : ℕ) (μ : Law Y) :
    (μ.iid (m+v)).mean (sourceTest ν eval A K v) = validation ν eval A (μ.bind K) v := by
  rw [← validator_mean,Law.iid_bind,Law.mean_bind]
  rfl

theorem transfer_gap {v : ℕ} {δ ε : ℝ} (hv : 400 ≤ v) (hd : 0 < δ)
    (hvδ : 6 ≤ (v:ℝ)*δ^2) (K : Y → Law (Example X)) (P N : Law Y)
    (μ : Law (Example X)) (hn : N.bind K = Law.uniform _)
    (hp : Close ε ((P.bind K).iid (m+v)) (μ.iid (m+v)))
    (hs : 2/3-1/100 ≤ success ν eval A μ (3/8-δ)) :
    1/2 - ε < (P.iid (m+v)).mean (sourceTest ν eval A K v) -
      (N.iid (m+v)).mean (sourceTest ν eval A K v) := by
  rw [source_mean,source_mean,hn]
  have ht := hp _ (validator_test ν eval A v)
  rw [validator_mean,validator_mean,abs_le] at ht
  linarith [validation_gap ν eval A hv hd hvδ μ hs]


section Binary
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (evaluate : H → BinaryInput ι J → Ω → Bool)
    (learn : Learner (BinaryInput ι J) H m)

/-- A *single* bounded test of grouped public source rows works for
every secret satisfying the success bound. In particular, the test
does not receive that secret as advice. -/
theorem binary_gap (ho : oddSize ι)
    (hd : (2:ℝ)^Fintype.card ι * (Fintype.card ι * η) < 1/2)
    {v : ℕ} {δ : ℝ} (hv : 400 ≤ v) (hd' : 0 < δ) (hvδ : 6 ≤ (v:ℝ)*δ^2) :
    ∃ K : BinaryInput ι J → Law (Example (BinaryInput ι J)),
      Test (sourceTest ν evaluate learn K v) ∧
      ∀ S : Finset J, 2/3-1/100 ≤ success ν evaluate learn (cleanRows S) (3/8-δ) →
      1/2 - (m+v : ℕ) * binaryLoss (Fintype.card ι) η <
        ((plantedRows S (errors ι η h₀ h₁)).iid (m+v)).mean
          (sourceTest ν evaluate learn K v) -
        ((Law.uniform _).iid (m+v)).mean (sourceTest ν evaluate learn K v) := by
  obtain ⟨K,hk,hs⟩ := binary_simulator (J := J) h₀ h₁ ho hd
  refine ⟨K,source_test _ _ _ _ _,?_⟩
  intro S h
  exact transfer_gap ν evaluate learn hv hd' hvδ K _ _ _ hk (hs S (m+v)) h

end Binary
end Juntas
