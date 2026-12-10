import LeanPapers.LowRankCuts.DNFNormalizationValidation
import Mathlib.Data.List.OfFn

/-! End-to-end statistical reduction to the equal-width occupancy class. -/

namespace LeanPapers.LowRankCuts

open LeanPapers.DirectSums.Risk (Law)

def paddedBoolLabel {I : Type*} {w k : ℕ} (f : Cube I → Bool) (u : Cube (PaddedVariable I w k)) : Bool :=
  if (List.ofFn (fun j : Fin k => u (.inr (.inr j)))).all id then f (fun i => u (.inl i)) else false

theorem paddedBoolLabel_cast {I : Type*} {w k : ℕ} (f : Cube I → Bool) :
    bitValue ∘ paddedBoolLabel (w := w) (k := k) f = paddedLabel (bitValue ∘ f) := by
  classical
  funext u
  simp only [Function.comp_apply,paddedBoolLabel,paddedLabel]
  have h : ((List.ofFn (fun j : Fin k => u (.inr (.inr j)))).all id = true) ↔
      allGate (fun j => u (.inr (.inr j))) := by
    rw [List.all_eq_true]
    constructor
    · intro hall j
      exact hall _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    · intro hall b hb
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
      exact hall j
  by_cases hg : allGate (fun j : Fin k => u (.inr (.inr j)))
  · rw [if_pos (h.mpr hg),if_pos hg]
  · rw [if_neg (fun hb => hg (h.mp hb)),if_neg hg]
    rfl

def freezeAuxiliary {I : Type*} {w k : ℕ} (h : Cube (PaddedVariable I w k) → Bool)
    (y : Cube (Fin w)) (x : Cube I) : Bool := h (padInput x y (fun _ => true))

noncomputable section

/-- Given a successful output of the restricted learner on the simulated
labels, freezing and validating polynomially many slices transfers its risk
guarantee to the original problem. Evaluation of the output uses no labels. -/
theorem normalizedLearner_failure {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (f : Cube I → Bool) (terms : J → Conjunction I) {s : ℕ} (hSize : Fintype.card J ≤ s)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (a : ℕ) {m : ℕ} (hm : 0 < m)
    (h : Cube (PaddedVariable I (normalizationWidth s ε) (normalizationGate s)) → Bool)
    (hLearn : ∀ (c : Cube (PaddedVariable I (normalizationWidth s ε) (normalizationGate s)) → ℝ),
      EqualWidthOccupancy (s*2^normalizationWidth s ε) (normalizationWidth s ε+normalizationGate s) c →
      disagreement (bitValue ∘ paddedBoolLabel f) (bitValue ∘ h) ≤
        disagreement (bitValue ∘ paddedBoolLabel f) c + ((2:ℝ)^normalizationGate s)⁻¹*(ε/8)) :
    let p := sampleLaw (trialUniformLaw (Cube (Fin (normalizationWidth s ε)))) (a+1)
    let q := sampleLaw (trialUniformLaw (Cube I)) m
    let e := disagreement (bitValue ∘ f) (dnfSign Finset.univ (fun j => (terms j).holds))
    let weak := freezeAuxiliary h
    (p.prod q).expect (indicator (fun tape => e+ε <
      disagreement (bitValue ∘ f) (bitValue ∘ weak (validatedSlice f weak tape.1 tape.2)))) ≤
      (1-ε/6)^(a+1) + (a+1:ℝ)/((m:ℝ)*(ε/4)^2) := by
  let e := disagreement (bitValue ∘ f) (dnfSign Finset.univ (fun j => (terms j).holds))
  have hMass := normalization_goodSlices (bitValue ∘ f) terms hSize hε hε₁ (bitValue ∘ h)
    (fun c hc => by rw [← paddedBoolLabel_cast]; exact hLearn c hc)
  have hFail := validatedSlice_failure f (freezeAuxiliary h) (e := e+ε/2) (η := ε/4) (α := ε/6)
    hMass (by positivity) a hm
  have hThreshold : e+ε/2+2*(ε/4) = e+ε := by ring
  rw [hThreshold] at hFail
  exact hFail

def normalizationTrials (ε : ℝ) : ℕ := ⌈30/ε⌉₊

def normalizationValidation (ε : ℝ) : ℕ := ⌈6*((normalizationTrials ε:ℝ)+1)/(ε/4)^2⌉₊

/-- Polynomial trial and validation schedules give failure at most `1/3`
conditional on a successful restricted learner output. -/
theorem normalization_schedule_failure_third {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    0 < normalizationValidation ε ∧
    (1-ε/6)^(normalizationTrials ε+1) + ((normalizationTrials ε:ℝ)+1)/
      ((normalizationValidation ε:ℝ)*(ε/4)^2) ≤ 1/3 := by
  let a := normalizationTrials ε
  let α := ε/6
  let x := ((a:ℝ)+1)*α
  have hBase : 0 ≤ 1-α := by dsimp [α]; linarith
  have hA : 30/ε ≤ (a:ℝ) := Nat.le_ceil _
  have hX : 5 ≤ x := by
    have h := (div_le_iff₀ hε).mp hA
    dsimp [x,α]
    nlinarith
  have hBern : 1+x ≤ (1+α)^(a+1) := by
    simpa only [Nat.cast_add,Nat.cast_one,x] using
      one_add_mul_le_pow (show (-2:ℝ) ≤ α by dsimp [α]; linarith) (a+1)
  have hProd : (1-α)^(a+1)*(1+x) ≤ 1 := calc
    _ ≤ (1-α)^(a+1)*(1+α)^(a+1) := mul_le_mul_of_nonneg_left hBern (pow_nonneg hBase _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg hBase (by dsimp [α]; linarith)) (by nlinarith [sq_nonneg α])
  have hFirst : (1-α)^(a+1) ≤ 1/6 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 6)).mpr
    exact (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hBase _)).trans hProd
  let m := normalizationValidation ε
  have hM : (6*((a:ℝ)+1)/(ε/4)^2 : ℝ) ≤ m := Nat.le_ceil _
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity : (0:ℝ) < 6*((a:ℝ)+1)/(ε/4)^2)
  have hSecond : ((a:ℝ)+1)/((m:ℝ)*(ε/4)^2) ≤ 1/6 := by
    apply (div_le_iff₀ (by exact mul_pos (by exact_mod_cast hm) (by positivity))).mpr
    linarith [(div_le_iff₀ (by positivity : 0 < (ε/4)^2)).mp hM]
  exact ⟨hm,by change (1-α)^(a+1)+((a:ℝ)+1)/((m:ℝ)*(ε/4)^2) ≤ _; linarith⟩

end

end LeanPapers.LowRankCuts
