import Mathlib.Data.Nat.Log
import LeanPapers.LowRankCuts.BoostingProbability

/-!
Explicit block sizes and logarithmic amplification for the outer loop of
Theorems 1.1 and 2.2. The weak sweep is the supplied subroutine.
-/

namespace LeanPapers.LowRankCuts

noncomputable section

def boostCap (η : ℝ) : ℕ := ⌈4 / η ^ 2⌉₊ + 1

def logarithmicBoostParameters (η : ℝ) : BoostParameters :=
  let M := boostCap η
  let A := Nat.log 2 (6 * M) + 1
  {
    step := η
    weakCalls := A
    blockSize := ⌈64 / (η / 2) ^ 2⌉₊ + 1
    blocks := 2 * (Nat.log 2 (6 * M * (A + 1)) + 1)
  }

theorem geometric_failure_at_logarithmic_count {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    {n : ℕ} (hn : 0 < n) : p ^ (Nat.log 2 n + 1) ≤ 1 / (n : ℝ) := by
  have hc : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) n).le
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (1 / 2 : ℝ) ^ (Nat.log 2 n + 1) := pow_le_pow_left₀ hp hp' _
    _ = 1 / (2 : ℝ) ^ (Nat.log 2 n + 1) := by rw [div_pow, one_pow]
    _ ≤ _ := one_div_le_one_div_of_le hpos hc

theorem logarithmicBoostParameters_budget (η : ℝ) :
    let cfg := logarithmicBoostParameters η
    (boostCap η : ℝ) * ((1 / 4 : ℝ) ^ cfg.weakCalls +
      (cfg.weakCalls + 1 : ℝ) * (19 / 32 : ℝ) ^ cfg.blocks) ≤ 1 / 3 := by
  let M := boostCap η
  let A := Nat.log 2 (6 * M) + 1
  let n := 6 * M * (A + 1)
  have hM : 0 < M := by dsimp [M, boostCap]; omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hn : 0 < n := by dsimp [n]; positivity
  have hweak : (1 / 4 : ℝ) ^ A ≤ 1 / (6 * (M : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      geometric_failure_at_logarithmic_count (p := 1 / 4) (by norm_num) (by norm_num)
        (show 0 < 6 * M by positivity)
  have hvalidation : (19 / 32 : ℝ) ^ (2 * (Nat.log 2 n + 1)) ≤ 1 / (n : ℝ) := by
    rw [pow_mul]
    exact geometric_failure_at_logarithmic_count (p := (19 / 32) ^ 2) (by norm_num) (by norm_num) hn
  have hvalidation' : ((A : ℝ) + 1) * (19 / 32 : ℝ) ^ (2 * (Nat.log 2 n + 1)) ≤ 1 / (6 * M) := by
    have h := mul_le_mul_of_nonneg_left hvalidation (show 0 ≤ (A : ℝ) + 1 by positivity)
    have hs : ((A : ℝ) + 1) * (1 / (n : ℝ)) = 1 / (6 * (M : ℝ)) := by
      dsimp [n]
      push_cast
      field_simp
    have ht : (1 : ℝ) / (6 * M) = 1 / (6 * (M : ℝ)) := rfl
    rwa [hs, ← ht] at h
  change (M : ℝ) * ((1 / 4 : ℝ) ^ A + ((A : ℝ) + 1) *
    (19 / 32 : ℝ) ^ (2 * (Nat.log 2 n + 1))) ≤ 1 / 3
  refine (mul_le_mul_of_nonneg_left (add_le_add hweak hvalidation') hM'.le).trans_eq ?_
  field_simp
  ring

def agnosticBoostStep (ε : ℝ) : ℝ := (ε / 8) ^ 2 / 2048

theorem agnosticBoost_finite_probability {Ω Seed : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype Seed] [Nonempty Seed]
    (weak : WeakSearch Ω Seed) (hweakBound : ∀ g ω, IsBounded g → IsBounded (weak g ω))
    (C : Set (Ω → ℝ)) (hC : ∀ c ∈ C, IsBounded c) (hC₀ : C.Nonempty)
    (f : Ω → ℝ) (hf : IsBounded f) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hsearch : ∀ g, IsBounded g → (∃ c ∈ C, ε / 8 ≤ correlation g c) →
      eventMass (fun ω => correlation g (weak g ω) < (ε / 8) ^ 2 / 64) ≤ 1 / 4) :
    let η := agnosticBoostStep ε
    let cfg := logarithmicBoostParameters η
    2 / 3 ≤ eventMass (fun z =>
      signedError f (boostPredict cfg weak f (boostCap η) z) ≤ sInf (signedError f '' C) + ε) := by
  let γ := ε / 8
  let β := γ ^ 2 / 64
  let η := agnosticBoostStep ε
  let cfg := logarithmicBoostParameters η
  have hη : 0 < cfg.step := by dsimp [cfg, logarithmicBoostParameters, η, agnosticBoostStep]; positivity
  have hηβ : 9 * cfg.step / 4 ≤ β := by
    dsimp [cfg, logarithmicBoostParameters, η, agnosticBoostStep, β, γ]
    nlinarith [sq_nonneg ε]
  have hηγ : 9 * cfg.step / 4 ≤ γ := by
    have hγ : 0 ≤ γ := by dsimp [γ]; positivity
    have hγ' : γ ≤ 1 := by dsimp [γ]; linarith
    have hb : β ≤ γ := by
      dsimp [β]
      nlinarith [mul_nonneg hγ (sub_nonneg.mpr hγ')]
    exact hηβ.trans hb
  have hm : 0 < cfg.blockSize := by dsimp [cfg, logarithmicBoostParameters]; omega
  have hb : 0 < cfg.blocks := by dsimp [cfg, logarithmicBoostParameters]; omega
  have hsize : 64 / (cfg.step / 2) ^ 2 ≤ (cfg.blockSize : ℝ) := by
    have h : 64 / (η / 2) ^ 2 ≤ (↑⌈64 / (η / 2) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [cfg, logarithmicBoostParameters]
    push_cast
    linarith
  have hr : 4 / cfg.step ^ 2 < (boostCap η : ℝ) := by
    have h : 4 / η ^ 2 ≤ (↑⌈4 / η ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [cfg, logarithmicBoostParameters, boostCap]
    push_cast
    linarith
  have hs := boostPredict_success cfg weak hweakBound C hC f hf hsearch hη hηγ hηβ hm hb hsize
    (boostCap η) hr (logarithmicBoostParameters_budget η)
  have hγbound : 2 * γ ≤ ε := by dsimp [γ]; linarith
  refine hs.trans (eventMass_mono fun z hz => ?_)
  exact signedError_le_inf_add hC₀ (fun c hc => (hz c hc).trans (add_le_add_right hγbound _))

/-- Finite probability form of the halfspace result given the randomized
low-rank weak-sweep guarantee. -/
theorem halfspaces_boost_probability {n : ℕ} {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (hn : 0 < n) (order : Equiv.Perm (Fin n)) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (weak : WeakSearch (Cube (Fin n)) Seed)
    (hweakBound : ∀ g ω, IsBounded g → IsBounded (weak g ω))
    (f : Cube (Fin n) → ℝ) (hf : IsSigned f)
    (hsearch : ∀ g, IsBounded g →
      (∃ c : Cube (Fin n) → ℝ, IsSigned c ∧
        HasLowRankCuts order c (⌈4 / (ε / (128 * (n : ℝ))) ^ 2⌉₊ + 1) (ε / (128 * (n : ℝ))) ∧
        ε / 8 ≤ correlation g c) →
      eventMass (fun ω => correlation g (weak g ω) < (ε / 8) ^ 2 / 64) ≤ 1 / 4) :
    let η := agnosticBoostStep ε
    let cfg := logarithmicBoostParameters η
    2 / 3 ≤ eventMass (fun z =>
      signedError f (boostPredict cfg weak f (boostCap η) z) ≤
        sInf (signedError f '' halfspaceClass n) + ε) := by
  have hnonempty : (halfspaceClass n).Nonempty :=
    ⟨halfspace (fun _ => 0) 0, _, 0, rfl⟩
  have hC (c : Cube (Fin n) → ℝ) (hc : c ∈ halfspaceClass n) : IsSigned c := by
    obtain ⟨w, θ, rfl⟩ := hc
    exact signed_isSigned _
  apply agnosticBoost_finite_probability weak hweakBound _ (fun c hc => (hC c hc).isBounded)
    hnonempty f hf.isBounded hε hε'
  intro g hg hex
  obtain ⟨c, hc, he⟩ := hex
  have hs := hC c hc
  obtain ⟨w, θ, rfl⟩ := hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact hsearch g hg ⟨halfspace w θ, hs, halfspace_lowRankCuts order w θ _ (by positivity), he⟩

end

end LeanPapers.LowRankCuts
