import LeanPapers.LowRankCuts.LocalBlockerSpectralLearner

/-! Explicit polynomial growth for the rational E.2 Walsh budget. -/

namespace LeanPapers.LowRankCuts

/-- For fixed local blocker budgets, the rational Walsh cap is polynomial
in class size and the inverse of the requested tolerance. -/
theorem localBlockerRationalWalshBudget_polynomial (s a b : ℕ) {τ L : ℚ}
    (hτ : 0 < τ) (hL : 1 ≤ L) (hInv : τ⁻¹ ≤ L) :
    let K := (2:ℕ)^b*b*a
    localBlockerRationalWalshBudget s a b τ ≤
      (1+6*(128:ℚ)^K)*((s:ℚ)+1)^(a+(2*a+1)*K)*L^(2*K) := by
  let K := (2:ℕ)^b*b*a
  let U := (s:ℚ)+1
  let N := 3*U^a
  let Z := max 1 ((2+2*N)^2*(s:ℚ)/τ^2)
  let W := U^(2*a+1)*L^2
  let M := U^(a+(2*a+1)*K)*L^(2*K)
  change 1+2*N*(2*Z)^K ≤ (1+6*(128:ℚ)^K)*U^(a+(2*a+1)*K)*L^(2*K)
  have hU : 1 ≤ U := by dsimp [U]; linarith [Nat.cast_nonneg (α := ℚ) s]
  have hU₀ : 0 ≤ U := (by norm_num : (0:ℚ) ≤ 1).trans hU
  have hL₀ : 0 ≤ L := (by norm_num : (0:ℚ) ≤ 1).trans hL
  have hUa : 1 ≤ U^a := one_le_pow₀ hU
  have hQ : 2+2*N ≤ 8*U^a := by dsimp [N]; linarith
  have hQ₀ : 0 ≤ 2+2*N := by dsimp [N]; positivity
  have hFactor : U^(2*a+1) = (U^a)^2*U := by
    rw [show 2*a+1 = a*2+1 by omega,pow_succ,pow_mul]
  have hW : 1 ≤ W := by
    dsimp only [W]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU) (one_le_pow₀ hL)
  have hM : 1 ≤ M := by
    dsimp only [M]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU) (one_le_pow₀ hL)
  have hDiv : (2+2*N)^2*(s:ℚ)/τ^2 ≤ 64*W := calc
    _ = ((2+2*N)^2*(s:ℚ))*(τ⁻¹)^2 := by rw [div_eq_mul_inv,inv_pow]
    _ ≤ (((8*U^a)^2)*U)*L^2 :=
      mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ hQ₀ hQ 2) (by dsimp [U]; linarith)
          (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hInv 2) (by positivity) (by positivity)
    _ = _ := by dsimp only [W]; rw [hFactor]; ring
  have hZ : Z ≤ 64*W := max_le (by linarith) hDiv
  have hZ₀ : 0 ≤ Z := (by norm_num : (0:ℚ) ≤ 1).trans (le_max_left _ _)
  have hPower : (2*Z)^K ≤ (128*W)^K :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ 1+2*N*(128*W)^K :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hPower (by dsimp [N]; positivity))
    _ = 1+(6*(128:ℚ)^K)*M := by
      dsimp only [N,W,M]
      simp only [mul_pow,pow_mul,pow_add]
      ring
    _ ≤ M+(6*(128:ℚ)^K)*M := add_le_add hM le_rfl
    _ = _ := by dsimp only [M]; ring

/-- The executable rank input is polynomially bounded in the class size and
the reciprocal slice tolerance for fixed blocker budgets. -/
theorem localBlockerLearnerRank_polynomial_of_inverse {n s a b : ℕ} {ε L : ℚ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hInv : (localBlockerSliceTolerance n ε)⁻¹ ≤ L) :
    let K := (2:ℕ)^b*b*a
    let M := (1+6*(128:ℚ)^K)*((s:ℚ)+1)^(a+(2*a+1)*K)*L^(2*K)
    (localBlockerLearnerRank n s a b ε : ℚ) ≤ (M+1)^2*L^2+1 := by
  let τ := localBlockerSliceTolerance n ε
  let B := localBlockerRationalWalshBudget s a b τ
  let K := (2:ℕ)^b*b*a
  let M := (1+6*(128:ℚ)^K)*((s:ℚ)+1)^(a+(2*a+1)*K)*L^(2*K)
  have hτ : 0 < τ := by dsimp [τ,localBlockerSliceTolerance]; positivity
  have hB : B ≤ M := localBlockerRationalWalshBudget_polynomial s a b hτ hL hInv
  have hB₀ : 0 ≤ B := by
    unfold B localBlockerRationalWalshBudget
    dsimp only
    have hZ : ∀ z : ℚ, 0 ≤ max 1 z := fun _ => zero_le_one.trans (le_max_left _ _)
    positivity
  change (⌈(B+1)^2/τ^2⌉₊:ℚ) ≤ (M+1)^2*L^2+1
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (B+1)^2/τ^2)).le.trans ?_
  apply add_le_add _ le_rfl
  rw [div_eq_mul_inv,← inv_pow]
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (add_le_add hB le_rfl) 2)
    (pow_le_pow_left₀ (by positivity) hInv 2) (by positivity)
    (sq_nonneg _)

/-- The rank input has a polynomial bound in the dimension, class size and
inverse accuracy. Its exponents depend only on the two blocker budgets. -/
theorem localBlockerLearnerRank_polynomial {n s a b : ℕ} {ε : ℚ} (hε : 0 < ε) :
    let K := (2:ℕ)^b*b*a
    let L := 1+256*(n+1)*inverseAccuracy ε
    let M := (1+6*128^K)*(s+1)^(a+(2*a+1)*K)*L^(2*K)
    localBlockerLearnerRank n s a b ε ≤ (M+1)^2*L^2+1 := by
  let L := 1+256*(n+1)*inverseAccuracy ε
  have hL : (1:ℚ) ≤ (L:ℚ) := by
    dsimp [L]
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have hInv : (localBlockerSliceTolerance n ε)⁻¹ ≤ (L:ℚ) := by
    rw [localBlockerSliceTolerance,inv_div,div_eq_mul_inv]
    apply (mul_le_mul_of_nonneg_left (inverseAccuracy_le ε) (by positivity)).trans
    dsimp [L]
    push_cast
    linarith
  have h := localBlockerLearnerRank_polynomial_of_inverse (s := s) (a := a) (b := b) hε hL hInv
  dsimp only at h ⊢
  exact_mod_cast h

end LeanPapers.LowRankCuts
