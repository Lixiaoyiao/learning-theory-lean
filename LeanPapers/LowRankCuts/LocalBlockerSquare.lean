import LeanPapers.LowRankCuts.LocalBlockerApproximation

/-! The E.2 approximation in squared error, with a dyadic precision
parameter and an explicit polynomial Walsh norm bound. -/

namespace LeanPapers.LowRankCuts

open scoped Classical

noncomputable section

private theorem blocker_rounds_geometric (b k : ℕ) :
    (1-(2:ℝ)⁻¹^b)^(2^b*k) ≤ (2:ℝ)⁻¹^k := by
  let r : ℝ := (2:ℝ)⁻¹^b
  have hr : 0 ≤ 1-r := by
    dsimp [r]
    linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ ≤ 1) (n := b)]
  have hMul : (((2^b : ℕ) : ℝ)) * (-r) = -1 := by
    dsimp [r]
    push_cast
    rw [inv_pow]
    field_simp
  have hSlice : (1-r)^(2^b) ≤ (2:ℝ)⁻¹ := calc
    _ ≤ Real.exp (-r)^(2^b) :=
      pow_le_pow_left₀ hr (by linarith [Real.add_one_le_exp (-r)]) _
    _ = Real.exp (-1) := by rw [← Real.exp_nat_mul,hMul]
    _ ≤ _ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2
        (by linarith [Real.add_one_le_exp (1:ℝ)])
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hr _) hSlice _

/-- There is an E.2 signed comparator approximant with squared error
decaying dyadically, and with a polynomial Walsh norm in the reciprocal
precision for fixed local blocker budgets. -/
theorem localBlocker_comparator_square_dyadic {n m a b : ℕ}
    (terms : Fin m → Conjunction (Fin n)) (h : LocalBlockerBudget terms a b) (k : ℕ) :
    let N := Real.exp (Real.log ((m:ℝ)+1)*a+1)
    ∃ P : Cube (Fin n) → ℝ,
      l2Sq (fun z => dnfSign Finset.univ (fun i => (terms i).holds) z - P z) ≤
        (2+2*N)^2*((m:ℝ)*(2:ℝ)⁻¹^k) ∧
      walshL1 P ≤ 1+2*N*((2:ℝ)^k)^((2:ℕ)^b*b*a) := by
  let Q := 2+2*Real.exp (Real.log ((m:ℝ)+1)*a+1)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  obtain ⟨P,hE,hW,hBound⟩ := localBlocker_comparator_approximation_with_pointwise terms h (2^b*k)
  let e : Cube (Fin n) → ℝ := fun z => dnfSign Finset.univ (fun i => (terms i).holds) z - P z
  have hApprox : l2Sq e ≤ Q^2*((m:ℝ)*(2:ℝ)⁻¹^k) := calc
    _ ≤ average (fun z => Q*|e z|) := by
      unfold l2Sq
      apply average_mono
      intro z
      rw [← sq_abs (e z),pow_two]
      exact mul_le_mul_of_nonneg_right (hBound z) (abs_nonneg _)
    _ = Q*average (fun z => |e z|) := average_const_mul _ _
    _ ≤ Q*(Q*((m:ℝ)*(1-(2:ℝ)⁻¹^b)^(2^b*k))) := mul_le_mul_of_nonneg_left hE hQ
    _ ≤ Q*(Q*((m:ℝ)*(2:ℝ)⁻¹^k)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (blocker_rounds_geometric b k) (Nat.cast_nonneg _)) hQ) hQ
    _ = _ := by ring
  refine ⟨P,hApprox,?_⟩
  have hExponent : ((2:ℝ)^(2^b*k*b))^a = ((2:ℝ)^k)^(2^b*b*a) := by
    rw [← pow_mul,← pow_mul]
    congr 1
    ac_rfl
  rw [← hExponent]
  exact hW

private theorem exists_dyadic_between {Z : ℝ} (hZ : 1 ≤ Z) :
    ∃ k : ℕ, Z ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ 2*Z := by
  have hEx : ∃ k : ℕ, Z ≤ (2:ℝ)^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt Z (by norm_num : (1:ℝ) < 2)
    exact ⟨k,hk.le⟩
  let k := Nat.find hEx
  refine ⟨k,Nat.find_spec hEx,?_⟩
  cases hk : k with
  | zero =>
    rw [pow_zero]
    linarith
  | succ j =>
    have hPrev : ¬ Z ≤ (2:ℝ)^j :=
      Nat.find_min hEx (show j < k by rw [hk]; exact Nat.lt_succ_self _)
    rw [pow_succ,mul_comm (2:ℝ) Z]
    exact mul_le_mul_of_nonneg_right (lt_of_not_ge hPrev).le (by norm_num)

def localBlockerWalshBudget (s a b : ℕ) (τ : ℝ) : ℝ :=
  let N := Real.exp (Real.log ((s:ℝ)+1)*a+1)
  let Z := max 1 ((2+2*N)^2*(s:ℝ)/τ^2)
  1+2*N*(2*Z)^((2:ℕ)^b*b*a)

theorem localBlockerWalshBudget_one_le (s a b : ℕ) (τ : ℝ) :
    1 ≤ localBlockerWalshBudget s a b τ := by
  unfold localBlockerWalshBudget
  dsimp only
  have hz : 0 ≤ max 1 ((2+2*Real.exp (Real.log ((s:ℝ)+1)*a+1))^2*(s:ℝ)/τ^2) :=
    (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  apply le_add_of_nonneg_right
  exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by norm_num) hz) _)

theorem localBlockerWalshBudget_algebraic (s a b : ℕ) (τ : ℝ) :
    let N := Real.exp 1*((s:ℝ)+1)^a
    let Z := max 1 ((2+2*N)^2*(s:ℝ)/τ^2)
    localBlockerWalshBudget s a b τ = 1+2*N*(2*Z)^((2:ℕ)^b*b*a) := by
  have hN : Real.exp (Real.log ((s:ℝ)+1)*a+1) = Real.exp 1*((s:ℝ)+1)^a := by
    rw [Real.exp_add,mul_comm (Real.log _) (a:ℝ),Real.exp_nat_mul,Real.exp_log (by positivity)]
    exact mul_comm _ _
  unfold localBlockerWalshBudget
  simp only [hN]

/-- A common Walsh budget holds for all E.2 comparators with at most s terms.
The same bound applies even if the term list is unknown. -/
theorem localBlocker_comparator_square_of_size {n m s a b : ℕ}
    (terms : Fin m → Conjunction (Fin n)) (h : LocalBlockerBudget terms a b) (hms : m ≤ s)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ P : Cube (Fin n) → ℝ,
      l2Sq (fun z => dnfSign Finset.univ (fun i => (terms i).holds) z - P z) ≤ ζ^2 ∧
      walshL1 P ≤ localBlockerWalshBudget s a b ζ := by
  let N (u : ℕ) := Real.exp (Real.log ((u:ℝ)+1)*a+1)
  let Q := 2+2*N s
  let Z := max 1 (Q^2*(s:ℝ)/ζ^2)
  have hZ : 1 ≤ Z := le_max_left _ _
  obtain ⟨k,hLow,hHigh⟩ := exists_dyadic_between hZ
  have hN : N m ≤ N s := by
    unfold N
    apply Real.exp_le_exp.mpr
    have hlog : Real.log ((m:ℝ)+1) ≤ Real.log ((s:ℝ)+1) :=
      Real.log_le_log (by positivity) (add_le_add (by exact_mod_cast hms) le_rfl)
    exact add_le_add (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg a)) le_rfl
  have hQ : 2+2*N m ≤ Q := by dsimp [Q]; linarith
  have hSQ : (2+2*N m)^2 ≤ Q^2 :=
    pow_le_pow_left₀ (by dsimp [N]; positivity) hQ _
  have hRatio : Q^2*(s:ℝ)/ζ^2 ≤ (2:ℝ)^k := (le_max_right _ _).trans hLow
  have hErr : Q^2*((s:ℝ)*(2:ℝ)⁻¹^k) ≤ ζ^2 := by
    rw [inv_pow,show Q^2*((s:ℝ)*((2:ℝ)^k)⁻¹) = (Q^2*(s:ℝ))/(2:ℝ)^k by
      rw [div_eq_mul_inv,mul_assoc]]
    exact (div_le_iff₀ (by positivity)).2
      (((div_le_iff₀ (by positivity)).1 hRatio).trans_eq (mul_comm _ _))
  obtain ⟨P,hApprox,hWalsh⟩ := localBlocker_comparator_square_dyadic terms h k
  refine ⟨P,?_,?_⟩
  · apply hApprox.trans (_ : (2+2*N m)^2*((m:ℝ)*(2:ℝ)⁻¹^k) ≤ ζ^2)
    exact (mul_le_mul hSQ
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hms) (by positivity))
      (by positivity) (sq_nonneg Q)).trans hErr
  · refine hWalsh.trans (?_ : 1+2*N m*((2:ℝ)^k)^((2:ℕ)^b*b*a) ≤
        1+2*N s*(2*Z)^((2:ℕ)^b*b*a))
    exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num))
      (pow_le_pow_left₀ (by positivity) hHigh _)
      (by positivity) (by dsimp [N]; positivity))

end

end LeanPapers.LowRankCuts
