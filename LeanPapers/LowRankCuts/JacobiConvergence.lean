import LeanPapers.LowRankCuts.JacobiStep
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log

/-! Convergence of the finite rational Jacobi iteration from Appendix A.3. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

variable {m : ℕ}

def rationalFullEnergy (A : Matrix (Fin m) (Fin m) ℚ) : ℚ := ∑ i, ∑ j, A i j ^ 2

theorem rationalFullEnergy_right (A Q : Matrix (Fin m) (Fin m) ℚ) (hQ : Q * Qᵀ = 1) :
    rationalFullEnergy (A * Q) = rationalFullEnergy A := by
  have hrows (i j : Fin m) : (∑ k, Q i k * Q j k) = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin m) (Fin m) ℚ => M i j) hQ
  unfold rationalFullEnergy
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ j : Fin m, ∑ i : Fin m, ∑ l : Fin m,
        (Q i j * Q l j) * (A k i * A k l) := by
      simp_rw [Matrix.mul_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ i : Fin m, ∑ l : Fin m, (∑ j, Q i j * Q l j) * (A k i * A k l) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = _ := by simp [hrows, ite_mul, pow_two]

theorem rationalFullEnergy_transpose (A : Matrix (Fin m) (Fin m) ℚ) :
    rationalFullEnergy Aᵀ = rationalFullEnergy A := by
  unfold rationalFullEnergy
  exact Finset.sum_comm

theorem rationalFullEnergy_rotate (A Q : Matrix (Fin m) (Fin m) ℚ) (hQ : Q * Qᵀ = 1) :
    rationalFullEnergy (Qᵀ * A * Q) = rationalFullEnergy A := by
  rw [rationalFullEnergy_right _ _ hQ, ← rationalFullEnergy_transpose (Qᵀ * A),
    Matrix.transpose_mul, Matrix.transpose_transpose, rationalFullEnergy_right _ _ hQ,
    rationalFullEnergy_transpose]

theorem rationalEntry_le_two {A : Matrix (Fin m) (Fin m) ℚ}
    (hA : rationalFullEnergy A ≤ 4) (i j : Fin m) : |A i j| ≤ 2 := by
  have h (k : Fin m) : 0 ≤ ∑ l : Fin m, A k l ^ 2 :=
    Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have hi : (∑ l : Fin m, A i l ^ 2) ≤ rationalFullEnergy A :=
    Finset.single_le_sum (fun k _ => h k) (Finset.mem_univ i)
  have hj : A i j ^ 2 ≤ ∑ l : Fin m, A i l ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (A i l)) (Finset.mem_univ j)
  have hs : |A i j| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hs

theorem rationalOffEnergy_nonneg (A : Matrix (Fin m) (Fin m) ℚ) : 0 ≤ rationalOffEnergy A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem rationalOffEnergy_le_full (A : Matrix (Fin m) (Fin m) ℚ) :
    rationalOffEnergy A ≤ rationalFullEnergy A := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split
  · positivity
  · rfl

theorem largestRationalPivot_none {A : Matrix (Fin m) (Fin m) ℚ}
    (h : largestRationalPivot A = none) : rationalOffEnergy A = 0 := by
  have hempty : offDiagonalPairs m = [] := List.argmax_eq_none.mp h
  have hall (i j : Fin m) : i = j := by
    by_contra hij
    have hm := (mem_offDiagonalPairs (i, j)).mpr hij
    rw [hempty] at hm
    exact List.not_mem_nil hm
  unfold rationalOffEnergy
  simp only [if_pos (hall _ _), Finset.sum_const_zero]

def rationalJacobiRound (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) (depth : ℕ) :
    Matrix (Fin m) (Fin m) ℚ :=
  if rationalOffEnergy A ≤ τ ^ 2 then 1 else
    match hpq : largestRationalPivot A with
    | none => 1
    | some (p, q) => matrixPivotRotation A depth (p := p) (q := q) (largestRationalPivot_spec hpq).1

theorem rationalJacobiRound_orthogonal (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) (depth : ℕ) :
    let Q := rationalJacobiRound A τ depth
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 := by
  dsimp only [rationalJacobiRound]
  split
  · simp
  · split
    · simp
    · exact matrixPivotRotation_orthogonal _ _ _

theorem rationalJacobiRound_contract {A : Matrix (Fin m) (Fin m) ℚ} (hA : Aᵀ = A)
    (hfull : rationalFullEnergy A ≤ 4) (hm : 0 < m) {τ : ℚ}
    (hlarge : τ ^ 2 < rationalOffEnergy A) {depth : ℕ}
    (hdepth : 32 * (1 / 2 : ℚ) ^ (depth + 1) ≤ τ / (2 * (m : ℚ))) :
    let Q := rationalJacobiRound A τ depth
    rationalOffEnergy (Qᵀ * A * Q) ≤ (1 - 1 / (m : ℚ) ^ 2) * rationalOffEnergy A := by
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  dsimp only [rationalJacobiRound]
  rw [if_neg (not_le.mpr hlarge)]
  split
  · rename_i hn
    have hz := largestRationalPivot_none hn
    rw [hz] at hlarge
    linarith [sq_nonneg τ]
  · rename_i p q hpq
    have hmax := (largestRationalPivot_spec hpq).2
    have henergy := rationalOffEnergy_le_of_maximal hmax
    have hτp : τ ≤ (m : ℚ) * |A p q| := by
      apply le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (n := 2)
      rw [mul_pow, sq_abs]
      exact hlarge.le.trans henergy
    have hδ : |A p p - A q q| ≤ 4 := (abs_sub _ _).trans (by
      linarith [rationalEntry_le_two hfull p p, rationalEntry_le_two hfull q q])
    obtain ⟨hnon, hsmall⟩ := rationalPivot_search (abs_nonneg (A p q))
      (rationalEntry_le_two hfull p q) (abs_nonneg (A p p - A q q)) hδ depth
    let f := normalizedPivot |A p q| |A p p - A q q|
    have hres : f (dyadicBracket f depth).1 ≤ |A p q| / 2 := by
      exact hsmall.trans (hdepth.trans ((div_le_iff₀ (by positivity)).mpr (by
        calc
          τ ≤ (m : ℚ) * |A p q| := hτp
          _ = _ := by ring)))
    have hs := pow_le_pow_left₀ hnon hres 2
    rw [div_pow, sq_abs] at hs
    norm_num at hs
    have hratio : rationalOffEnergy A / (m : ℚ) ^ 2 ≤ A p q ^ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using henergy)
    rw [matrixPivotRotation_energy hA]
    calc
      _ ≤ rationalOffEnergy A - rationalOffEnergy A / (m : ℚ) ^ 2 := by
        linarith [sq_nonneg (A p q)]
      _ = _ := by ring

/-- The iteration stores both the rotated matrix and the accumulated map. -/
def rationalJacobi (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) (depth : ℕ) :
    ℕ → Matrix (Fin m) (Fin m) ℚ × Matrix (Fin m) (Fin m) ℚ
  | 0 => (A, 1)
  | k + 1 =>
    let (B, U) := rationalJacobi A τ depth k
    let Q := rationalJacobiRound B τ depth
    (Qᵀ * B * Q, U * Q)

theorem rationalJacobi_spec (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) (depth rounds : ℕ) :
    let (B, U) := rationalJacobi A τ depth rounds
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ B = Uᵀ * A * U := by
  induction rounds with
  | zero => simp [rationalJacobi]
  | succ n ih =>
    let B := (rationalJacobi A τ depth n).1
    let U := (rationalJacobi A τ depth n).2
    let Q := rationalJacobiRound B τ depth
    change (U * Q)ᵀ * (U * Q) = 1 ∧ (U * Q) * (U * Q)ᵀ = 1 ∧
      Qᵀ * B * Q = (U * Q)ᵀ * A * (U * Q)
    change Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ B = Uᵀ * A * U at ih
    obtain ⟨hU, hU', hB⟩ := ih
    obtain ⟨hQ, hQ'⟩ := rationalJacobiRound_orthogonal B τ depth
    simp only [Matrix.transpose_mul]
    exact ⟨by rw [mul_assoc Qᵀ, ← mul_assoc Uᵀ, hU, one_mul, hQ],
      by rw [mul_assoc U, ← mul_assoc Q, hQ', one_mul, hU'],
      by rw [hB, ← mul_assoc, ← mul_assoc, mul_assoc _ U Q]⟩

theorem rationalJacobi_decay {A : Matrix (Fin m) (Fin m) ℚ} (hA : Aᵀ = A)
    (hfull : rationalFullEnergy A ≤ 4) (hm : 0 < m) {τ : ℚ}
    {depth : ℕ} (hdepth : 32 * (1 / 2 : ℚ) ^ (depth + 1) ≤ τ / (2 * (m : ℚ))) (rounds : ℕ) :
    rationalOffEnergy (rationalJacobi A τ depth rounds).1 ≤
      max (τ ^ 2) ((1 - 1 / (m : ℚ) ^ 2) ^ rounds * rationalOffEnergy A) := by
  have hm' : 1 ≤ (m : ℚ) := by exact_mod_cast hm
  let r : ℚ := 1 - 1 / (m : ℚ) ^ 2
  have hr : 0 ≤ r := by
    dsimp [r]
    have hs : (1 : ℚ) ≤ (m : ℚ) ^ 2 := one_le_pow₀ hm'
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  induction rounds with
  | zero => simp [rationalJacobi]
  | succ n ih =>
    let B := (rationalJacobi A τ depth n).1
    let U := (rationalJacobi A τ depth n).2
    let Q := rationalJacobiRound B τ depth
    change rationalOffEnergy (Qᵀ * B * Q) ≤ max (τ ^ 2) (r ^ (n + 1) * rationalOffEnergy A)
    change rationalOffEnergy B ≤ max (τ ^ 2) (r ^ n * rationalOffEnergy A) at ih
    by_cases hsmall : rationalOffEnergy B ≤ τ ^ 2
    · have hQ : Q = 1 := if_pos hsmall
      simpa [hQ] using hsmall.trans (le_max_left _ (r ^ (n + 1) * rationalOffEnergy A))
    · have hs := rationalJacobi_spec A τ depth n
      change Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ B = Uᵀ * A * U at hs
      have hB : Bᵀ = B := by rw [hs.2.2]; simp [Matrix.transpose_mul, hA, mul_assoc]
      have hfullB : rationalFullEnergy B ≤ 4 := by
        rw [hs.2.2, rationalFullEnergy_rotate _ _ hs.2.1]
        exact hfull
      have he : rationalOffEnergy B ≤ r ^ n * rationalOffEnergy A := by
        rcases le_max_iff.mp ih with hi | hi
        · contradiction
        · exact hi
      have hc := rationalJacobiRound_contract hB hfullB hm (lt_of_not_ge hsmall) hdepth
      apply hc.trans
      apply le_max_of_le_right
      change r * rationalOffEnergy B ≤ r ^ (n + 1) * rationalOffEnergy A
      rw [pow_succ' r n, mul_assoc]
      exact mul_le_mul_of_nonneg_left he hr

def dyadicCount (x : ℚ) : ℕ := Nat.log 2 ⌈x⌉₊ + 1

theorem dyadicCount_le (x : ℚ) : x * (1 / 2 : ℚ) ^ dyadicCount x ≤ 1 := by
  have h : x ≤ (2 : ℚ) ^ dyadicCount x := by
    apply (Nat.le_ceil x).trans
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌈x⌉₊).le
  rw [div_pow, one_pow, mul_one_div]
  exact (div_le_one (by positivity)).mpr h

private theorem jacobi_decay_half (hm : 0 < m) :
    (1 - 1 / (m : ℚ) ^ 2) ^ (m ^ 2) ≤ 1 / 2 := by
  let d : ℚ := (m : ℚ) ^ 2
  have hd : 1 ≤ d := one_le_pow₀ (by exact_mod_cast hm)
  let x : ℚ := 1 / d
  have hx : 0 < x := div_pos one_pos (by linarith)
  have hx' : x ≤ 1 := (div_le_one (by linarith)).mpr hd
  have hr : 1 - x ≤ (1 + x)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg x])
  have hmultiplication : ((m ^ 2 : ℕ) : ℚ) * x = 1 := by
    push_cast
    change d * (1 / d) = 1
    field_simp [show d ≠ 0 by linarith]
  have hb : 2 ≤ (1 + x) ^ (m ^ 2) := by
    have hbern := one_add_mul_le_pow (a := x) (by linarith) (m ^ 2)
    rw [hmultiplication] at hbern
    linarith
  change (1 - x) ^ (m ^ 2) ≤ 1 / 2
  calc
    _ ≤ (1 + x)⁻¹ ^ (m ^ 2) := pow_le_pow_left₀ (by linarith) hr _
    _ = ((1 + x) ^ (m ^ 2))⁻¹ := by rw [inv_pow]
    _ ≤ _ := by
      rw [← one_div, one_div_le_one_div (lt_of_lt_of_le (by norm_num) hb) (by norm_num)]
      exact hb

def rationalDiagonalize (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) :
    Matrix (Fin m) (Fin m) ℚ × Matrix (Fin m) (Fin m) ℚ :=
  rationalJacobi A τ (dyadicCount (64 * (m : ℚ) / τ)) (m ^ 2 * dyadicCount (4 / τ ^ 2))

/-- The returned rational map is exactly orthogonal. The squared off-diagonal
Frobenius norm of the conjugate is at most `τ ^ 2`. -/
theorem rationalDiagonalize_spec {A : Matrix (Fin m) (Fin m) ℚ}
    (hsymm : Aᵀ = A) (hfull : rationalFullEnergy A ≤ 4) (hm : 0 < m)
    {τ : ℚ} (hτ : 0 < τ) :
    let (B, U) := rationalDiagonalize A τ
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ B = Uᵀ * A * U ∧ rationalOffEnergy B ≤ τ ^ 2 := by
  dsimp only [rationalDiagonalize]
  obtain ⟨h₁, h₂, h₃⟩ := rationalJacobi_spec A τ
    (dyadicCount (64 * (m : ℚ) / τ)) (m ^ 2 * dyadicCount (4 / τ ^ 2))
  refine ⟨h₁, h₂, h₃, ?_⟩
  have hm' : 1 ≤ (m : ℚ) := by exact_mod_cast hm
  have hdepth : 32 * (1 / 2 : ℚ) ^ (dyadicCount (64 * (m : ℚ) / τ) + 1) ≤ τ / (2 * (m : ℚ)) := by
    have hb := dyadicCount_le (64 * (m : ℚ) / τ)
    rw [div_mul_eq_mul_div, div_le_one hτ] at hb
    rw [pow_succ, le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (m : ℚ) * (1 / 2 : ℚ) ^ dyadicCount (64 * (m : ℚ) / τ) by positivity]
  let r : ℚ := 1 - 1 / (m : ℚ) ^ 2
  let k := dyadicCount (4 / τ ^ 2)
  have hr : 0 ≤ r := by
    dsimp [r]
    have hs : (1 : ℚ) ≤ (m : ℚ) ^ 2 := one_le_pow₀ hm'
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  apply (rationalJacobi_decay hsymm hfull hm hdepth _).trans
  apply max_le le_rfl
  change r ^ (m ^ 2 * k) * rationalOffEnergy A ≤ τ ^ 2
  rw [pow_mul]
  have hk := pow_le_pow_left₀ (pow_nonneg hr _) (jacobi_decay_half hm) k
  have hbound := dyadicCount_le (4 / τ ^ 2)
  rw [div_mul_eq_mul_div, div_le_one (by positivity)] at hbound
  calc
    _ ≤ (1 / 2 : ℚ) ^ k * 4 := mul_le_mul hk ((rationalOffEnergy_le_full A).trans hfull)
      (rationalOffEnergy_nonneg A) (by positivity)
    _ ≤ _ := by simpa only [k, mul_comm] using hbound

end LeanPapers.LowRankCuts
