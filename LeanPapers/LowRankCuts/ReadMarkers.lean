import LeanPapers.LowRankCuts.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Complex.BigOperators

/-! The complex root-of-unity markers used only in the analysis of Claim B.11. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators ComplexConjugate

noncomputable section

theorem root_power_sum {m : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω m) (b : ℕ) :
    (∑ j : Fin m, ω ^ (b * j.val)) = if m ∣ b then (m : ℂ) else 0 := by
  classical
  simp_rw [pow_mul]
  by_cases hb : m ∣ b
  · simp [(hω.pow_eq_one_iff_dvd b).mpr hb, hb, nsmul_eq_mul]
  · rw [if_neg hb, Fin.sum_univ_eq_sum_range]
    have hne : ω ^ b - 1 ≠ 0 := sub_ne_zero.mpr
      (fun h => hb ((hω.pow_eq_one_iff_dvd b).mp h))
    have hh := geom_sum_mul (ω ^ b) m
    rw [← pow_mul, Nat.mul_comm b m, pow_mul, hω.pow_eq_one, one_pow, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right hne

private theorem geometric_quarter_le (r : ℕ) :
    (∑ a : Fin r, (1/4 : ℝ) ^ (a.val + 1)) ≤ 1/3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    change (1/4 : ℝ)^1 + (∑ a : Fin r, (1/4 : ℝ) ^ (a.val+1+1)) ≤ 1/3
    have hp (a : Fin r) : (1/4 : ℝ) ^ (a.val+1+1) =
        (1/4 : ℝ) ^ (a.val+1) * (1/4 : ℝ) := pow_succ _ _
    simp_rw [hp]
    rw [← Finset.sum_mul]
    have h := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 1/4)
    norm_num at h ⊢
    linarith

private theorem inverse_markerWeight_le (q : ℝ) (hq : 0 < q) (hq₁ : q ≤ 1) (a : ℕ) :
    (q * (4/q)^(a+1))⁻¹ ≤ (1/4 : ℝ)^(a+1) := by
  have hR : (4 : ℝ) ≤ 4/q := (le_div_iff₀ hq).mpr (by linarith)
  have hc : q * (4/q) = 4 := by field_simp
  have heq : q * (4/q)^(a+1) = 4 * (4/q)^a := by rw [pow_succ]; calc
    _ = (q * (4/q)) * (4/q)^a := by ring
    _ = _ := by rw [hc]
  have hle : (4 : ℝ)^(a+1) ≤ q * (4/q)^(a+1) := by
    rw [heq, pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hR _) (by norm_num)
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) hle

theorem conj_root_power {m : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω m)
    (hm : m ≠ 0) {a : ℕ} (ha : a ≤ m) (j : ℕ) :
    conj (ω ^ (a*j)) = ω ^ ((m-a)*j) := by
  have hone : (ω^a) * ω^(m-a) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le ha, hω.pow_eq_one]
  have hn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one hm
  have hk : (ω^a) * conj (ω^a) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow, hn]
    norm_num
  have hne : ω^a ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hone
    exact zero_ne_one hone
  have ht : conj (ω^a) = ω^(m-a) := mul_left_cancel₀ hne (hk.trans hone.symm)
  rw [pow_mul, map_pow, ht, ← pow_mul]

private def density {m : ℕ} {r : ℕ} (ω : ℂ) (c : Fin r → ℝ) (j : Fin m) : ℂ :=
  1 + ∑ a : Fin r, (c a : ℂ) *
    (ω ^ ((a.val+1)*j.val) + ω ^ ((m-(a.val+1))*j.val))

/-- The nonnegative conditional phase probabilities and unconditional moments
of the root-of-unity marker. `none` is the unselected outcome. -/
theorem exists_root_of_unity_marker (r : ℕ) (q : ℝ) (hq : 0 < q) (hq₁ : q ≤ 1) :
    ∃ (mass : Option (Fin (2*r+1)) → ℝ) (mark : Option (Fin (2*r+1)) → ℂ),
      (∀ j, 0 ≤ mass j) ∧ (∑ j, mass j) = 1 ∧
      mass none = 1 - q ∧ mark none = 0 ∧
      (∀ j, ‖mark j / ((4/q : ℝ) : ℂ)‖ ≤ 1) ∧
      ∀ b, 0 < b → b ≤ r → (∑ j, (mass j : ℂ) * mark j ^ b) = 1 := by
  classical
  let m := 2*r+1
  have hm : 0 < m := by dsimp [m]; omega
  let ω := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hnω := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one hm.ne'
  let R := 4/q
  have hR : 0 < R := by dsimp [R]; positivity
  let c (a : Fin r) := (q * R^(a.val+1))⁻¹
  have hc (a : Fin r) : 0 ≤ c a := by dsimp [c]; positivity
  have hcsum : (∑ a : Fin r, c a) ≤ 1/3 :=
    (Finset.sum_le_sum fun a _ => inverse_markerWeight_le q hq hq₁ a.val).trans
      (geometric_quarter_le r)
  let d (j : Fin m) := density ω c j
  have hd_real (j : Fin m) : (d j).im = 0 := by
    have hterm (a : Fin r) :
        ((c a : ℂ) * (ω ^ ((a.val+1)*j.val) + ω ^ ((m-(a.val+1))*j.val))).im = 0 := by
      rw [← conj_root_power hω hm.ne' (by dsimp [m]; omega) j.val]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.conj_im, add_neg_cancel, mul_zero, zero_mul, add_zero]
    simp [d, density, Complex.add_im, Complex.im_sum, hterm]
  have hd_cast (j : Fin m) : ((d j).re : ℂ) = d j := by
    apply Complex.ext <;> simp [hd_real]
  have hd_pos (j : Fin m) : 0 ≤ (d j).re := by
    have hterm (a : Fin r) :
        -2 * c a ≤ ((c a : ℂ) * (ω ^ ((a.val+1)*j.val) + ω ^ ((m-(a.val+1))*j.val))).re := by
      have hl : -1 ≤ (ω ^ ((a.val+1)*j.val)).re := by
        have := Complex.abs_re_le_norm (ω ^ ((a.val+1)*j.val))
        rw [norm_pow, hnω, one_pow] at this
        exact (abs_le.mp this).1
      have hr : -1 ≤ (ω ^ ((m-(a.val+1))*j.val)).re := by
        have := Complex.abs_re_le_norm (ω ^ ((m-(a.val+1))*j.val))
        rw [norm_pow, hnω, one_pow] at this
        exact (abs_le.mp this).1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
      nlinarith [mul_nonneg (hc a) (show 0 ≤
        (ω ^ ((a.val+1)*j.val)).re + (ω ^ ((m-(a.val+1))*j.val)).re + 2 by linarith)]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hterm a)
    rw [← Finset.mul_sum] at hsum
    simp only [d, density, Complex.add_re, Complex.one_re, Complex.re_sum]
    linarith
  have hsum (b : ℕ) :
      (∑ j : Fin m, d j * ω ^ (b*j.val)) =
      (if m ∣ b then (m : ℂ) else 0) +
        ∑ a : Fin r, (c a : ℂ) * ((if m ∣ (a.val+1+b) then (m : ℂ) else 0) +
          (if m ∣ (m-(a.val+1)+b) then (m : ℂ) else 0)) := by
    simp only [d, density, add_mul, one_mul, Finset.sum_mul, Finset.sum_add_distrib]
    rw [root_power_sum hω, Finset.sum_comm]
    apply congrArg (fun x : ℂ => (if m ∣ b then (m : ℂ) else 0) + x)
    apply Finset.sum_congr rfl
    intro a ha
    simp_rw [mul_assoc, add_mul, ← pow_add]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hleft := root_power_sum hω (a.val+1+b)
    have hright := root_power_sum hω (m-(a.val+1)+b)
    simp only [Nat.add_mul, Nat.one_mul] at hleft
    simp only [Nat.add_mul] at hright
    rw [hleft, hright]
  let w (j : Fin m) : ℝ := (d j).re / m
  have hw_cast (j : Fin m) : (w j : ℂ) = d j / m := by
    simp [w, hd_cast]
  have hw_sum : (∑ j : Fin m, w j) = 1 := by
    have h₀ (a : Fin r) : ¬m ∣ a.val+1 :=
      fun h => (not_lt_of_ge (Nat.le_of_dvd (by omega) h)) (by dsimp [m]; omega)
    have h₁ (a : Fin r) : ¬m ∣ m-(a.val+1) :=
      fun h => (not_lt_of_ge (Nat.le_of_dvd (by dsimp [m]; omega) h))
        (by dsimp [m]; omega)
    have he := hsum 0
    simp [h₀, h₁] at he
    have hre := congrArg Complex.re he
    simp only [Complex.re_sum, Complex.natCast_re] at hre
    have hmc : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul, hre, mul_inv_cancel₀ hmc]
  let mass : Option (Fin m) → ℝ := fun j => j.elim (1-q) (fun j => q * w j)
  let mark : Option (Fin m) → ℂ := fun j => j.elim 0 (fun j => (R : ℂ) * ω ^ j.val)
  refine ⟨mass, mark, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro j
    cases j with
    | none => exact sub_nonneg.mpr hq₁
    | some j => exact mul_nonneg hq.le (div_nonneg (hd_pos j) (by positivity))
  · rw [Fintype.sum_option]
    change 1 - q + (∑ j, q * w j) = 1
    rw [← Finset.mul_sum, hw_sum, mul_one]
    ring
  · intro j
    cases j with
    | none => simp [mark]
    | some j =>
      change ‖(R : ℂ) * ω^j.val / (R : ℂ)‖ ≤ 1
      have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      rw [mul_comm (R : ℂ), mul_div_cancel_right₀ _ hRc, norm_pow, hnω, one_pow]
  · intro b hb hbr
    let j₀ : Fin r := ⟨b-1, by omega⟩
    have hsub (a : Fin r) : m ∣ (m-(a.val+1)+b) ↔ a = j₀ := by
      have hp : 0 < m-(a.val+1)+b := by omega
      have ht : m-(a.val+1)+b < m+m := by dsimp [m]; omega
      constructor
      · rintro ⟨u, hu⟩
        have hh : u = 1 := by
          rcases u with _ | _ | u
          · simp at hu
            omega
          · rfl
          · have hu' : m+m ≤ m * (u+1+1) := by
              rw [← Nat.mul_two]
              exact Nat.mul_le_mul_left _ (by omega)
            omega
        subst u
        apply Fin.ext
        dsimp [j₀]
        simp only [Nat.mul_one] at hu
        omega
      · rintro rfl
        have hh : m-(j₀.val+1)+b = m := by dsimp [j₀, m]; omega
        rw [hh]
    have h₀ (a : Fin r) : ¬m ∣ a.val+1+b :=
      fun h => (not_lt_of_ge (Nat.le_of_dvd (by omega) h)) (by dsimp [m]; omega)
    have h₁ : ¬m ∣ b := fun h =>
      (not_lt_of_ge (Nat.le_of_dvd hb h)) (by dsimp [m]; omega)
    have he := hsum b
    simp [h₁, h₀, hsub] at he
    have heq : (∑ j : Fin m, d j * ω ^ (b*j.val)) = (c j₀ : ℂ) * m := he
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    rw [Fintype.sum_option]
    simp only [mass, mark, Option.elim_none, Option.elim_some, zero_pow hb.ne', mul_zero, zero_add]
    simp_rw [Complex.ofReal_mul, hw_cast, mul_pow, ← pow_mul, Nat.mul_comm _ b]
    calc
      _ = ((q : ℂ) * (R : ℂ)^b / m) * (∑ j : Fin m, d j * ω^(b*j.val)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro _ _
        ring
      _ = _ := by
        rw [heq]
        have hb₀ : j₀.val + 1 = b := by dsimp [j₀]; omega
        simp only [c, hb₀, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow]
        field_simp


/-- Independence preserves the mean of any monomial in the markers when a
single owner is reused at most `r` times. This is the amortization used for
overlapping clusters in the unbiasedness proof of Lemma B.12(1). -/
theorem independent_marker_monomial {V P : Type*} [Fintype V] [Fintype P] [DecidableEq V]
    (r : ℕ) (mass : P → ℝ) (mark : P → ℂ) (d : V → ℕ)
    (hMass : ∑ j, mass j = 1)
    (hMark : ∀ b, 0 < b → b ≤ r → (∑ j, (mass j : ℂ) * mark j ^ b) = 1)
    (hd : ∀ v, d v ≤ r) :
    (∑ σ : V → P, (∏ v, (mass (σ v) : ℂ)) * ∏ v, mark (σ v) ^ d v) = 1 := by
  classical
  have hm (v : V) : (∑ j, (mass j : ℂ) * mark j ^ d v) = 1 := by
    by_cases h : d v = 0
    · simp only [h, pow_zero, mul_one, ← Complex.ofReal_sum, hMass, Complex.ofReal_one]
    · exact hMark _ (Nat.pos_of_ne_zero h) (hd v)
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v j => (mass j : ℂ) * mark j ^ d v)]
  exact Finset.prod_eq_one (fun v _ => hm v)


/-- Termwise expectation removes the markers from a weighted polynomial whose
owner multiplicities are bounded by the read bound. -/
theorem independent_marker_polynomial {V P A : Type*} [Fintype V] [Fintype P]
    [Fintype A] [DecidableEq V] (r : ℕ) (mass : P → ℝ) (mark : P → ℂ)
    (coeff : A → ℂ) (multiplicity : A → V → ℕ) (hMass : ∑ j, mass j = 1)
    (hMark : ∀ b, 0 < b → b ≤ r → (∑ j, (mass j : ℂ) * mark j ^ b) = 1)
    (hm : ∀ a v, multiplicity a v ≤ r) :
    (∑ σ : V → P, (∏ v, (mass (σ v) : ℂ)) *
      (∑ a, coeff a * ∏ v, mark (σ v) ^ multiplicity a v)) = ∑ a, coeff a := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = coeff a * (∑ σ : V → P, (∏ v, (mass (σ v) : ℂ)) *
        ∏ v, mark (σ v) ^ multiplicity a v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = _ := by rw [independent_marker_monomial r mass mark _ hMass hMark (hm a), mul_one]

/-- Probability of an event under finite weights. -/
def markerEventMass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (A : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if A x then p x else 0

/-- The mean/cap argument in B.12(4). An expected correlation of at least
`γ/2`, with a uniform upper bound and a sufficiently rare bad event, gives
a quantitative success mass among the good draws. -/
theorem marker_good_positive_mass {Ω : Type*} [Fintype Ω] (p score : Ω → ℝ)
    (good : Ω → Prop) {B γ : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hB : 0 < B) (hγ : 0 < γ) (hcap : ∀ x, score x ≤ B)
    (hmean : γ/2 ≤ ∑ x, p x * score x)
    (hbad : markerEventMass p (fun x => ¬good x) ≤ γ/(16*B)) :
    5*γ/(16*B) ≤ markerEventMass p (fun x => good x ∧ γ/8 ≤ score x) := by
  classical
  have hv (x : Ω) : p x * score x ≤
      p x * (γ/8) + B * (if ¬good x then p x else 0) +
        B * (if good x ∧ γ/8 ≤ score x then p x else 0) := by
    by_cases hg : good x
    · by_cases hs : γ/8 ≤ score x
      · simp only [hg, not_true_eq_false, if_false, true_and, hs, if_true,
          mul_zero, add_zero]
        nlinarith [mul_le_mul_of_nonneg_left (hcap x) (hp x), mul_nonneg (hp x) hγ.le]
      · simp only [hg, not_true_eq_false, if_false, true_and, hs, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge hs) (hp x)
    · simp only [hg, not_false_eq_true, if_true, false_and, if_false, mul_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (hcap x) (hp x), mul_nonneg (hp x) hγ.le]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hv x)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hp₁, one_mul] at he
  have hC : B * markerEventMass p (fun x => ¬good x) ≤ γ/16 := by
    have h := mul_le_mul_of_nonneg_left hbad hB.le
    calc
      _ ≤ B * (γ/(16*B)) := h
      _ = _ := by field_simp
  rw [← Finset.mul_sum, ← Finset.mul_sum] at he
  apply (div_le_iff₀ (by positivity : 0 < 16*B)).mpr
  have hbad_eq : (∑ i, if ¬good i then p i else 0) = markerEventMass p (fun i => ¬good i) := by
    unfold markerEventMass
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : good i <;> simp [h]
  have hgood_eq : (∑ i, if good i ∧ γ/8 ≤ score i then p i else 0) =
      markerEventMass p (fun i => good i ∧ γ/8 ≤ score i) := by
    unfold markerEventMass
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : good i ∧ γ/8 ≤ score i <;> simp [h]
  rw [hbad_eq, hgood_eq] at he
  nlinarith

end
end LeanPapers.LowRankCuts


