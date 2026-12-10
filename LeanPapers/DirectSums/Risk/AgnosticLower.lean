import LeanPapers.DirectSums.Risk.PAC
import LeanPapers.DirectSums.Risk.Testing
import LeanPapers.DirectSums.Natarajan
import Mathlib.Algebra.Order.Ring.Pow

/-! Agnostic minimax lower bounds by independent biased binary labels. -/

open scoped BigOperators
open Set

noncomputable section

namespace LeanPapers.DirectSums.Risk

private def highMass (d : ℕ) (t : ℝ) : ℝ := (1 + t) / (2 * (d : ℝ))
private def lowMass (d : ℕ) (t : ℝ) : ℝ := (1 - t) / (2 * (d : ℝ))

private def biasMass (d : ℕ) (t : ℝ) (sgn y : Bool) : ℝ :=
  if y = sgn then highMass d t else lowMass d t

private theorem biasMass_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (sgn y : Bool) :
    0 ≤ biasMass d t sgn y := by
  unfold biasMass highMass lowMass
  split
  · positivity
  · exact div_nonneg (sub_nonneg.mpr ht') (by positivity)

private theorem biasMass_sum {d : ℕ} (hd : 0 < d) (t : ℝ) (sgn : Bool) :
    (∑ y : Bool, biasMass d t sgn y) = 1 / (d : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  cases sgn <;> simp [biasMass, highMass, lowMass] <;> field_simp <;> ring

private def biasedRows {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (s : Fin d → Bool) : Law (Fin d × Bool) where
  mass z := biasMass d t (s z.1) z.2
  mass_nonneg z := biasMass_nonneg d ht ht' (s z.1) z.2
  sum_mass := by
    rw [Fintype.sum_prod_type]
    simp only [biasMass_sum hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp

private def flipSign {d : ℕ} (i : Fin d) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun s := Function.update s i (!(s i))
  invFun s := Function.update s i (!(s i))
  left_inv s := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  right_inv s := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]

private theorem biasMass_affinity_flipped {d : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (sgn : Bool) :
    (∑ y : Bool, Real.sqrt (biasMass d t sgn y * biasMass d t (!sgn) y)) =
      Real.sqrt (1 - t ^ 2) / (d : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hh : highMass d t * lowMass d t = (1 - t ^ 2) / (2 * (d : ℝ)) ^ 2 := by
    unfold highMass lowMass
    field_simp
    ring
  have hnonneg : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (highMass d t * lowMass d t) = Real.sqrt (1 - t ^ 2) / (2 * (d : ℝ)) := by
    rw [hh, Real.sqrt_div hnonneg, Real.sqrt_sq (by positivity : 0 ≤ 2 * (d : ℝ))]
  have hs' : Real.sqrt (lowMass d t * highMass d t) = Real.sqrt (1 - t ^ 2) / (2 * (d : ℝ)) := by
    rwa [mul_comm]
  cases sgn <;> simp [biasMass, hs, hs'] <;> field_simp <;> ring

private theorem biasedRows_affinity_lower {d : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (s : Fin d → Bool) (i : Fin d) :
    1 - t ^ 2 / (d : ℝ) ≤ affinity (biasedRows hd ht ht' s) (biasedRows hd ht ht' (flipSign i s)) := by
  have hd₀ : 0 < (d : ℝ) := by positivity
  have hsqrt : 1 - t ^ 2 ≤ Real.sqrt (1 - t ^ 2) := by
    have h₀ : 0 ≤ 1 - t ^ 2 := by nlinarith
    have h₁ : Real.sqrt (1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have h₂ := Real.sq_sqrt h₀
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - t ^ 2)) (sub_nonneg.mpr h₁)]
  unfold affinity
  rw [Fintype.sum_prod_type]
  change _ ≤ ∑ j, ∑ y : Bool, Real.sqrt (biasMass d t (s j) y * biasMass d t (flipSign i s j) y)
  have hstep (j : Fin d) : 1 / (d : ℝ) - (if j = i then t ^ 2 / (d : ℝ) else 0) ≤
      ∑ y : Bool, Real.sqrt (biasMass d t (s j) y * biasMass d t (flipSign i s j) y) := by
    by_cases hji : j = i
    · subst j
      simp only [flipSign, Equiv.coe_fn_mk, Function.update_self, if_true]
      rw [biasMass_affinity_flipped hd ht ht', ← sub_div]
      exact div_le_div_of_nonneg_right hsqrt hd₀.le
    · simp only [flipSign, Equiv.coe_fn_mk, Function.update_of_ne hji, if_neg hji, sub_zero]
      simp_rw [Real.sqrt_mul_self (biasMass_nonneg d ht ht' _ _)]
      rw [biasMass_sum hd]
  calc
    _ = ∑ j : Fin d, (1 / (d : ℝ) - (if j = i then t ^ 2 / (d : ℝ) else 0)) := by
      simp [Finset.sum_sub_distrib, nsmul_eq_mul, hd₀.ne']
    _ ≤ _ := Finset.sum_le_sum fun j _ => hstep j

private theorem biasedRows_iid_test_lower {d : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ)
    (htn : 4 * (n : ℝ) * t ^ 2 ≤ (d : ℝ))
    (s : Fin d → Bool) (i : Fin d) (test : (Fin n → Fin d × Bool) → Bool) :
    (1 : ℝ) / 4 ≤
      (Law.pi (fun _ : Fin n => biasedRows hd ht ht' s)).expect (fun ω => if test ω then 0 else 1) +
      (Law.pi (fun _ : Fin n => biasedRows hd ht ht' (flipSign i s))).expect
        (fun ω => if test ω then 1 else 0) := by
  let a := affinity (biasedRows hd ht ht' s) (biasedRows hd ht ht' (flipSign i s))
  let u := t ^ 2 / (d : ℝ)
  have hd₀ : 0 < (d : ℝ) := by positivity
  have hu₀ : 0 ≤ u := by positivity
  have hu₁ : u ≤ 1 := by
    apply (div_le_one₀ hd₀).mpr
    have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hnu : 4 * (n : ℝ) * u ≤ 1 := by
    dsimp [u]
    rw [← mul_div_assoc, div_le_one₀ hd₀]
    exact htn
  have hlower : 1 - u ≤ a := biasedRows_affinity_lower hd ht ht' s i
  have hb : 1 / 2 ≤ a ^ (2 * n) := by
    have h := one_add_mul_le_pow (a := -u) (by linarith) (2 * n)
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr hu₁) hlower (2 * n)
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_neg, ← sub_eq_add_neg] at h
    linarith
  have htest := iid_error_sum_lower (biasedRows hd ht ht' s) (biasedRows hd ht ht' (flipSign i s)) n test
  change (a ^ n) ^ 2 / 2 ≤ _ at htest
  rw [← pow_mul, Nat.mul_comm n 2] at htest
  linarith

private theorem biasMass_regret {d : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) {Y : Type*} (lab : Bool → Y) (hne : lab false ≠ lab true)
    (sgn : Bool) (z : Y) :
    lowMass d t + t / (d : ℝ) * error z (lab sgn) ≤
      ∑ y : Bool, biasMass d t sgn y * error z (lab y) := by
  have hd₀ : (d : ℝ) ≠ 0 := by positivity
  by_cases he : z = lab sgn
  · cases sgn <;> simp [biasMass, error, he, hne, Ne.symm hne]
  · have hhigh : lowMass d t + t / (d : ℝ) = highMass d t := by
      unfold lowMass highMass
      field_simp
      ring
    simpa [biasMass, error, he, hhigh] using
      (Finset.single_le_sum (s := (Finset.univ : Finset Bool))
        (f := fun y => biasMass d t sgn y * error z (lab y))
        (fun y _ => mul_nonneg (biasMass_nonneg d ht ht' sgn y) (error_nonneg z (lab y)))
        (Finset.mem_univ sgn))

private theorem comparatorLoss_eq {X Y : Type*} [Fintype X] [Fintype Y]
    {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (sgn : Fin d → Bool)
    (x : Fin d → X) (lab : Fin d → Bool → Y) (hne : ∀ i, lab i false ≠ lab i true)
    (h : X → Y) (hh : ∀ i, h (x i) = lab i (sgn i)) :
    populationLoss ((biasedRows hd ht ht' sgn).map (fun z => (x z.1, lab z.1 z.2))) h =
      (d : ℝ) * lowMass d t := by
  unfold populationLoss
  rw [Law.expect_map]
  unfold Law.expect
  rw [Fintype.sum_prod_type]
  have hi (i : Fin d) :
      (∑ j : Bool, biasMass d t (sgn i) j * error (h (x i)) (lab i j)) = lowMass d t := by
    rw [hh i]
    cases hs : sgn i <;> simp [biasMass, error, hne i, Ne.symm (hne i)]
  change (∑ i, ∑ j : Bool, biasMass d t (sgn i) j * error (h (x i)) (lab i j)) = _
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem expect_add {α : Type*} [Fintype α] (p : Law α) (f g : α → ℝ) :
    p.expect (fun x => f x + g x) = p.expect f + p.expect g := by
  simp [Law.expect, mul_add, Finset.sum_add_distrib]

private theorem expect_mul_const {α : Type*} [Fintype α] (p : Law α) (f : α → ℝ) (c : ℝ) :
    p.expect (fun x => c * f x) = c * p.expect f := by
  simp_rw [Law.expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Every finite Natarajan witness supplies a family of independent binary testing
problems. This lower bound uses the paper's minimax excess rather than an a priori
classification-error constraint on the learner. -/
theorem agnosticRisk_lower_of_bias {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} {d n : ℕ} (hd : 0 < d) (x : Fin d → X) (lab : Fin d → Bool → Y)
    (hne : ∀ i, lab i false ≠ lab i true)
    (hreal : ∀ s : Fin d → Bool, ∃ h ∈ H, ∀ i, h (x i) = lab i (s i))
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (htn : 4 * (n : ℝ) * t ^ 2 ≤ (d : ℝ)) :
    t / 8 ≤ agnosticRisk H n := by
  classical
  let base := (fun z : Fin d × Bool => (x z.1, lab z.1 z.2))
  let p (s : Fin d → Bool) := (biasedRows hd ht ht' s).map base
  let Q (s : Fin d → Bool) := Law.pi (fun _ : Fin n => biasedRows hd ht ht' s)
  have hd₀ : 0 < (d : ℝ) := by positivity
  unfold agnosticRisk
  apply le_csInf
  · obtain ⟨h, hh, _⟩ := hreal (fun _ => false)
    refine ⟨1, fun _ => h, ?_⟩
    intro p
    have h₁ : expectedLoss p (fun _ : LabeledSample X Y n => h) ≤ 1 :=
      (Law.pi (fun _ : Fin n => p)).expect_le_one _ fun _ => p.expect_le_one _ fun xy => error_le_one _ _
    have h₂ : 0 ≤ sInf (populationLoss p '' H) := by
      refine le_csInf ⟨_, ⟨h, hh, rfl⟩⟩ ?_
      rintro _ ⟨f, _, rfl⟩
      exact p.expect_nonneg _ fun _ => error_nonneg _ _
    unfold agnosticExcess
    linarith
  · rintro v ⟨A, hA⟩
    let pred (ω : Fin n → Fin d × Bool) (i : Fin d) := A (fun j => base (ω j)) (x i)
    let miss (s : Fin d → Bool) (i : Fin d) := (Q s).expect (fun ω => error (pred ω i) (lab i (s i)))
    have hp (s : Fin d → Bool) : (t / (d : ℝ)) * (∑ i, miss s i) ≤ agnosticExcess H (p s) A := by
      obtain ⟨h, hh, hhmode⟩ := hreal s
      have hopt : sInf (populationLoss (p s) '' H) ≤ (d : ℝ) * lowMass d t := by
        have hval : populationLoss (p s) h = (d : ℝ) * lowMass d t :=
          comparatorLoss_eq hd ht ht' s x lab hne h hhmode
        refine (csInf_le ?_ (show populationLoss (p s) h ∈ populationLoss (p s) '' H from ⟨h, hh, rfl⟩)).trans_eq hval
        refine ⟨0, ?_⟩
        rintro _ ⟨g, _, rfl⟩
        exact (p s).expect_nonneg _ fun _ => error_nonneg _ _
      have hrew : expectedLoss (p s) A = (Q s).expect fun ω =>
          ∑ i, ∑ y : Bool, biasMass d t (s i) y * error (pred ω i) (lab i y) := by
        unfold expectedLoss p populationLoss Q
        rw [← Law.map_pi, Law.expect_map]
        congr 1
        funext ω
        change ((biasedRows hd ht ht' s).map base).expect
          (fun xy => error (A (fun i => base (ω i)) xy.1) xy.2) = _
        rw [Law.expect_map, Law.expect, Fintype.sum_prod_type]
        rfl
      have hsum := (Q s).expect_mono (fun ω => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d)))
        (fun i _ => biasMass_regret hd ht ht' (lab i) (hne i) (s i) (pred ω i)))
      rw [Law.expect_sum, ← hrew] at hsum
      simp_rw [expect_add, Law.expect_const, expect_mul_const, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      change (d : ℝ) * lowMass d t + (t / (d : ℝ)) * (∑ i, miss s i) ≤ expectedLoss (p s) A at hsum
      unfold agnosticExcess
      linarith
    have hpair (s : Fin d → Bool) (i : Fin d) : 1 / 4 ≤ miss s i + miss (flipSign i s) i := by
      let test (ω : Fin n → Fin d × Bool) := decide (pred ω i = lab i (s i))
      have htest := biasedRows_iid_test_lower hd ht ht' n htn s i test
      have heq : (Q s).expect (fun ω => if test ω then 0 else 1) = miss s i := by
        simp [test, miss, error]
      have hlo : (Q (flipSign i s)).expect (fun ω => if test ω then 1 else 0) ≤ miss (flipSign i s) i := by
        apply Law.expect_mono
        intro ω
        by_cases ha : pred ω i = lab i (s i)
        · have hflip : lab i (s i) ≠ lab i (flipSign i s i) := by
            simp only [flipSign, Equiv.coe_fn_mk, Function.update_self]
            cases hs : s i <;> simp [hne i, Ne.symm (hne i)]
          simp [test, ha, hflip, error]
        · simpa [test, ha] using error_nonneg (pred ω i) (lab i (flipSign i s i))
      exact htest.trans (add_le_add (le_of_eq heq) hlo)
    let K : ℝ := Fintype.card (Fin d → Bool)
    have hK : 0 < K := by
      dsimp [K]
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin d → Bool))
    have hsites (i : Fin d) : K / 8 ≤ ∑ s : Fin d → Bool, miss s i := by
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d → Bool))) (fun s _ => hpair s i)
      rw [Finset.sum_add_distrib, Equiv.sum_comp (flipSign i) (fun s => miss s i)] at hsum
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      change K * (1 / 4) ≤ _ at hsum
      linarith
    have hv : K * (t / 8) ≤ K * v := by
      calc
        _ = (t / (d : ℝ)) * (∑ i : Fin d, K / 8) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
        _ ≤ (t / (d : ℝ)) * (∑ i : Fin d, ∑ s : Fin d → Bool, miss s i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsites i) (div_nonneg ht hd₀.le)
        _ = ∑ s : Fin d → Bool, (t / (d : ℝ)) * (∑ i : Fin d, miss s i) := by
          rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ s : Fin d → Bool, v := Finset.sum_le_sum fun s _ => (hp s).trans (hA (p s))
        _ = _ := by simp [K, nsmul_eq_mul]
    exact le_of_mul_le_mul_left hv hK

/-- Finite Natarajan shattering implies the paper's square-root agnostic lower rate. -/
theorem agnosticRisk_lower_of_binary_shattering {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} {d n : ℕ} (hd : 0 < d) (x : Fin d → X) (lab : Fin d → Bool → Y)
    (hne : ∀ i, lab i false ≠ lab i true)
    (hreal : ∀ s : Fin d → Bool, ∃ h ∈ H, ∀ i, h (x i) = lab i (s i)) :
    min 1 (Real.sqrt ((d : ℝ) / ((n : ℝ) + 1))) / 16 ≤ agnosticRisk H n := by
  let z := (d : ℝ) / ((n : ℝ) + 1)
  let t := min 1 (Real.sqrt z) / 2
  have hz : 0 ≤ z := by positivity
  have ht₀ : 0 ≤ min 1 (Real.sqrt z) := le_min zero_le_one (Real.sqrt_nonneg z)
  have ht : 0 ≤ t := by positivity
  have ht' : t ≤ 1 := by
    have h := min_le_left (1 : ℝ) (Real.sqrt z)
    dsimp [t]
    linarith
  have hsq := pow_le_pow_left₀ ht₀ (min_le_right 1 (Real.sqrt z)) 2
  rw [Real.sq_sqrt hz] at hsq
  have htn : 4 * (n : ℝ) * t ^ 2 ≤ (d : ℝ) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hz' : ((n : ℝ) + 1) * z = (d : ℝ) := by
      dsimp [z]
      field_simp
    calc
      _ ≤ ((n : ℝ) + 1) * ((min 1 (Real.sqrt z)) ^ 2) := by dsimp [t]; nlinarith [sq_nonneg (min 1 (Real.sqrt z))]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsq hn.le).trans_eq hz'
  calc
    _ = t / 8 := by dsimp [t, z]; ring
    _ ≤ _ := agnosticRisk_lower_of_bias hd x lab hne hreal t ht ht' htn

/-- The square-root lower bound specialized to the project's Natarajan witness. -/
theorem agnosticRisk_lower_of_natarajan {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} {d n : ℕ} (hd : 0 < d) (h : HasNatarajanDim H d) :
    min 1 (Real.sqrt ((d : ℝ) / ((n : ℝ) + 1))) / 16 ≤ agnosticRisk H n := by
  obtain ⟨x, lab, hne, hall⟩ := h.1
  exact agnosticRisk_lower_of_binary_shattering hd x lab hne hall

end LeanPapers.DirectSums.Risk
