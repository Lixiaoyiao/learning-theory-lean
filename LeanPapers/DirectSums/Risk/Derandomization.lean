import LeanPapers.DirectSums.Risk.Exchangeable
import LeanPapers.DirectSums.Risk.FiniteRounding
import Mathlib.Algebra.Ring.GeomSum

/-! Derandomization of a finite predictive kernel using a reserved iid sample. -/

open scoped BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

omit [Nonempty Y] in
open scoped Classical in
private theorem sum_error_of_decoder_bound {Ω : Type*} [Fintype Ω] (a : Ω → Y)
    (q : Law Y) (y : Y) (h : (Fintype.card Ω : ℝ) * q.mass y - 1 ≤
      (Fintype.card {ω : Ω // a ω = y} : ℝ)) :
    (∑ ω, error (a ω) y) ≤ (Fintype.card Ω : ℝ) * (1 - q.mass y) + 1 := by
  classical
  have hcount : (∑ ω, if a ω = y then (1 : ℝ) else 0) = (Fintype.card {ω : Ω // a ω = y} : ℝ) := by
    rw [Fintype.card_subtype, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro ω _
    by_cases he : a ω = y <;> simp [he]
  have hsum : (∑ ω, error (a ω) y) =
      (Fintype.card Ω : ℝ) - (∑ ω, if a ω = y then (1 : ℝ) else 0) := by
    calc
      _ = ∑ ω, ((1 : ℝ) - (if a ω = y then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro ω _
        by_cases he : a ω = y <;> simp [error, he]
      _ = _ := by simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  rw [hsum, hcount]
  linarith

private theorem power_loss_le {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (k : ℕ) :
    t ^ (k + 1) * (1 - t) ≤ t / ((k : ℝ) + 1) := by
  have hsum : ((k : ℝ) + 1) * t ^ k ≤ ∑ j ∈ Finset.range (k + 1), t ^ j := by
    calc
      _ = ∑ _ ∈ Finset.range (k + 1), t ^ k := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        pow_le_pow_of_le_one h₀ h₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have he := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr h₁)
  rw [geom_sum_mul_neg t (k + 1)] at he
  have hle : ((k : ℝ) + 1) * t ^ k * (1 - t) ≤ 1 := he.trans (sub_le_self _ (pow_nonneg h₀ _))
  have hmul := mul_le_mul_of_nonneg_left hle h₀
  apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
  rw [pow_succ]
  nlinarith

open scoped Classical in
private def simulationCorrection {k : ℕ} (s : Fin (k + 1) → X × Y) (z : X × Y) : ℝ :=
  if ConstantSample s then error (s 0).2 z.2 else 1 / ((k : ℝ) + 1)

omit [Nonempty Y] in
private theorem expected_simulationCorrection_le (p : Law (X × Y)) (k : ℕ) :
    (Law.pi (fun _ : Fin (k + 1) => p)).expect (fun s => p.expect (simulationCorrection s)) ≤
      2 / ((k : ℝ) + 1) := by
  classical
  let Q := Law.pi (fun _ : Fin (k + 1) => p)
  let f (z : X × Y) (s : Fin (k + 1) → X × Y) : ℝ := if s = (fun _ => z) then 1 - p.mass z else 0
  have hf (z : X × Y) (s : Fin (k + 1) → X × Y) : 0 ≤ f z s := by
    by_cases h : s = (fun _ => z)
    · simp [f, h, p.mass_le_one z]
    · simp [f, h]
  have hpoint (s : Fin (k + 1) → X × Y) :
      p.expect (simulationCorrection s) ≤ 1 / ((k : ℝ) + 1) + ∑ z, f z s := by
    by_cases hc : ConstantSample s
    · have hs : s = fun _ => s 0 := funext fun j => hc j 0
      have h := p.expect_mono (f := simulationCorrection s)
        (g := fun z => if z = s 0 then (0 : ℝ) else 1) (fun z => by
          by_cases hz : z = s 0
          · simp [simulationCorrection, hc, hz, error]
          · simpa [simulationCorrection, hc, hz] using error_le_one (s 0).2 z.2)
      have hexpect : p.expect (fun z => if z = s 0 then (0 : ℝ) else 1) = 1 - p.mass (s 0) := by
        have he (z : X × Y) : (if z = s 0 then (0 : ℝ) else 1) =
            1 - (if z = s 0 then 1 else 0) := by split <;> simp
        simp_rw [he]
        rw [Law.expect_sub, Law.expect_const]
        simp [Law.expect, mul_ite]
      rw [hexpect] at h
      have ht := Finset.single_le_sum (s := (Finset.univ : Finset (X × Y)))
        (f := fun z => f z s) (fun z _ => hf z s) (Finset.mem_univ (s 0))
      have hsingle : f (s 0) s = 1 - p.mass (s 0) := if_pos hs
      change f (s 0) s ≤ ∑ z, f z s at ht
      rw [hsingle] at ht
      linarith [show 0 ≤ 1 / ((k : ℝ) + 1) by positivity]
    · have he : simulationCorrection s = fun _ => 1 / ((k : ℝ) + 1) := by
        funext z
        simp [simulationCorrection, hc]
      rw [he, Law.expect_const]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => hf z s)
  have h := Q.expect_mono hpoint
  rw [Law.expect_add, Law.expect_const, Law.expect_sum] at h
  have he (z : X × Y) : Q.expect (f z) = p.mass z ^ (k + 1) * (1 - p.mass z) := by
    simp [Law.expect, f, Q, Law.pi, mul_ite]
  simp_rw [he] at h
  have htail : (∑ z, p.mass z ^ (k + 1) * (1 - p.mass z)) ≤ 1 / ((k : ℝ) + 1) := by
    calc
      _ ≤ ∑ z, p.mass z / ((k : ℝ) + 1) := Finset.sum_le_sum fun z _ =>
        power_loss_le (p.mass_nonneg z) (p.mass_le_one z) k
      _ = _ := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, p.sum_mass]
  apply h.trans
  calc
    _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_le_add le_rfl htail
    _ = _ := by ring

/-- The reserved block simulates any finite prediction kernel with additional loss at
most `2/(k+1)`, uniformly over the unknown iid law. -/
theorem exists_iid_simulation (q : X → Law Y) (k : ℕ) :
    ∃ simulate : LabeledSample X Y (k + 1) → X → Y, ∀ p : Law (X × Y),
      (Law.pi (fun _ : Fin (k + 1) => p)).expect (fun s => populationLoss p (simulate s)) ≤
        p.expect (fun z => 1 - (q z.1).mass z.2) + 2 / ((k : ℝ) + 1) := by
  classical
  let Ω := LabeledSample X Y (k + 1)
  let decoder (O : Finset Ω) (x : X) : ↥O → Y :=
    (exists_finiteDecoder (Ω := ↥O) (q x)).choose
  let decode (O : Finset Ω) (x : X) (s : Ω) :=
    if h : s ∈ O then decoder O x ⟨s, h⟩ else Classical.choice ‹Nonempty Y›
  let simulate (s : Ω) (x : X) :=
    if ConstantSample s then (s 0).2 else decode (sampleOrbit s) x s
  refine ⟨simulate, ?_⟩
  intro p
  let Q := Law.pi (fun _ : Fin (k + 1) => p)
  let loss (z : X × Y) := 1 - (q z.1).mass z.2
  have hnonneg (z : X × Y) : 0 ≤ loss z := sub_nonneg.mpr ((q z.1).mass_le_one z.2)
  have hsingle (z : X × Y) :
      Q.expect (fun s => error (simulate s z.1) z.2) ≤ loss z + Q.expect (fun s => simulationCorrection s z) := by
    rw [← Q.expect_const (loss z), ← Law.expect_add]
    apply expect_iid_le_of_orbit_sums p
    intro s
    by_cases hc : ConstantSample s
    · apply Finset.sum_le_sum
      intro t ht
      have ht' := constantSample_of_mem_sampleOrbit hc ht
      subst t
      simp only [simulate, simulationCorrection, if_pos hc]
      exact le_add_of_nonneg_left (hnonneg z)
    · let O := sampleOrbit s
      have hterm (t : Ω) (ht : t ∈ O) :
          simulate t z.1 = decode O z.1 t ∧ simulationCorrection t z = 1 / ((k : ℝ) + 1) := by
        have hO : sampleOrbit t = O := sampleOrbit_eq_of_mem ht
        have hh : ¬ ConstantSample t := by
          intro ht'
          have hs : s ∈ sampleOrbit t := hO.symm ▸ mem_sampleOrbit_self s
          have he := constantSample_of_mem_sampleOrbit ht' hs
          exact hc (he.symm ▸ ht')
        simp [simulate, simulationCorrection, hh, hO]
      have hsum : (∑ t ∈ O, error (simulate t z.1) z.2) =
          ∑ t : ↥O, error (decoder O z.1 t) z.2 := by
        rw [← Finset.sum_coe_sort O (fun t => error (simulate t z.1) z.2)]
        apply Finset.sum_congr rfl
        intro t _
        rw [(hterm t.val t.property).1]
        simp [decode, t.property]
      have hround := sum_error_of_decoder_bound (decoder O z.1) (q z.1) z.2
        ((exists_finiteDecoder (Ω := ↥O) (q z.1)).choose_spec z.2)
      rw [Fintype.card_coe] at hround
      have hN : ((k : ℝ) + 1) ≤ (O.card : ℝ) := by
        have := card_sampleOrbit_ge_of_nonconstant s hc
        exact_mod_cast this
      have hdiv : 1 ≤ (O.card : ℝ) * (1 / ((k : ℝ) + 1)) := by
        rw [mul_one_div]
        exact (one_le_div₀ (by positivity)).mpr hN
      change (∑ t ∈ O, error (simulate t z.1) z.2) ≤ ∑ t ∈ O, (loss z + simulationCorrection t z)
      have hrhs : (∑ t ∈ O, (loss z + simulationCorrection t z)) =
          (O.card : ℝ) * (loss z + 1 / ((k : ℝ) + 1)) := by
        calc
          _ = ∑ _t ∈ O, (loss z + 1 / ((k : ℝ) + 1)) :=
            Finset.sum_congr rfl fun t ht => congrArg (fun v => loss z + v) (hterm t ht).2
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum, hrhs]
      apply hround.trans
      change (O.card : ℝ) * loss z + 1 ≤ (O.card : ℝ) * (loss z + 1 / ((k : ℝ) + 1))
      rw [mul_add]
      exact add_le_add le_rfl hdiv
  have he := p.expect_mono hsingle
  rw [Law.expect_add, ← Law.expect_comm Q p, ← Law.expect_comm Q p] at he
  change Q.expect (fun s => populationLoss p (simulate s)) ≤ _ at he
  exact he.trans (add_le_add le_rfl (expected_simulationCorrection_le p k))

/-- Deterministic PAC simulation of a randomized rule using an independent reserve. -/
theorem exists_deterministic_of_randomized {n : ℕ} (A : RandomizedLearner X Y n) (k : ℕ) :
    ∃ B : Learner X Y ((k + 1) + n), ∀ p : Law (X × Y),
      expectedLoss p B ≤ 1 - randomizedAccuracy p A + 2 / ((k : ℝ) + 1) := by
  classical
  choose simulation hsimulation using (fun s : LabeledSample X Y n => exists_iid_simulation (A s) k)
  let B : Learner X Y ((k + 1) + n) := fun s => simulation (s ∘ Fin.natAdd (k + 1)) (s ∘ Fin.castAdd n)
  refine ⟨B, ?_⟩
  intro p
  let Q := Law.pi (fun _ : Fin n => p)
  let R := Law.pi (fun _ : Fin (k + 1) => p)
  have h (s : LabeledSample X Y n) :
      R.expect (fun r => populationLoss p (simulation s r)) ≤
        p.expect (fun z => 1 - (A s z.1).mass z.2) + 2 / ((k : ℝ) + 1) := hsimulation s p
  have hB : expectedLoss p B = Q.expect (fun s => R.expect (fun r => populationLoss p (simulation s r))) := by
    unfold expectedLoss B
    rw [Law.expect_iid_blocks p (fun r s => populationLoss p (simulation s r)), Law.expect_comm R Q]
  rw [hB]
  have he := Q.expect_mono h
  rw [Law.expect_add, Law.expect_const] at he
  simp only [Law.expect_sub, Law.expect_const] at he
  exact he

end LeanPapers.DirectSums.Risk


