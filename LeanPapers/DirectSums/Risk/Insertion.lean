import LeanPapers.DirectSums.Risk.PAC
import Mathlib.Algebra.BigOperators.Fin

/-! Exact random test insertion for a finite indexed prediction pool. -/

open scoped BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

namespace Law

variable {A B : Type*} [Fintype A] [Fintype B]

theorem expect_mul_left (p : Law A) (c : ℝ) (f : A → ℝ) :
    p.expect (fun a => c * f a) = c * p.expect f := by
  simp_rw [expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem expect_sub (p : Law A) (f g : A → ℝ) :
    p.expect (fun a => f a - g a) = p.expect f - p.expect g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_add (p : Law A) (f g : A → ℝ) :
    p.expect (fun a => f a + g a) = p.expect f + p.expect g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_comm (p : Law A) (q : Law B) (f : A → B → ℝ) :
    p.expect (fun a => q.expect (f a)) = q.expect (fun b => p.expect (fun a => f a b)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Mix probability distributions using an independent finite choice. -/
def mix (p : Law A) (f : A → Law B) : Law B where
  mass b := p.expect fun a => (f a).mass b
  mass_nonneg b := p.expect_nonneg _ fun a => (f a).mass_nonneg b
  sum_mass := by
    rw [← expect_sum]
    simp only [sum_mass, expect_const]

theorem expect_mix (p : Law A) (f : A → Law B) (g : B → ℝ) :
    (p.mix f).expect g = p.expect (fun a => (f a).expect g) := by
  simp only [mix, expect, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Removing any coordinate of an iid tuple splits off an independent held-out draw. -/
theorem expect_iid_insert {n : ℕ} (p : Law A) (i : Fin (n + 1)) (f : (Fin (n + 1) → A) → ℝ) :
    (Law.pi (fun _ : Fin (n + 1) => p)).expect f =
      (Law.pi (fun _ : Fin n => p)).expect (fun s => p.expect fun x => f (i.insertNth x s)) := by
  let e : (Fin (n + 1) → A) ≃ (Fin n → A) × A :=
    { toFun := fun xs => (i.removeNth xs, xs i)
      invFun := fun z => i.insertNth z.2 z.1
      left_inv := fun xs => Fin.insertNth_self_removeNth i xs
      right_inv := by
        rintro ⟨s, x⟩
        change (i.removeNth (@Fin.insertNth n (fun _ => A) i x s),
          @Fin.insertNth n (fun _ => A) i x s i) = (s, x)
        rw [Fin.removeNth_insertNth, Fin.insertNth_apply_same] }
  unfold expect
  calc
    _ = ∑ z : (Fin n → A) × A, ((∏ j, p.mass (z.1 j)) * p.mass z.2) * f (e.symm z) := by
      apply Fintype.sum_equiv e
      intro xs
      rw [e.symm_apply_apply]
      change (∏ j, p.mass (xs j)) * f xs =
        ((∏ j : Fin n, p.mass (xs (i.succAbove j))) * p.mass (xs i)) * f xs
      rw [Fin.prod_univ_succAbove _ i, mul_comm (p.mass (xs i))]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, ← Finset.mul_sum, Law.pi, e, Equiv.coe_fn_symm_mk]

@[simp] theorem expect_iid_coord {n : ℕ} (p : Law A) (i : Fin (n + 1)) (f : A → ℝ) :
    (Law.pi (fun _ : Fin (n + 1) => p)).expect (fun xs => f (xs i)) = p.expect f := by
  rw [expect_iid_insert _ i]
  simp only [Fin.insertNth_apply_same, expect_const]

/-- Two disjoint indexed blocks of an iid sample have independent laws. -/
theorem expect_iid_blocks {k n : ℕ} (p : Law A) (f : (Fin k → A) → (Fin n → A) → ℝ) :
    (Law.pi (fun _ : Fin (k + n) => p)).expect
      (fun s => f (s ∘ Fin.castAdd n) (s ∘ Fin.natAdd k)) =
    (Law.pi (fun _ : Fin k => p)).expect (fun left =>
      (Law.pi (fun _ : Fin n => p)).expect (f left)) := by
  let e : (Fin (k + n) → A) ≃ (Fin k → A) × (Fin n → A) :=
    { toFun := fun s => (s ∘ Fin.castAdd n, s ∘ Fin.natAdd k)
      invFun := fun s => @Fin.addCases k n (fun _ => A) s.1 s.2
      left_inv := fun s => Fin.addCases_castAdd_natAdd (m := k) (n := n) (γ := fun _ => A) s
      right_inv := by
        rintro ⟨s, t⟩
        apply Prod.ext <;> funext i <;> simp }
  unfold expect
  calc
    _ = ∑ z : (Fin k → A) × (Fin n → A),
        ((∏ i, p.mass (z.1 i)) * ∏ j, p.mass (z.2 j)) * f z.1 z.2 := by
      apply Fintype.sum_equiv e
      intro s
      change (∏ i, p.mass (s i)) * f (s ∘ Fin.castAdd n) (s ∘ Fin.natAdd k) = _
      rw [Fin.prod_univ_add]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, ← Finset.mul_sum, Law.pi]

end Law

/-- Predictive kernels on finite labels, with randomization integrated into their probabilities. -/
abbrev RandomizedLearner (X Y : Type*) [Fintype Y] (n : ℕ) := LabeledSample X Y n → X → Law Y

variable {X Y : Type*} [Fintype X] [Fintype Y]

def randomizedAccuracy {n : ℕ} (p : Law (X × Y)) (A : RandomizedLearner X Y n) : ℝ :=
  (Law.pi (fun _ : Fin n => p)).expect fun s => p.expect fun z => (A s z.1).mass z.2

def randomizedExcess {n : ℕ} (H : Set (X → Y)) (p : Law (X × Y))
    (A : RandomizedLearner X Y n) : ℝ :=
  1 - randomizedAccuracy p A - sInf (populationLoss p '' H)

/-- The prediction at an index depends on the complete feature pool and the labels
strictly before that index. -/
structure ForwardRule (X Y : Type*) [Fintype Y] (m : ℕ) where
  predict : LabeledSample X Y m → Fin m → Law Y
  causal : ∀ (s t : LabeledSample X Y m) (i : Fin m),
    (∀ j, (s j).1 = (t j).1) → (∀ j, j < i → (s j).2 = (t j).2) →
    predict s i = predict t i

variable {n : ℕ}

def insertionLearner (F : ForwardRule X Y (n + 1)) (placeholder : Y) : RandomizedLearner X Y n :=
  fun s x => ⟨fun y => (1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
    (F.predict (i.insertNth (x, placeholder) s) i).mass y,
    fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Law.mass_nonneg _ _), by
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
      simp only [Law.sum_mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one]
      exact div_mul_cancel₀ _ (by positivity)⟩

omit [Fintype X] in
theorem predict_insert_placeholder (F : ForwardRule X Y (n + 1)) (s : LabeledSample X Y n)
    (i : Fin (n + 1)) (z : X × Y) (placeholder : Y) :
    F.predict (i.insertNth (z.1, placeholder) s) i = F.predict (i.insertNth z s) i := by
  apply F.causal
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · simp only [Fin.insertNth_apply_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [Fin.insertNth_apply_succAbove]
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hj)
    simp only [Fin.insertNth_apply_succAbove]

/-- The randomized PAC accuracy equals the expected average forward prediction score.
The proof integrates only over the given finite iid laws. -/
theorem randomizedAccuracy_insertion (p : Law (X × Y))
    (F : ForwardRule X Y (n + 1)) (placeholder : Y) :
    randomizedAccuracy p (insertionLearner F placeholder) =
      (1 / ((n : ℝ) + 1)) * (Law.pi (fun _ : Fin (n + 1) => p)).expect
        (fun s => ∑ i, (F.predict s i).mass (s i).2) := by
  unfold randomizedAccuracy insertionLearner
  simp_rw [Law.expect_mul_left, Law.expect_sum, predict_insert_placeholder]
  apply congrArg (fun r : ℝ => (1 / ((n : ℝ) + 1)) * r)
  apply Finset.sum_congr rfl
  intro i _
  rw [Law.expect_iid_insert _ i]
  simp only [Fin.insertNth_apply_same]

end LeanPapers.DirectSums.Risk
