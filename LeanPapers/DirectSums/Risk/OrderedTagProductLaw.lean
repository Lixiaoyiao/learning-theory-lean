import LeanPapers.DirectSums.Risk.OrderedTagLearner
import LeanPapers.DirectSums.Risk.CompressionGeneralization
import LeanPapers.DirectSums.Risk.FiniteSentinelLabels
import LeanPapers.DirectSums.Risk.PoolPathStatistics

/-! Independent input columns and the two error events in A.5. -/

open scoped BigOperators Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk.OrderedTagReader

private def columnLaw (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Law ((Fin n → Bool) × Bool) :=
  (Law.pi fun _ : Fin n => tagInputLaw p hp hp').prod (tagInputLaw p hp hp')

/-- Independent training and test inputs, written by columns. -/
def productLaw (r n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Law (Outcome r n) :=
  Law.pi fun _ : Fin r => columnLaw n p hp hp'

/-- The same outcome written as `n` training vectors and one test vector. -/
def outcomeRows (r n : ℕ) : Outcome r n ≃ ((Fin n → Fin r → Bool) × (Fin r → Bool)) where
  toFun x := ((fun i j => (x j).1 i), fun j => (x j).2)
  invFun z j := ((fun i => z.1 i j),z.2 j)
  left_inv x := funext (fun j => Prod.eta (x j))
  right_inv z := Prod.eta z

theorem productLaw_rows (r n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (productLaw r n p hp hp').map (outcomeRows r n) =
      (Law.pi fun _ : Fin n => Law.pi fun _ : Fin r => tagInputLaw p hp hp').prod
        (Law.pi fun _ : Fin r => tagInputLaw p hp hp') := by
  ext z
  obtain ⟨x,rfl⟩ := (outcomeRows r n).surjective z
  rw [Law.mass_map_inj _ _ (outcomeRows r n).injective]
  change (∏ j : Fin r, (∏ i : Fin n, (tagInputLaw p hp hp').mass ((x j).1 i)) *
      (tagInputLaw p hp hp').mass (x j).2) =
    (∏ i : Fin n, ∏ j : Fin r, (tagInputLaw p hp hp').mass ((x j).1 i)) *
      ∏ j : Fin r, (tagInputLaw p hp hp').mass (x j).2
  rw [Finset.prod_mul_distrib,Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]

def missingTag {r n : ℕ} (x : Outcome r n) : Prop := ∃ j, ∀ i, (x j).1 i = true

/-- No maximal column revealed its bit and some maximal column needs it. -/
def needsSharedGuess {r n : ℕ} (M : Finset (Fin r)) (x : Outcome r n) : Prop :=
  (∀ j ∈ M, ∀ i, (x j).1 i = false) ∧ ∃ j ∈ M, (x j).2 = true

private theorem eventMass_all_columns {r n : ℕ} (q : Law ((Fin n → Bool) × Bool))
    (E : Fin r → ((Fin n → Bool) × Bool) → Prop) :
    (Law.pi fun _ : Fin r => q).eventMass (fun x => ∀ j, E j (x j)) = ∏ j, q.eventMass (E j) := by
  unfold Law.eventMass
  have he : (fun x : Outcome r n => @ite ℝ (∀ j, E j (x j)) (Classical.propDecidable _) 1 0) =
      fun x => ∏ j, if E j (x j) then (1 : ℝ) else 0 := by
    funext x
    rw [Fintype.prod_ite_zero,Finset.prod_const_one]
    by_cases h : ∀ j, E j (x j) <;> simp [h]
  calc
    _ = (Law.pi fun _ : Fin r => q).expect (fun x => ∏ j, if E j (x j) then (1 : ℝ) else 0) :=
      congrArg (Law.pi fun _ : Fin r => q).expect he
    _ = _ := Law.expect_pi (fun _ : Fin r => q)
      (fun j a => @ite ℝ (E j a) (Classical.propDecidable _) 1 0)

private theorem eventMass_both {A B : Type*} [Fintype A] [Fintype B]
    (p : Law A) (q : Law B) (E : A → Prop) (F : B → Prop) :
    (p.prod q).eventMass (fun z => E z.1 ∧ F z.2) = p.eventMass E * q.eventMass F := by
  unfold Law.eventMass
  rw [SentinelLabels.expect_product]
  change (p.expect fun a => q.expect fun b => @ite ℝ (E a ∧ F b) (Classical.propDecidable _) 1 0) = _
  have h (a : A) : q.expect (fun b => @ite ℝ (E a ∧ F b) (Classical.propDecidable _) 1 0) =
      (if E a then 1 else 0) * q.expect (fun b => if F b then 1 else 0) := by
    by_cases ha : E a <;> simp [ha]
  rw [congrArg p.expect (funext h)]
  unfold Law.expect
  simp only [← mul_assoc,Finset.sum_mul]

private theorem eventMass_train_constant (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) :
    (Law.pi fun _ : Fin n => tagInputLaw p hp hp').eventMass (fun x => ∀ i, x i = b) =
      (tagInputLaw p hp hp').mass b ^ n := by
  have he : (fun x : Fin n → Bool => ∀ i, x i = b) = (fun x => x = fun _ => b) :=
    funext (fun x => propext ⟨funext,fun h i => congrFun h i⟩)
  rw [he,Law.eventMass_eq_sum]
  simp [Law.pi]

private theorem eventMass_column_training (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) :
    (columnLaw n p hp hp').eventMass (fun z => ∀ i, z.1 i = b) = (tagInputLaw p hp hp').mass b ^ n := by
  have he : (fun z : (Fin n → Bool) × Bool => ∀ i, z.1 i = b) =
      (fun z => (∀ i, z.1 i = b) ∧ (fun _ : Bool => True) z.2) := by simp
  rw [columnLaw,he,eventMass_both (Law.pi fun _ : Fin n => tagInputLaw p hp hp') (tagInputLaw p hp hp')
    (fun x : Fin n → Bool => ∀ i, x i = b) (fun _ : Bool => True),eventMass_train_constant]
  simp [Law.eventMass]

private theorem eventMass_column_all_false (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (columnLaw n p hp hp').eventMass (fun z => (∀ i, z.1 i = false) ∧ z.2 = false) =
      (1-p)^n*(1-p) := by
  rw [columnLaw,eventMass_both (Law.pi fun _ : Fin n => tagInputLaw p hp hp') (tagInputLaw p hp hp')
    (fun x : Fin n → Bool => ∀ i, x i = false) (· = false),eventMass_train_constant,Law.eventMass_eq_sum]
  simp [tagInputLaw]

private theorem eventMass_column_index {r n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (j : Fin r) (E : ((Fin n → Bool) × Bool) → Prop) :
    (productLaw r n p hp hp').eventMass (fun x => E (x j)) =
      (columnLaw n p hp hp').eventMass E := by
  have he : (fun x : Outcome r n => E (x j)) = (fun x => ∀ k, k = j → E (x k)) := by
    ext x
    exact ⟨fun h _ hk => hk ▸ h,fun h => h j rfl⟩
  rw [productLaw,he,eventMass_all_columns _ (fun k z => k = j → E z)]
  have h (k : Fin r) : (columnLaw n p hp hp').eventMass (fun z => k = j → E z) =
      if k = j then (columnLaw n p hp hp').eventMass E else 1 := by
    by_cases he : k = j <;> simp [he,Law.eventMass]
  simp_rw [h]
  simp

theorem missingTag_mass_le {r n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (productLaw r n p hp hp').eventMass missingTag ≤ (r : ℝ)*p^n := by
  apply (Law.eventMass_exists_le (productLaw r n p hp hp') (fun j x => ∀ i, (x j).1 i = true)).trans_eq
  have h (j : Fin r) : (productLaw r n p hp hp').eventMass (fun x => ∀ i, (x j).1 i = true) = p^n := by
    rw [eventMass_column_index p hp hp' j (fun z => ∀ i, z.1 i = true),eventMass_column_training]
    rfl
  simp_rw [h]
  simp

private theorem eventMass_columns_in {r n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (M : Finset (Fin r)) (E : ((Fin n → Bool) × Bool) → Prop) :
    (productLaw r n p hp hp').eventMass (fun x => ∀ j ∈ M, E (x j)) =
      ((columnLaw n p hp hp').eventMass E)^M.card := by
  rw [productLaw,eventMass_all_columns _ (fun j z => j ∈ M → E z)]
  have h (j : Fin r) : (columnLaw n p hp hp').eventMass (fun z => j ∈ M → E z) =
      if j ∈ M then (columnLaw n p hp hp').eventMass E else 1 := by
    by_cases he : j ∈ M <;> simp [he,Law.eventMass]
  simp_rw [h]
  rw [Finset.prod_ite_mem_eq,Finset.prod_const]

private theorem eventMass_and_not {A : Type*} [Fintype A] (p : Law A) (E F : A → Prop) :
    p.eventMass (fun z => E z ∧ ¬F z) = p.eventMass E - p.eventMass (fun z => E z ∧ F z) := by
  rw [Law.eventMass,Law.eventMass,Law.eventMass,← Law.expect_sub]
  apply congrArg p.expect
  funext z
  by_cases he : E z <;> by_cases hf : F z <;> simp [he,hf]

theorem needsSharedGuess_mass {r n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (M : Finset (Fin r)) :
    (productLaw r n p hp hp').eventMass (needsSharedGuess M) =
      (1-p)^(n*M.card)*(1-(1-p)^M.card) := by
  let E (x : Outcome r n) := ∀ j ∈ M, ∀ i, (x j).1 i = false
  let F (x : Outcome r n) := ∀ j ∈ M, (x j).2 = false
  have he : needsSharedGuess (n := n) M = fun x => E x ∧ ¬F x := by
    ext x
    apply and_congr_right (fun _ => ?_)
    simp [F, not_forall, Bool.not_eq_false]
  have hBoth : (fun x => E x ∧ F x) = (fun x => ∀ j ∈ M, (∀ i, (x j).1 i = false) ∧ (x j).2 = false) := by
    ext x
    exact ⟨fun h j hj => ⟨h.1 j hj,h.2 j hj⟩,fun h => ⟨fun j hj => (h j hj).1,fun j hj => (h j hj).2⟩⟩
  rw [he,eventMass_and_not,hBoth,eventMass_columns_in p hp hp' M (fun z => (∀ i, z.1 i = false) ∧ z.2 = false),
    eventMass_column_all_false]
  change (productLaw r n p hp hp').eventMass (fun x => ∀ j ∈ M, ∀ i, (x j).1 i = false) -
    ((1-p)^n*(1-p))^M.card = _
  rw [eventMass_columns_in p hp hp' M (fun z => ∀ i, z.1 i = false),eventMass_column_training,mul_pow,pow_mul]
  simp [tagInputLaw, mul_sub]

theorem needsSharedGuess_mass_le {r n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hsmall : (1-p)^n ≤ 1/2) (M : Finset (Fin r)) :
    (productLaw r n p hp hp').eventMass (needsSharedGuess M) ≤ p*(1-p)^n := by
  rw [needsSharedGuess_mass]
  simpa using maximalTagEvent_probability_le (q := 1-p) (sub_nonneg.mpr hp') (by linarith) hsmall M.card

end LeanPapers.DirectSums.Risk.OrderedTagReader
