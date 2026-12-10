import LeanPapers.LowRankCuts.HeadEnergy

/-!
# Correlation loss on the deleted clique frequencies

The product identity below explains why a lost pair persists in products
with factors whose supports are disjoint from that pair. The analytic
bound measures the possible loss against a residual by the missed energy.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

def modeXor {I : Type*} (s t : Cube I) : Cube I :=
  fun i => Bool.xor (s i) (t i)

theorem walsh_mul_eq_xor {I : Type*} [Fintype I] [DecidableEq I] (s t x : Cube I) :
    walsh s x * walsh t x = walsh (modeXor s t) x := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold modeXor
  cases s i <;> cases t i <;> cases x i <;> norm_num [walshBit, bitValue, Bool.xor]

theorem walshDegree_xor_le {I : Type*} [Fintype I] [DecidableEq I] (s t : Cube I) :
    walshDegree (modeXor s t) ≤ walshDegree s + walshDegree t := by
  classical
  let S := Finset.univ.filter (fun i => s i = true)
  let T := Finset.univ.filter (fun i => t i = true)
  change (Finset.univ.filter (fun i => modeXor s t i = true)).card ≤ S.card + T.card
  refine (Finset.card_le_card (t := S ∪ T) ?_).trans (Finset.card_union_le _ _)
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  cases hs : s i <;> cases ht : t i <;> simp_all [modeXor, S, T]

/-- Combined Fourier frequency of a single monomial in the product expansion. -/
def productMode {I : Type*} : List (Cube I) → Cube I
  | [] => fun _ => false
  | m :: rest => modeXor m (productMode rest)

theorem walsh_productMode {I : Type*} [Fintype I] [DecidableEq I]
    (L : List (Cube I)) (x : Cube I) :
    walsh (productMode L) x = (L.map (fun s => walsh s x)).prod := by
  induction L with
  | nil => simp [productMode, walsh, walshBit]
  | cons s rest ih =>
    simp only [productMode, List.map_cons, List.prod_cons]
    rw [← walsh_mul_eq_xor, ih]

theorem productMode_zero_of_absent {I : Type*} {L : List (Cube I)} {v : I}
    (h : ∀ t ∈ L, t v = false) :
    productMode L v = false := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    have ht := h t List.mem_cons_self
    have hL := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp [productMode, modeXor, ht, hL]

/-- A dropped pair from a regular cluster persists in the resulting
frequency when it is absent from all other factors, including the short term. -/
theorem removedPair_persists {I : Type*} {s : Cube I} {L : List (Cube I)}
    {u v : I} (hu : s u = true) (hv : s v = true)
    (hL : ∀ t ∈ L, t u = false ∧ t v = false) :
    productMode (s :: L) u = true ∧ productMode (s :: L) v = true := by
  have h₁ : productMode L u = false := productMode_zero_of_absent (fun t ht => (hL t ht).1)
  have h₂ : productMode L v = false := productMode_zero_of_absent (fun t ht => (hL t ht).2)
  simp [productMode, modeXor, hu, hv, h₁, h₂]

theorem correlation_walsh_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (f : Cube I → ℝ) (a : Cube I → ℝ) :
    correlation f (fun x => ∑ s, a s * walsh s x) = ∑ s, walshCoeff f s * a s := by
  classical
  calc
    _ = ∑ s : Cube I, average (fun x => f x * (a s * walsh s x)) := by
      simp only [correlation, average, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      have he : (fun x => f x * (a s * walsh s x)) =
          (fun x => (f x * walsh s x) * a s) := by
        funext x
        ring
      rw [he, average_mul_const]
      rfl

theorem correlation_walsh_spectral {I : Type*} [Fintype I] [DecidableEq I]
    (f g : Cube I → ℝ) :
    correlation f g = ∑ s, walshCoeff f s * walshCoeff g s :=
  (congrArg (correlation f) (funext (walsh_inversion g))).trans
    (correlation_walsh_expansion f (walshCoeff g))

/-- Cauchy–Schwarz when the error is supported on a prescribed mask. -/
theorem correlation_le_sqrt_mask {I : Type*} [Fintype I] [DecidableEq I]
    (f e : Cube I → ℝ) (P : Cube I → Prop)
    (he : ∀ s, ¬P s → walshCoeff e s = 0) :
    |correlation f e| ≤
      Real.sqrt (∑ s : Cube I, if P s then walshCoeff f s ^ 2 else 0) * l2Norm e := by
  classical
  let z (s : Cube I) := if P s then walshCoeff f s else 0
  let M := ∑ s : Cube I, if P s then walshCoeff f s ^ 2 else 0
  have hM : 0 ≤ M := Finset.sum_nonneg (fun s _ => by split <;> positivity)
  have heq : correlation f e = ∑ s : Cube I, z s * walshCoeff e s := by
    rw [correlation_walsh_spectral]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : P s <;> simp [z, hs, he s]
  have hsum : (∑ s : Cube I, z s ^ 2) = M := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : P s <;> simp [z, hs]
  change _ ≤ Real.sqrt M * l2Norm e
  apply (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hM]
  change (correlation f e)^2 ≤ M * (l2Norm e)^2
  rw [l2Norm_sq, heq, ← hsum, ← walsh_parseval e]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (walshCoeff e)

/-- The missed-energy correlation estimate after averaging over head fibers.
The hypothesis on the error is obtained by the disjoint-support argument
for the independent-cluster part of the product expansion. -/
theorem average_cliqueMask_loss_le {H I : Type*} [Fintype H] [Fintype I]
    [DecidableEq H] [DecidableEq I] (f : Cube (H ⊕ I) → ℝ)
    (e : Cube H → Cube I → ℝ) (missed : Finset (I × I)) (D : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hmask : ∀ h s, ¬(walshDegree s + Fintype.card H ≤ D ∧ hasMissedPair missed s) →
      walshCoeff (e h) s = 0)
    (hnorm : ∀ h, l2Norm (e h) ≤ B) :
    |average (fun h : Cube H => correlation (fun x => f (sumCube h x)) (e h))| ≤
      B * Real.sqrt (average (fiberMissedEnergy f missed D)) := by
  classical
  let M := fiberMissedEnergy f missed D
  have hM (h : Cube H) : 0 ≤ M h :=
    Finset.sum_nonneg (fun s _ => by split <;> positivity)
  have hpoint (h : Cube H) :
      |correlation (fun x => f (sumCube h x)) (e h)| ≤ B * Real.sqrt (M h) := by
    calc
      _ ≤ Real.sqrt (M h) * l2Norm (e h) := by
        let P (s : Cube I) := walshDegree s + Fintype.card H ≤ D ∧ hasMissedPair missed s
        have heq : (∑ s : Cube I, @ite ℝ (P s) (Classical.propDecidable (P s))
            (walshCoeff (fun x => f (sumCube h x)) s ^ 2) 0) = M h := by
          unfold M fiberMissedEnergy
          apply Finset.sum_congr rfl
          intro s _
          by_cases hs : P s
          · simp [P] at hs
            simp [P, hs]
          · have hs' : ¬ (walshDegree s + Fintype.card H ≤ D ∧ hasMissedPair missed s) := hs
            simp [P, hs']
        have hl := correlation_le_sqrt_mask (fun x : Cube I => f (sumCube h x)) (e h) P (hmask h)
        rw [heq] at hl
        exact hl
      _ ≤ _ := by
        rw [mul_comm (Real.sqrt (M h))]
        exact mul_le_mul_of_nonneg_right (hnorm h) (Real.sqrt_nonneg _)
  have hsqrt : average (fun h : Cube H => Real.sqrt (M h)) ≤ Real.sqrt (average M) := by
    have hm := abs_correlation_le (fun h : Cube H => Real.sqrt (M h)) (fun _ => 1)
    have hcorr : correlation (fun h : Cube H => Real.sqrt (M h)) (fun _ => 1) =
        average (fun h : Cube H => Real.sqrt (M h)) := by
      simp [correlation]
    have hs₁ : l2Norm (fun _ : Cube H => 1) = 1 := by
      simp [l2Norm, l2Sq, average_const]
    have hsM : l2Norm (fun h : Cube H => Real.sqrt (M h)) = Real.sqrt (average M) := by
      simp_rw [l2Norm, l2Sq, Real.sq_sqrt (hM _)]
    rw [hcorr, hs₁, hsM, mul_one] at hm
    exact (le_abs_self _).trans hm
  calc
    _ ≤ average (fun h : Cube H => |correlation (fun x => f (sumCube h x)) (e h)|) :=
      abs_average_le _
    _ ≤ average (fun h : Cube H => B * Real.sqrt (M h)) := average_mono hpoint
    _ = B * average (fun h : Cube H => Real.sqrt (M h)) := average_const_mul _ B
    _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt hB

end
end LeanPapers.LowRankCuts

