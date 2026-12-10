import LeanPapers.DirectSums.DSInterpolation

/-! The strict directional-fiber bound from Lemma D.1. -/

namespace LeanPapers.DirectSums.DS

open scoped BigOperators

variable {Y : Type*} {n k a : ℕ}

/-- Rows of a trace with a specified coordinate deletion. -/
noncomputable def deletionFiber (V : Finset (Fin (n + 1) → Y))
    (i : Fin (n + 1)) (z : Fin n → Y) : Finset (Fin (n + 1) → Y) := by
  classical
  exact V.filter (fun x => deleteCoord i x = z)

@[simp] theorem mem_deletionFiber {V : Finset (Fin (n + 1) → Y)}
    {i : Fin (n + 1)} {z : Fin n → Y} {x : Fin (n + 1) → Y} :
    x ∈ deletionFiber V i z ↔ x ∈ V ∧ deleteCoord i x = z := by
  classical
  simp [deletionFiber]

/-- The number of rows exceeding the capacity `k`, summed over fibers in one direction. -/
noncomputable def directionExcess (V : Finset (Fin (n + 1) → Y))
    (i : Fin (n + 1)) (k : ℕ) : ℕ := by
  classical
  exact ∑ z ∈ V.image (deleteCoord i), ((deletionFiber V i z).card - k)

private def evalFiberPolynomials (V : Finset (Fin (n + 1) → Y)) (ρ : Y → ℝ)
    (i : Fin (n + 1)) (z : Fin n → Y) :
    (Fin k → ℝ) →ₗ[ℝ] (↥(deletionFiber V i z) → ℝ) where
  toFun c x := ∑ j, c j * ρ (x.val i) ^ j.val
  map_add' c d := by
    funext x
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c d := by
    funext x
    simp [mul_assoc, Finset.mul_sum]

private theorem low_exponents_le [DecidableEq Y] {V : Finset (Fin (n + 1) → Y)} {ρ : Y → ℝ}
    {S : Finset (Fin (n + 1) → ℕ)}
    (hS : LinearIndependent ℝ (fun α : ↥S => monomialVector (V := V) ρ α.val))
    (i : Fin (n + 1)) :
    (S.filter (fun α => α i < k)).card ≤
      ∑ z ∈ V.image (deleteCoord i), min k (deletionFiber V i z).card := by
  classical
  let U := V.image (deleteCoord i)
  let T := S.filter (fun α => α i < k)
  let L (z : ↥U) := evalFiberPolynomials (k := k) V ρ i z.val
  let E (z : ↥U) := LinearMap.range (L z)
  let rowIndex (x : ↥V) : ↥U := ⟨deleteCoord i x.val, Finset.mem_image_of_mem _ x.property⟩
  let liftRow (x : ↥V) : ↥(deletionFiber V i (rowIndex x).val) :=
    ⟨x.val, mem_deletionFiber.mpr ⟨x.property, rfl⟩⟩
  let merge : (∀ z : ↥U, E z) →ₗ[ℝ] (↥V → ℝ) :=
    { toFun := fun e x => (e (rowIndex x)).val (liftRow x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let coef (α : ↥T) (z : ↥U) (j : Fin k) : ℝ :=
    if j.val = α.val i then evalMonomial ρ (α.val ∘ i.succAbove) z.val else 0
  let B (α : ↥T) (z : ↥U) : E z := ⟨L z (coef α z), ⟨coef α z, rfl⟩⟩
  have heval : merge ∘ B = fun α : ↥T => monomialVector (V := V) ρ α.val := by
    funext α x
    let t : Fin k := ⟨α.val i, (Finset.mem_filter.mp α.property).2⟩
    have ht (j : Fin k) : j.val = α.val i ↔ j = t :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    change (∑ j : Fin k, coef α (rowIndex x) j * ρ (x.val i) ^ j.val) = _
    rw [Finset.sum_eq_single t]
    · simp [coef, t, rowIndex, monomialVector, evalMonomial, deleteCoord,
        Fin.prod_univ_succAbove _ i, mul_comm]
    · intro j _ hj
      have hne : j.val ≠ α.val i := fun h => hj ((ht j).mp h)
      simp only [coef, if_neg hne, zero_mul]
    · simp
  let j : ↥T ↪ ↥S :=
    ⟨fun u => ⟨u.val, (Finset.mem_filter.mp u.property).1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun v : ↥S => v.val) h)⟩
  have hB : LinearIndependent ℝ B := by
    apply LinearIndependent.of_comp merge
    rw [heval]
    exact hS.comp j j.injective
  have hdim : ∀ z : ↥U, Module.finrank ℝ (E z) ≤ min k (deletionFiber V i z.val).card := by
    intro z
    apply le_min
    · simpa [E] using (L z).finrank_range_le
    · simpa [E] using (LinearMap.range (L z)).finrank_le
  calc
    T.card = Fintype.card ↥T := (Fintype.card_coe T).symm
    _ ≤ Module.finrank ℝ (∀ z : ↥U, E z) := hB.fintype_card_le_finrank
    _ = ∑ z : ↥U, Module.finrank ℝ (E z) := Module.finrank_pi_fintype ℝ
    _ ≤ ∑ z : ↥U, min k (deletionFiber V i z.val).card :=
      Finset.sum_le_sum (fun z _ => hdim z)
    _ = ∑ z ∈ U, min k (deletionFiber V i z).card := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach U (fun z => min k (deletionFiber V i z).card)

/-- Lemma D.1. A nonempty trace of rank-`k` dimension at most `a`
has total excess fiber size at most `a * (card V - 1)`. -/
theorem strict_fiber_bound (V : Finset (Fin (n + 1) → Y)) (hn : V.Nonempty)
    (hk : 0 < k) (hV : AtMost (↑V : Set (Fin (n + 1) → Y)) k a) :
    (∑ i, directionExcess V i k) ≤ a * (V.card - 1) := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_separating_labels V
  obtain ⟨S, hzero, hallowed, hcard, hind⟩ := exists_monomial_basis hV hn hk hρ
  have hexcess (i : Fin (n + 1)) :
      directionExcess V i k ≤ (S.filter (fun α => k ≤ α i)).card := by
    have hlow := low_exponents_le (k := k) hind i
    let U := V.image (deleteCoord i)
    change (S.filter (fun α => α i < k)).card ≤
      ∑ z ∈ U, min k (deletionFiber V i z).card at hlow
    have hsum : ∑ z ∈ U, (deletionFiber V i z).card = V.card :=
      (Finset.card_eq_sum_card_image (deleteCoord i) V).symm
    have hpart : (∑ z ∈ U, min k (deletionFiber V i z).card) + directionExcess V i k =
        V.card := by
      rw [directionExcess, ← Finset.sum_add_distrib, ← hsum]
      apply Finset.sum_congr rfl
      intro z _
      omega
    have hpartS : (S.filter (fun α => α i < k)).card +
        (S.filter (fun α => k ≤ α i)).card = V.card := by
      simpa [Nat.not_lt, hcard] using
        (Finset.card_filter_add_card_filter_not (s := S) (p := fun α => α i < k))
    omega
  calc
    (∑ i, directionExcess V i k) ≤ ∑ i, (S.filter (fun α => k ≤ α i)).card :=
      Finset.sum_le_sum (fun i _ => hexcess i)
    _ = ∑ α ∈ S, largeExponents k α := by
      simp only [largeExponents, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = ∑ α ∈ S.erase 0, largeExponents k α := by
      have hone : largeExponents k (0 : Fin (n + 1) → ℕ) = 0 := by
        simp [largeExponents, Nat.not_le_of_gt hk]
      simpa [hone] using (Finset.sum_erase_add S (fun α => largeExponents k α) hzero).symm
    _ ≤ ∑ _α ∈ S.erase 0, a :=
      Finset.sum_le_sum (fun α hα => hallowed α (Finset.mem_of_mem_erase hα))
    _ = a * (V.card - 1) := by
      simp [Finset.card_erase_of_mem hzero, hcard, Nat.mul_comm]

end LeanPapers.DirectSums.DS


