import LeanPapers.LowRankCuts.MarkedCutOrder

/-! The Fourier support of the independent-cluster masking loss (B.10). -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def realWalshExpansion (a : Cube I → ℝ) (x : Cube I) : ℝ := ∑ s, a s*walsh s x

def retainedRealModes (keep : Cube I → Prop) (a : Cube I → ℝ) (s : Cube I) : ℝ :=
  if keep s then a s else 0

def realProductMaskDifference (a : A → Cube I → ℝ) (keep : A → Cube I → Prop) (x : Cube I) : ℝ :=
  (∏ i, realWalshExpansion (a i) x) - ∏ i, realWalshExpansion (retainedRealModes (keep i) (a i)) x

omit [DecidableEq A] in
private theorem walshDegree_productMode_le (L : List (Cube I)) :
    walshDegree (productMode L) ≤ (L.map walshDegree).sum := by
  induction L with
  | nil => simp [productMode, walshDegree]
  | cons s L ih =>
    exact (walshDegree_xor_le s (productMode L)).trans (Nat.add_le_add_left ih _)

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
private theorem product_mask_coeff (a : A → Cube I → ℝ) (keep : A → Cube I → Prop)
    (s : A → Cube I) :
    (∏ i, retainedRealModes (keep i) (a i) (s i)) =
      if ∀ i, keep i (s i) then (∏ i, a i (s i)) else 0 := by
  by_cases h : ∀ i, keep i (s i)
  · rw [if_pos h]
    exact Finset.prod_congr rfl (fun i _ => if_pos (h i))
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem realWalshProduct_expansion (a : A → Cube I → ℝ) (x : Cube I) :
    (∏ i, realWalshExpansion (a i) x) = ∑ s : A → Cube I,
      (∏ i, a i (s i)) * ∏ i, walsh (s i) x := by
  unfold realWalshExpansion
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

/-- The difference between a product and its masked version is supported
only on low-degree frequencies with a missed pair. For a removed mode,
the supports of every other factor omit both of its missed coordinates.
The short factor can be one of the factors whose mask is always true. -/
theorem productMaskDifference_supported (a : A → Cube I → ℝ) (keep : A → Cube I → Prop)
    (B : A → Finset I) (missed : Finset (I × I)) (D : ℕ)
    (hB : ∀ i s, a i s ≠ 0 → modeWithin (B i) s)
    (hremove : ∀ i s, a i s ≠ 0 → ¬keep i s → ∃ p ∈ missed, s p.1 = true ∧ s p.2 = true ∧
      ∀ j, j ≠ i → p.1 ∉ B j ∧ p.2 ∉ B j)
    (hdegree : ∀ s : A → Cube I, (∀ i, a i (s i) ≠ 0) → (∑ i, walshDegree (s i)) ≤ D)
    (u : Cube I) (hu : ¬(walshDegree u ≤ D ∧ hasMissedPair missed u)) :
    walshCoeff (realProductMaskDifference a keep) u = 0 := by
  let Δ (s : A → Cube I) := (∏ i, a i (s i)) - ∏ i, retainedRealModes (keep i) (a i) (s i)
  have he (x : Cube I) : realProductMaskDifference a keep x =
      ∑ s : A → Cube I, Δ s * ∏ i, walsh (s i) x := by
    unfold realProductMaskDifference
    rw [realWalshProduct_expansion, realWalshProduct_expansion, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => (sub_mul _ _ _).symm)
  have hex : walshCoeff (realProductMaskDifference a keep) u =
      ∑ s : A → Cube I, Δ s * correlation (fun x => ∏ i, walsh (s i) x) (walsh u) := by
    unfold walshCoeff correlation
    simp_rw [he, Finset.sum_mul, mul_assoc, average_finset_sum, average_const_mul]
  rw [hex]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hΔ : Δ s = 0
  · rw [hΔ, zero_mul]
  have hbad : ∃ i, ¬keep i (s i) := by
    by_contra hh
    push Not at hh
    exact hΔ (by simp [Δ, product_mask_coeff a keep s, hh])
  have hnz (i : A) : a i (s i) ≠ 0 := by
    intro h
    have ha : (∏ j, a j (s j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ _) h
    obtain ⟨j,hj⟩ := hbad
    have hb : (∏ j, retainedRealModes (keep j) (a j) (s j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    apply hΔ
    change (∏ j, a j (s j)) - (∏ j, retainedRealModes (keep j) (a j) (s j)) = 0
    rw [ha, hb, sub_self]
  obtain ⟨i, hi⟩ := hbad
  obtain ⟨p, hp, hp₁, hp₂, habs⟩ := hremove i (s i) (hnz i) hi
  let rest := ((Finset.univ : Finset A).erase i).toList.map s
  let mode := productMode (s i :: rest)
  have hrest (t : Cube I) (ht : t ∈ rest) : t p.1 = false ∧ t p.2 = false := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    have hne := Finset.ne_of_mem_erase (Finset.mem_toList.mp hj)
    have h := hB j (s j) (hnz j)
    exact ⟨Bool.eq_false_of_not_eq_true (fun he => (habs j hne).1 (h _ he)),
      Bool.eq_false_of_not_eq_true (fun he => (habs j hne).2 (h _ he))⟩
  have hm := removedPair_persists hp₁ hp₂ hrest
  have hd : walshDegree mode ≤ D := by
    have hdeg := walshDegree_productMode_le (s i :: rest)
    simp only [rest, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      Finset.sum_map_toList] at hdeg
    exact hdeg.trans ((Finset.add_sum_erase _ (fun j : A => walshDegree (s j))
      (Finset.mem_univ i)).le.trans (hdegree s hnz))
  have hprod (x : Cube I) : (∏ j, walsh (s j) x) = walsh mode x := by
    unfold mode
    rw [walsh_productMode]
    simp only [rest, List.map_cons, List.prod_cons, List.map_map, Function.comp_def, Finset.prod_map_toList]
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hne : mode ≠ u := fun h => hu ⟨h ▸ hd, ⟨p,hp,h ▸ hm.1,h ▸ hm.2⟩⟩
  rw [show (fun x => ∏ j, walsh (s j) x) = walsh mode from funext hprod,
    walsh_orthonormal, if_neg hne, mul_zero]

end
end LeanPapers.LowRankCuts
