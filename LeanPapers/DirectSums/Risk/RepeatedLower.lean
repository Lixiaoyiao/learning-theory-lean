import LeanPapers.DirectSums.Risk.RealizableLower
import Mathlib.Logic.Equiv.Fin.Basic

/-! Independent-axis lower bounds for repeated learning tasks. -/

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*}

/-- An anchored cube has independent copies along the axes of the repeated
domain. This construction applies to finite and countable risk models. -/
theorem exists_anchoredCube_power
    {H : Set (X → Y)} {m r : ℕ} {C : Finset (Fin m → Y)} (hC : DS.Cube 1 C)
    (point : Option (Fin m) → X) (anchorLabel : Y)
    (hreal : ∀ a ∈ C, ∃ h ∈ H, h (point none) = anchorLabel ∧ ∀ i, h (point (some i)) = a i) :
    ∃ (rows : Finset (Fin (r*m) → Fin r → Y)) (p : Option (Fin (r*m)) → Fin r → X),
      DS.Cube 1 rows ∧ ∀ a ∈ rows, ∃ h ∈ conceptPower H r,
        h (p none) = (fun _ => anchorLabel) ∧ ∀ i, h (p (some i)) = a i := by
  classical
  let axis : Fin (r * m) ≃ Fin r × Fin m := finProdFinEquiv.symm
  let index := Fintype.piFinset (fun _ : Fin r => C)
  let encode (t : Fin r → Fin m → Y) (k : Fin (r * m)) (j : Fin r) : Y :=
    if j = (axis k).1 then t j (axis k).2 else anchorLabel
  let rows := index.image encode
  have hcube : DS.Cube 1 rows := by
    refine ⟨?_, ?_⟩
    · obtain ⟨a, ha⟩ := hC.nonempty
      refine ⟨encode (fun _ => a), Finset.mem_image.mpr ⟨fun _ => a, ?_, rfl⟩⟩
      exact Fintype.mem_piFinset.mpr (fun _ => ha)
    · intro a ha k
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
      let i := (axis k).1
      let l := (axis k).2
      obtain ⟨v, hv, hvRows⟩ := hC.fiber (t i) ((Fintype.mem_piFinset.mp ht) i) l
      let extend (u : Fin 2) : Fin r → Fin m → Y := Function.update t i (v u)
      refine ⟨fun u => encode (extend u), ?_, ?_⟩
      · intro u u' hueq
        apply hv
        funext j
        have h := congrFun (congrFun hueq (axis.symm (i, j))) i
        simpa [encode, extend] using h
      · intro u
        refine ⟨Finset.mem_image.mpr ⟨extend u, ?_, rfl⟩, ?_⟩
        · apply Fintype.mem_piFinset.mpr
          intro j
          by_cases hj : j = i
          · subst j
            simpa [extend] using (hvRows u).1
          · simpa [extend, Function.update_of_ne hj] using (Fintype.mem_piFinset.mp ht) j
        · intro k' hk'
          funext j
          by_cases hj : j = (axis k').1
          · subst j
            by_cases hki : (axis k').1 = i
            · have hkl : (axis k').2 ≠ l := by
                intro hkl
                exact hk' (axis.injective (Prod.ext hki hkl))
              simpa [encode, extend, hki] using (hvRows u).2 _ hkl
            · simp [encode, extend, Function.update_of_ne hki]
          · simp [encode, hj]
  let productPoint (j : Option (Fin (r * m))) (i : Fin r) : X :=
    match j with
    | none => point none
    | some k => if i = (axis k).1 then point (some (axis k).2) else point none
  have hproduct : ∀ a ∈ rows, ∃ h ∈ conceptPower H r,
      h (productPoint none) = (fun _ => anchorLabel) ∧
      ∀ k, h (productPoint (some k)) = a k := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    choose f hf hfAnchor hfAxis using (fun i => hreal (t i) ((Fintype.mem_piFinset.mp ht) i))
    refine ⟨fun x i => f i (x i), ⟨f, hf, rfl⟩, funext hfAnchor, ?_⟩
    intro k
    funext i
    by_cases hi : i = (axis k).1
    · simpa [productPoint, encode, hi] using hfAxis i (axis k).2
    · simpa [productPoint, encode, hi] using hfAnchor i
  exact ⟨rows,productPoint,hcube,hproduct⟩

variable [Fintype X] [Fintype Y]

/-- Risk on the independent axes of the repeated anchored cube. -/
theorem distributionFreeRealizableRisk_power_anchored_cube_lower
    {H : Set (X → Y)} {m n r : ℕ} {C : Finset (Fin m → Y)} (hC : DS.Cube 1 C)
    (hm : 0 < m) (hr : 0 < r) (point : Option (Fin m) → X) (anchorLabel : Y)
    (hreal : ∀ a ∈ C, ∃ h ∈ H, h (point none) = anchorLabel ∧ ∀ i, h (point (some i)) = a i) :
    ((r * m : ℕ) : ℝ) / (8 * (max (r * m) n : ℕ)) ≤
      distributionFreeRealizableRisk (conceptPower H r) n := by
  obtain ⟨rows,p,hcube,hlift⟩ := exists_anchoredCube_power (r := r) hC point anchorLabel hreal
  exact distributionFreeRealizableRisk_anchored_cube_lower hcube (Nat.mul_pos hr hm)
    p (fun _ => anchorLabel) hlift

/-- Pinning one direction of a DS pseudocube yields `r * m` independent varying
directions in the repeated class when the marginal witness has dimension `m + 1`. -/
theorem distributionFreeRealizableRisk_power_lower_of_hasDim
    {H : Set (X → Y)} {m n r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hd : DS.HasDim H 1 (m + 1)) :
    ((r * m : ℕ) : ℝ) / (8 * (max (r * m) n : ℕ)) ≤
      distributionFreeRealizableRisk (conceptPower H r) n := by
  obtain ⟨x₀, y₀, x, C, hC, hreal⟩ := hd.pin
  let point (q : Option (Fin m)) : X := q.elim x₀ x
  exact distributionFreeRealizableRisk_power_anchored_cube_lower hC hm hr point y₀ (by
    intro a ha
    obtain ⟨h, ⟨hhH, hanchor⟩, haxis⟩ := hreal a ha
    exact ⟨h, hhH, hanchor, fun i => (haxis i).symm⟩)

/-- A pair of concepts that agree at an anchor and disagree elsewhere yields the
rank-one lower bound with `r` independent directions. -/
theorem distributionFreeRealizableRisk_power_lower_of_agree_disagree
    {H : Set (X → Y)} {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H)
    (anchor varied : X) (hEq : f anchor = g anchor) (hNe : f varied ≠ g varied)
    (n r : ℕ) (hr : 0 < r) :
    (r : ℝ) / (8 * (max r n : ℕ)) ≤ distributionFreeRealizableRisk (conceptPower H r) n := by
  classical
  let row (i : Fin 2) : Fin 1 → Y := fun _ => if i = 0 then f varied else g varied
  let C := Finset.univ.image row
  have hrow : Function.Injective row := by
    intro i j h
    have he := congrFun h 0
    fin_cases i <;> fin_cases j <;> simp_all [row]
  have hcube : DS.Cube 1 C := by
    refine ⟨⟨row 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩, ?_⟩
    intro a _ i
    refine ⟨row, hrow, fun t => ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, ?_⟩⟩
    intro j hj
    exact (hj (Subsingleton.elim j i)).elim
  let point (i : Option (Fin 1)) : X := i.elim anchor (fun _ => varied)
  have hreal : ∀ a ∈ C, ∃ h ∈ H, h (point none) = f anchor ∧ ∀ i, h (point (some i)) = a i := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    fin_cases i
    · exact ⟨f, hf, rfl, fun _ => by simp [point, row]⟩
    · exact ⟨g, hg, hEq.symm, fun _ => by simp [point, row]⟩
  simpa only [Nat.mul_one] using
    distributionFreeRealizableRisk_power_anchored_cube_lower hcube (by decide) hr point (f anchor) hreal

end LeanPapers.DirectSums.Risk
