import LeanPapers.DirectSums.RoutedBackgroundCompression

/-! Strictly interior finite-label compression endpoints. -/

namespace LeanPapers.DirectSums.Lists

open Staggered

/-- Staggering the full ordinary blocks yields the sharper lower
endpoint for strictly interior prescribed PAC widths. -/
theorem exists_finite_label_lower_endpoint_interior {a b k l : ℕ}
    (hk : 2 ≤ k) (hka : k < a) (hl : 2 ≤ l) (hlb : l < b) :
    ∃ (X : Type) (F : PartialClass X (Fin a)) (G : PartialClass X (Fin b)),
      Countable X ∧ Nondegenerate F ∧ Nondegenerate G ∧
      (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G, ∀ x, ∃ v, g x = some v) ∧
      ExactPACListWidth F k ∧ ExactPACListWidth G l ∧
      ExactCompression F a ∧ ExactCompression G b ∧
      ExactCompression (product F G) (max (a*l) (k*b)) := by
  classical
  let r := max a b
  let A (side : Bool) := if side then b else a
  let w := widthSchedule a b 1 1
  have hwA (d : ℕ) (side : Bool) : w d side ≤ A side := by
    cases side <;> simp only [w,widthSchedule,A,Bool.false_eq_true,if_false,if_true] <;> split <;>
      (try split) <;> omega
  have hPos (d : ℕ) (side : Bool) : 0 < w d side := by
    cases side <;> simp only [w,widthSchedule,Bool.false_eq_true,if_false,if_true] <;> split <;>
      (try split) <;> omega
  have hpow (d : ℕ) (side : Bool) : w d side ≤ 2^(r+1) := by
    have he : A side ≤ r := by cases side <;> simp [A,r]
    exact ((hwA d side).trans he).trans
      (Nat.le_of_lt ((Nat.lt_succ_self r).trans (Nat.lt_pow_self (by decide : 1 < 2))))
  obtain ⟨B,routers⟩ := makeRoutedSequence (r := r) hPos hwA hpow
  let F := margin B false
  let G := margin B true
  have hbF (n : ℕ) : ∃ j ≥ n, a ≤ w j false :=
    ⟨3*n,by omega,by simp [w,widthSchedule]⟩
  have hbG (n : ℕ) : ∃ j ≥ n, b ≤ w j true :=
    ⟨3*n+1,by omega,by
      have he : (3*n+1)%3 = 1 := by omega
      simp [w,widthSchedule,he]⟩
  have hF : ExactCompression F a :=
    ⟨by omega,by simpa using compressible_full_alphabet F,fun j _ h => le_of_not_gt
      (fun hlt => margin_lower B false hbF j hlt h.polynomialCover)⟩
  have hG : ExactCompression G b :=
    ⟨by omega,by simpa using compressible_full_alphabet G,fun j _ h => le_of_not_gt
      (fun hlt => margin_lower B true hbG j hlt h.polynomialCover)⟩
  let bg (side : Bool) := if side then l-1 else k-1
  have hbaF : k-1 ≤ a := by omega
  have hbaG : l-1 ≤ b := by omega
  have hposF : 0 < k-1 := by omega
  have hposG : 0 < l-1 := by omega
  have hk' : k-1+1 = k := Nat.sub_add_cancel (by omega)
  have hl' : l-1+1 = l := Nat.sub_add_cancel (by omega)
  let F' := FiniteBackground.complete F (k-1)
  let G' := FiniteBackground.complete G (l-1)
  have hBF : ExactCompression F' a := FiniteBackground.exactCompression_complete hF hposF hbaF
  have hBG : ExactCompression G' b := FiniteBackground.exactCompression_complete hG hposG hbaG
  have hKF : ExactPACListWidth F' k := hk' ▸
    FiniteBackground.exactPAC_complete_interior (staggered_pacListLearnable_one B false) hF hposF
      (hk'.symm ▸ hka)
  have hKG : ExactPACListWidth G' l := hl' ▸
    FiniteBackground.exactPAC_complete_interior (staggered_pacListLearnable_one B true) hG hposG
      (hl'.symm ▸ hlb)
  have hFn : Nondegenerate F' := FiniteBackground.nondegenerate (nondegenerate_margin B false) hposF hbaF
  have hGn : Nondegenerate G' := FiniteBackground.nondegenerate (nondegenerate_margin B true) hposG hbaG
  have hBGa (side : Bool) : bg side ≤ A side := by cases side <;> assumption
  have hSame (d : ℕ) :
      min (A false) (bg false+w d false)*min (A true) (bg true+w d true) ≤ max (a*l) (k*b) := by
    by_cases h₀ : d%3 = 0
    · change min a (k-1+w d false)*min b (l-1+w d true) ≤ _
      simp only [w,widthSchedule,if_pos h₀,Bool.false_eq_true,if_false,if_true,hl']
      exact (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans (le_max_left _ _)
    · by_cases h₁ : d%3 = 1
      · change min a (k-1+w d false)*min b (l-1+w d true) ≤ _
        simp only [w,widthSchedule,if_neg h₀,if_pos h₁,Bool.false_eq_true,if_false,if_true,hk']
        exact (Nat.mul_le_mul (min_le_right _ _) (min_le_left _ _)).trans (le_max_right _ _)
      · change min a (k-1+w d false)*min b (l-1+w d true) ≤ _
        simp only [w,widthSchedule,if_neg h₀,if_neg h₁,Bool.false_eq_true,if_false,if_true,hk',hl']
        exact (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans (le_max_left _ _)
  have hPair : max (A false*(bg true+1)) ((bg false+1)*A true) ≤ max (a*l) (k*b) := by
    change max (a*(l-1+1)) ((k-1+1)*b) ≤ _
    rw [hk',hl']
  have hC : Compressible (product F' G') (max (a*l) (k*b)) :=
    RoutedProduct.backgroundCompressible (buildNetwork B routers) bg hBGa hPair hSame
  have hMin (j : ℕ) (hJ : Compressible (product F' G') j) : max (a*l) (k*b) ≤ j := by
    apply max_le
    · exact hBF.mul_le_of_cartesianShatters hFn hKG.1 (hKG.cartesianShatters hl) hJ
    · obtain ⟨C⟩ := hJ
      rw [mul_comm]
      exact hBG.mul_le_of_cartesianShatters hGn hKF.1 (hKF.cartesianShatters hk) ⟨C.swapFactors⟩
  letI (d : ℕ) : Fintype (B.stage d).X := (B.stage d).finiteX
  refine ⟨StageInput B,F',G',inferInstance,hFn,hGn,FiniteBackground.total,FiniteBackground.total,
    hKF,hKG,hBF,hBG,?_,hC,fun j _ h => hMin j h⟩
  exact (Nat.mul_pos hBF.1 hKG.1).trans_le (le_max_left _ _)


/-- Each endpoint of the finite-label compression interval is
attained for every feasible prescribed pair of marginal widths. -/
theorem exists_finite_label_compression_endpoints {a b k l c : ℕ}
    (h₁ : (a = 1 ∧ k = 1) ∨ (2 ≤ k ∧ k ≤ a))
    (h₂ : (b = 1 ∧ l = 1) ∨ (2 ≤ l ∧ l ≤ b))
    (endpoint : c = max (a*l) (k*b) ∨ c = a*b) :
    ∃ (X Z Y V : Type) (_ : Fintype Y) (_ : Fintype V)
      (F : PartialClass X Y) (G : PartialClass Z V),
        Countable X ∧ Countable Z ∧ Fintype.card Y = a ∧ Fintype.card V = b ∧
        (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G, ∀ z, ∃ v, g z = some v) ∧
        ExactCompression F a ∧ ExactCompression G b ∧ ExactPACListWidth F k ∧ ExactPACListWidth G l ∧
        ExactCompression (product F G) c := by
  have hka : k ≤ a := h₁.elim (fun h => by simp [h.1,h.2]) And.right
  have hlb : l ≤ b := h₂.elim (fun h => by simp [h.1,h.2]) And.right
  by_cases hs : k = a ∨ l = b
  · have he : max (a*l) (k*b) = a*b := by
      apply le_antisymm
      · exact max_le (Nat.mul_le_mul_left _ hlb) (Nat.mul_le_mul_right _ hka)
      · rcases hs with h | h
        · rw [h]
          exact le_max_right _ _
        · rw [h]
          exact le_max_left _ _
    have hc : c = a*b := endpoint.elim (fun h => h.trans he) id
    subst c
    exact exists_finite_label_endpoints_of_one_saturated h₁ h₂ hs
  · push Not at hs
    have hk : 2 ≤ k := h₁.elim (fun h => False.elim (hs.1 (h.2.trans h.1.symm))) And.left
    have hl : 2 ≤ l := h₂.elim (fun h => False.elim (hs.2 (h.2.trans h.1.symm))) And.left
    have hklt : k < a := lt_of_le_of_ne hka hs.1
    have hllt : l < b := lt_of_le_of_ne hlb hs.2
    have H : ∃ (X : Type) (F : PartialClass X (Fin a)) (G : PartialClass X (Fin b)),
        Countable X ∧ Nondegenerate F ∧ Nondegenerate G ∧
        (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G, ∀ x, ∃ v, g x = some v) ∧
        ExactPACListWidth F k ∧ ExactPACListWidth G l ∧
        ExactCompression F a ∧ ExactCompression G b ∧ ExactCompression (product F G) c := by
      rcases endpoint with rfl | rfl
      · exact exists_finite_label_lower_endpoint_interior hk hklt hl hllt
      · exact exists_finite_label_upper_endpoint_interior hk hklt hl hllt
    obtain ⟨X,F,G,hX,_,_,hFt,hGt,hKF,hKG,hBF,hBG,hC⟩ := H
    exact ⟨X,X,Fin a,Fin b,inferInstance,inferInstance,F,G,hX,hX,Fintype.card_fin a,Fintype.card_fin b,
      hFt,hGt,hBF,hBG,hKF,hKG,hC⟩

end LeanPapers.DirectSums.Lists
