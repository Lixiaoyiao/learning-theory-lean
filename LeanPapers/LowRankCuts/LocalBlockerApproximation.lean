import LeanPapers.LowRankCuts.ShallowDNFWalsh

/-! E.2's concrete comparator approximation after conditioning each blocker
family on its own accepting term. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

private theorem compatible_iff_after_fixed {I : Type*} (c d : Conjunction I) :
    c.Compatible d ↔ d.headCompatible c.support c.value := by
  constructor
  · rintro ⟨z,hc,hd⟩ i hi hj
    exact (hc i hj).symm.trans (hd i hi)
  · intro ha
    let z := fiberInput c.support c.value d.value
    refine ⟨z,fun i hi => if_pos hi,?_⟩
    exact (Conjunction.holds_fiberInput d c.support c.value d.value).mpr
      ⟨ha,fun _ _ => rfl⟩

private def conditionedBlockers {n m : ℕ} (terms : Fin m → Conjunction (Fin n))
    (blockers : Fin m → Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  (blockers i).filter (fun j => (terms j).headCompatible (terms i).support (terms i).value)

private def residualBlocker {n m : ℕ} (terms : Fin m → Conjunction (Fin n)) (i j : Fin m) :
    Conjunction (Fin n) :=
  (terms j).remaining (terms i).support

private theorem blockerSurvives_conditioned {n m : ℕ} (terms : Fin m → Conjunction (Fin n))
    (blockers : Fin m → Finset (Fin m)) (i : Fin m) (z : Cube (Fin n)) :
    blockerSurvives terms blockers i z ↔ (terms i).holds z ∧
      ¬ dnfAccepted (conditionedBlockers terms blockers i) (residualBlocker terms i) z := by
  have hOn (hi : (terms i).holds z) : fiberInput (terms i).support (terms i).value z = z := by
    funext v
    by_cases hv : v ∈ (terms i).support
    · exact (if_pos hv).trans (hi v hv).symm
    · exact if_neg hv
  have hEquiv (hi : (terms i).holds z) (j : Fin m) :
      (terms j).holds z ↔ (terms j).headCompatible (terms i).support (terms i).value ∧
        (residualBlocker terms i j).holds z := by
    have hh := Conjunction.holds_fiberInput (terms j) (terms i).support (terms i).value z
    rw [hOn hi] at hh
    exact hh
  constructor
  · rintro ⟨hi,hBlock⟩
    refine ⟨hi,?_⟩
    rintro ⟨j,hj,hT⟩
    obtain ⟨hj₀,hj₁⟩ := Finset.mem_filter.mp hj
    exact hBlock j hj₀ ((hEquiv hi j).mpr ⟨hj₁,hT⟩)
  · rintro ⟨hi,hNot⟩
    refine ⟨hi,fun j hj hT => ?_⟩
    obtain ⟨hCam,hRes⟩ := (hEquiv hi j).mp hT
    exact hNot ⟨j,Finset.mem_filter.mpr ⟨hj,hCam⟩,hRes⟩

private def blockerApproxTree {n m : ℕ} (q : ℕ) (terms : Fin m → Conjunction (Fin n))
    (blockers : Fin m → Finset (Fin m)) (i : Fin m) : BlockReadTree (Fin n) :=
  shallowDNFTree q (conditionedBlockers terms blockers i) (residualBlocker terms i)

private def blockerApproxIndicator {n m : ℕ} (q : ℕ) (terms : Fin m → Conjunction (Fin n))
    (blockers : Fin m → Finset (Fin m)) (i : Fin m) (z : Cube (Fin n)) : ℝ :=
  indicator (fun x => (terms i).holds x ∧ (blockerApproxTree q terms blockers i).eval x = false) z

/-- The depth-q*b complement test, gated by the original term, supplies
the required Boolean factor approximations and Walsh norms for E.2. -/
theorem blockerApproxIndicator_bounds {n m b : ℕ} (q : ℕ) (terms : Fin m → Conjunction (Fin n))
    (blockers : Fin m → Finset (Fin m))
    (hWidth : ∀ i j, j ∈ blockers i → (terms i).Compatible (terms j) →
      ((terms j).remaining (terms i).support).support.card ≤ b) (i : Fin m) :
    average (indicator (fun z => indicator (blockerSurvives terms blockers i) z ≠
      blockerApproxIndicator q terms blockers i z)) ≤ (1-(2:ℝ)⁻¹^b)^q ∧
    walshL1 (blockerApproxIndicator q terms blockers i) ≤ (2:ℝ)^(q*b) ∧
    ∀ z, 0 ≤ blockerApproxIndicator q terms blockers i z ∧ blockerApproxIndicator q terms blockers i z ≤ 1 := by
  let t := shallowDNFTree q (conditionedBlockers terms blockers i) (residualBlocker terms i)
  have hW (j) (hj : j ∈ conditionedBlockers terms blockers i) :
      (residualBlocker terms i j).support.card ≤ b := by
    obtain ⟨hMem,hComp⟩ := Finset.mem_filter.mp hj
    exact hWidth i j hMem ((compatible_iff_after_fixed _ _).mpr hComp)
  refine ⟨?_,?_,?_⟩
  · have hPoint (z : Cube (Fin n)) : indicator
          (fun x => indicator (blockerSurvives terms blockers i) x ≠ blockerApproxIndicator q terms blockers i x) z ≤
        indicator (fun x => t.eval x = true ↔
          ¬ dnfAccepted (conditionedBlockers terms blockers i) (residualBlocker terms i) x) z := by
      have hE := blockerSurvives_conditioned terms blockers i z
      unfold blockerApproxIndicator indicator
      have ht : blockerApproxTree q terms blockers i = t := rfl
      rw [ht]
      by_cases hg : (terms i).holds z <;>
        by_cases hd : dnfAccepted (conditionedBlockers terms blockers i) (residualBlocker terms i) z <;>
        cases htEval : t.eval z <;>
        norm_num [hE,hg,hd,htEval]
    calc
      _ ≤ eventMass (fun z => t.eval z = true ↔
          ¬ dnfAccepted (conditionedBlockers terms blockers i) (residualBlocker terms i) z) := by
        unfold eventMass
        exact average_mono hPoint
      _ ≤ _ := by
        dsimp only [t]
        apply le_of_eq_of_le ?_ (shallowDNFTree_disagreement_bound q
          (conditionedBlockers terms blockers i) (residualBlocker terms i) hW)
        congr 1
        exact Subsingleton.elim _ _
  · exact (t.walshL1_gated_eval_le false (terms i)).trans
      (pow_le_pow_right₀ (by norm_num)
        (shallowDNFTree_depth q (conditionedBlockers terms blockers i) (residualBlocker terms i) hW))
  · intro z
    unfold blockerApproxIndicator indicator
    split <;> norm_num

/-- The actual E.2 comparator approximation obtained by combining the
shallow blocked terms with degree-a inclusion–exclusion. -/
theorem localBlocker_comparator_approximation_with_pointwise {n m a b : ℕ}
    (terms : Fin m → Conjunction (Fin n))
    (h : LocalBlockerBudget terms a b) (q : ℕ) :
    let N := Real.exp (Real.log ((m:ℝ)+1)*a+1)
    ∃ P : Cube (Fin n) → ℝ,
      average (fun z => |dnfSign Finset.univ (fun i => (terms i).holds) z - P z|) ≤
        (2+2*N)*((m:ℝ)*(1-(2:ℝ)⁻¹^b)^q) ∧
      walshL1 P ≤ 1+2*N*((2:ℝ)^(q*b))^a ∧
      ∀ z, |dnfSign Finset.univ (fun i => (terms i).holds) z - P z| ≤ 2+2*N := by
  obtain ⟨blockers,_,hWidth,hEq⟩ := localBlocker_exact_truncated_polynomial terms h
  let f (i : Fin m) := indicator (blockerSurvives terms blockers i)
  let g (i : Fin m) := blockerApproxIndicator q terms blockers i
  have hBound (i) := blockerApproxIndicator_bounds q terms blockers hWidth i
  have hS : ∀ z, |blockerOccurrencePolynomial a f z| ≤ 1 := by
    intro z
    rw [← congrFun hEq z]
    unfold dnfSign
    split <;> norm_num
  refine ⟨blockerOccurrencePolynomial a g,?_,?_,?_⟩
  · rw [hEq]
    simpa only [Fintype.card_fin] using blockerOccurrencePolynomial_l1_transfer a f g hS
      (fun i => (hBound i).2.2) (fun i => (hBound i).1)
  · simpa only [Fintype.card_fin] using blockerOccurrencePolynomial_walshL1 a g
      (one_le_pow₀ (by norm_num) : 1 ≤ (2:ℝ)^(q*b)) (fun i => (hBound i).2.1)
  · intro z
    rw [hEq]
    have hg : |blockerOccurrencePolynomial a g z| ≤ 1+2*Real.exp (Real.log ((m:ℝ)+1)*a+1) := by
      simpa only [Fintype.card_fin] using occurrencePolynomial_abs_bound a g
        (fun i => (hBound i).2.2) z
    calc
      _ ≤ |blockerOccurrencePolynomial a f z| + |blockerOccurrencePolynomial a g z| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (blockerOccurrencePolynomial a f z)
          0 (blockerOccurrencePolynomial a g z)
      _ ≤ _ := by linarith [hS z,hg]

theorem localBlocker_comparator_approximation {n m a b : ℕ} (terms : Fin m → Conjunction (Fin n))
    (h : LocalBlockerBudget terms a b) (q : ℕ) :
    let N := Real.exp (Real.log ((m:ℝ)+1)*a+1)
    ∃ P : Cube (Fin n) → ℝ,
      average (fun z => |dnfSign Finset.univ (fun i => (terms i).holds) z - P z|) ≤
        (2+2*N)*((m:ℝ)*(1-(2:ℝ)⁻¹^b)^q) ∧
      walshL1 P ≤ 1+2*N*((2:ℝ)^(q*b))^a := by
  obtain ⟨P,hE,hW,_⟩ := localBlocker_comparator_approximation_with_pointwise terms h q
  exact ⟨P,hE,hW⟩

end

end LeanPapers.LowRankCuts

