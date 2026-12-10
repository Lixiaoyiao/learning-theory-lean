import A4ShortRationalIntervals

/-! Countable families of named cut points have covers of arbitrarily small
total rational interval length at every level. -/

open LeanPapers.DirectSums.Risk Lattice
open scoped bSet Flypitch Classical ENNReal NNReal

noncomputable section

namespace A4RationalCovers

private abbrev Alg (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem finite_choice_sup {B : Type*} [CompleteBooleanAlgebra B] (Γ : B) :
    ∀ {m : ℕ} {D : Fin m → Type} (P : ∀ i, D i → B),
      (∀ i, Γ ≤ ⨆ u, P i u) → Γ ≤ ⨆ f : ∀ i, D i, ⨅ i, P i (f i) := by
  intro m
  induction m with
  | zero =>
    intro D P _
    exact le_iSup_of_le (fun i => Fin.elim0 i) (le_iInf (fun i => Fin.elim0 i))
  | succ m ih =>
    intro D P h
    have hTail := ih (D := fun i => D i.succ) (fun i => P i.succ) (fun i => h i.succ)
    refine (le_inf (h 0) hTail).trans ?_
    rw [iSup_inf_iSup]
    apply iSup_le
    rintro ⟨u,g⟩
    apply le_iSup_of_le (Fin.cons u g)
    apply le_iInf
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using (inf_le_left : P 0 u ⊓ (⨅ j, P j.succ (g j)) ≤ P 0 u)
    | succ j => simpa only [Fin.cons_succ] using (inf_le_right.trans (iInf_le (fun k => P k.succ (g k)) j) :
        P 0 u ⊓ (⨅ k, P k.succ (g k)) ≤ P j.succ (g j))

theorem namedRationalCoverBudget_of_lengthValues {I : Type} (Γ : Alg I) (a b : ℕ → ℕ → Name I)
    (ε : ℕ → ℕ → ℚ) (hLen : ∀ k n, Γ ≤ rationalIntervalLengthValue (ε k n) (a k n) (b k n))
    (hMass : ∀ k, (∑' n, ENNReal.ofReal (ε k n : ℝ)) ≤ (1/2 : ℝ≥0∞)^k) :
    Γ ≤ namedRationalIntervalCoverBudgetValue a b := by
  apply le_iInf
  intro k
  apply le_iInf
  intro m
  let D (i : Fin m) := {p : ℚ × ℚ // p.2 - p.1 ≤ ε k i.val}
  let P (i : Fin m) (p : D i) :=
    (a k i.val =ᴮ rationalNameTag p.val.1) ⊓ (b k i.val =ᴮ rationalNameTag p.val.2)
  refine (finite_choice_sup Γ P (fun i => hLen k i.val)).trans (iSup_le fun f => ?_)
  let p (i : Fin m) := (f i).val
  have hCost : rationalIntervalPrefixCost p ≤ (1/2 : ℝ≥0∞)^k := calc
    _ ≤ ∑ i : Fin m, ENNReal.ofReal (ε k i.val : ℝ) :=
      Finset.sum_le_sum (fun i _ => ENNReal.ofReal_le_ofReal (by exact_mod_cast (f i).property))
    _ ≤ ∑' n, ENNReal.ofReal (ε k n : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun n => ENNReal.ofReal (ε k n : ℝ))]
      exact ENNReal.sum_le_tsum _
    _ ≤ _ := hMass k
  exact le_iSup_of_le ⟨p,hCost⟩ le_rfl

private theorem exists_positive_rational_allocations :
    ∃ ε : ℕ → ℕ → ℚ, (∀ k n, 0 < ε k n) ∧
      ∀ k, (∑' n, ENNReal.ofReal (ε k n : ℝ)) ≤ (1/2 : ℝ≥0∞)^k := by
  have h (k : ℕ) : ∃ δ : ℕ → ℝ≥0, (∀ n, 0 < δ n) ∧
      (∑' n, (δ n : ℝ≥0∞)) < (1/2 : ℝ≥0∞)^k :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.pow_ne_zero (by norm_num) k) ℕ
  choose δ hδ hTotal using h
  have hR (k n : ℕ) : ∃ q : ℚ, (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (δ k n : ℝ) :=
    exists_rat_btwn (by exact_mod_cast hδ k n)
  choose ε hε hBounds using hR
  refine ⟨ε,fun k n => by exact_mod_cast hε k n,fun k => ?_⟩
  refine (ENNReal.tsum_le_tsum fun n => ?_).trans (hTotal k).le
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hBounds k n).le

/-- Even with one shared Boolean condition, every countable sequence of
named valid cuts admits a geometrically budgeted rational interval cover. -/
theorem exists_namedCountableRationalIntervals {I : Type} (Γ : Alg I) (z : ℕ → Name I)
    (hz : ∀ n, Γ ≤ rationalDedekindCutValue (z n)) :
    ∃ a b : ℕ → ℕ → Name I,
      (∀ k n, Γ ≤ (a k n ∈ᴮ rationalNameCarrier I) ⊓ (b k n ∈ᴮ rationalNameCarrier I)) ∧
      Γ ≤ namedRationalIntervalCoverBudgetValue a b ∧
      ∀ n, Γ ≤ namedRationalIntervalCoverValue a b (z n) := by
  obtain ⟨ε,hε,hMass⟩ := exists_positive_rational_allocations
  choose a b h using fun k n => exists_namedShortRationalInterval Γ (z n) (hz n) (hε k n)
  have hLen (k n : ℕ) : Γ ≤ rationalIntervalLengthValue (ε k n) (a k n) (b k n) :=
    (h k n).trans inf_le_left
  refine ⟨a,b,fun k n => (hLen k n).trans (rationalIntervalLengthValue_rational _ _ _),
    namedRationalCoverBudget_of_lengthValues Γ a b ε hLen hMass,fun n => ?_⟩
  exact le_iInf (fun k => ((h k n).trans inf_le_right).trans
    (le_iSup (fun j => namedRationalCutOpenIntervalValue (a k j) (b k j) (z n)) n))

#print axioms namedRationalCoverBudget_of_lengthValues
#print axioms exists_namedCountableRationalIntervals

end A4RationalCovers
