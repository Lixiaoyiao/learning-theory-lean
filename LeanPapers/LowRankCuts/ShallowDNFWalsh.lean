import LeanPapers.LowRankCuts.ShallowDNF
import LeanPapers.LowRankCuts.DNFBlockerPolynomial
import LeanPapers.LowRankCuts.ClusterAdmissible

/-! A shallow decision tree has bounded Walsh norm, even when gated by
one arbitrary-width conjunction. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def positiveMask (S : Finset I) (z : Cube I) : ℝ :=
  indicator (fun x : Cube I => ∀ i ∈ S, x i = true) z

omit [Fintype I] [DecidableEq I] in
private theorem positiveMask_all_true (S : Finset I) : positiveMask S (fun _ => true) = 1 := by
  unfold positiveMask indicator
  rw [if_pos (fun _ _ => rfl)]

private theorem conjunction_majorized (c : Conjunction I) :
    WalshMajorized (fun z => (indicator c.holds z : ℂ)) (positiveMask c.support) := by
  refine ⟨fun s => (walshCoeff (indicator c.holds) s : ℂ),envelopeCoeff c.support,
    fun z => ?_,fun z => ?_,fun s => ?_⟩
  · simpa only [complexWalshExpansion,Complex.ofReal_sum,Complex.ofReal_mul] using
      congrArg Complex.ofReal (walsh_inversion (indicator c.holds) z)
  · exact (envelope_expansion_eq_conjunction c.support z).symm
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using conjunction_coeff_le_envelope c s

private theorem real_walsh_coeff_eq_of_majorant_expansion (f : Cube I → ℝ) (a : Cube I → ℂ)
    (hf : ∀ z, (f z : ℂ) = complexWalshExpansion a z) (s : Cube I) :
    walshCoeff f s = (a s).re := by
  have he : f = fun z => ∑ u, (a u).re * walsh u z := by
    funext z
    simpa only [complexWalshExpansion,Complex.ofReal_re,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_im,mul_zero,sub_zero] using congrArg Complex.re (hf z)
  rw [he]
  simp only [walshCoeff,correlation,Finset.sum_mul,average_finset_sum,mul_assoc,average_const_mul]
  change (∑ u, (a u).re * correlation (walsh u) (walsh s)) = _
  simp [walsh_orthonormal,mul_ite]

private theorem walshL1_le_majorant_value {f g : Cube I → ℝ}
    (h : WalshMajorized (fun z => (f z : ℂ)) g) : walshL1 f ≤ g (fun _ => true) := by
  obtain ⟨a,c,ha,hc,hBound⟩ := h
  have hKernel (s : Cube I) : walsh s (fun _ => true) = 1 := by
    simp [walsh,walshBit,bitValue]
  rw [hc]
  simp only [hKernel,mul_one,walshL1]
  exact Finset.sum_le_sum (fun s _ => by
    rw [real_walsh_coeff_eq_of_majorant_expansion f a ha s]
    exact (Complex.abs_re_le_norm _).trans (hBound s))

namespace BlockReadTree

def leafCount {I : Type*} : BlockReadTree I → ℕ
  | .leaf _ => 1
  | .query S next => ∑ p : Cube ↥S, leafCount (next p)

theorem leafCount_le_two_pow_depth {I : Type*} (t : BlockReadTree I) : t.leafCount ≤ 2^t.depth := by
  induction t with
  | leaf b => simp [leafCount,depth]
  | query S next ih =>
    unfold leafCount depth
    let d := (Finset.univ : Finset (Cube ↥S)).sup (fun p => (next p).depth)
    have h (p : Cube ↥S) : (next p).leafCount ≤ 2^d :=
      (ih p).trans (Nat.pow_le_pow_right (by decide)
        (Finset.le_sup (s := Finset.univ) (f := fun p => (next p).depth) (Finset.mem_univ p)))
    calc
      _ ≤ ∑ p : Cube ↥S, 2^d := Finset.sum_le_sum (fun p _ => h p)
      _ = 2^(S.card+d) := by simp [pow_add]

private def matchingConjunction {I : Type*} (S : Finset I) (p : Cube ↥S) : Conjunction I :=
  ⟨S,readAssignment S p⟩

omit [Fintype I] [DecidableEq I] in
private theorem matchingConjunction_holds (S : Finset I) (p : Cube ↥S) (z : Cube I) :
    (matchingConjunction S p).holds z ↔ (fun i : ↥S => z i.val) = p := by
  constructor
  · intro h
    funext i
    simpa only [matchingConjunction,readAssignment,dif_pos i.property] using h i.val i.property
  · intro h i hi
    have hv : (matchingConjunction S p).value i = p ⟨i,hi⟩ :=
      show readAssignment S p i = p ⟨i,hi⟩ from dif_pos hi
    rw [hv]
    exact congrFun h ⟨i,hi⟩

private def allAssignments {I : Type*} (S : Finset I) : Finset (Cube ↥S) := Finset.univ

private theorem mem_allAssignments {I : Type*} (S : Finset I) (p : Cube ↥S) :
    p ∈ allAssignments S := Finset.mem_univ _

private def acceptanceEnvelope {I : Type*} : BlockReadTree I → Bool → Cube I → ℝ
  | .leaf b, want, _ => if b = want then 1 else 0
  | .query S next, want, z => ∑ p ∈ allAssignments S, positiveMask S z * acceptanceEnvelope (next p) want z

omit [Fintype I] [DecidableEq I] in
private theorem acceptanceEnvelope_at_true_le (t : BlockReadTree I) (want : Bool) :
    t.acceptanceEnvelope want (fun _ => true) ≤ t.leafCount := by
  induction t with
  | leaf b =>
    simp only [acceptanceEnvelope,leafCount,Nat.cast_one]
    split <;> norm_num
  | query S next ih =>
    simp only [acceptanceEnvelope,allAssignments,leafCount,positiveMask_all_true,one_mul,Nat.cast_sum]
    exact Finset.sum_le_sum (fun p _ => ih p)

private theorem eval_indicator_majorized (t : BlockReadTree I) (want : Bool) :
    WalshMajorized (fun z => (indicator (fun x => t.eval x = want) z : ℂ)) (t.acceptanceEnvelope want) := by
  classical
  induction t with
  | leaf b =>
    by_cases hb : b = want
    · simpa only [eval,acceptanceEnvelope,indicator,if_pos hb,Complex.ofReal_one]
        using (WalshMajorized.one (I := I))
    · simpa only [eval,acceptanceEnvelope,indicator,if_neg hb,Complex.ofReal_zero]
        using (WalshMajorized.zero (I := I))
  | query S next ih =>
    let c := matchingConjunction S
    have hProd (p : Cube ↥S) :
        WalshMajorized (fun z => (indicator (c p).holds z : ℂ) *
          (indicator (fun x => (next p).eval x = want) z : ℂ))
          (fun z => positiveMask S z * (next p).acceptanceEnvelope want z) :=
      (conjunction_majorized (c p)).mul (ih p)
    have hSum := WalshMajorized.sum (allAssignments S) _ _ (fun (p : Cube ↥S) _ => hProd p)
    have hPoint (z : Cube I) :
        (indicator (fun x => (BlockReadTree.query S next).eval x = want) z : ℂ) =
          ∑ p ∈ allAssignments S, (indicator (c p).holds z : ℂ) *
            (indicator (fun x => (next p).eval x = want) z : ℂ) := by
      let p₀ : Cube ↥S := fun i => z i.val
      rw [Finset.sum_eq_single p₀]
      · have hTrue : (c p₀).holds z := (matchingConjunction_holds S p₀ z).mpr rfl
        have hOne : indicator (c p₀).holds z = 1 := if_pos hTrue
        rw [hOne,Complex.ofReal_one,one_mul]
        have he : (BlockReadTree.query S next).eval z = (next p₀).eval z := rfl
        by_cases h : (next p₀).eval z = want
        · exact congrArg Complex.ofReal ((if_pos (he.trans h)).trans (if_pos h).symm)
        · exact congrArg Complex.ofReal ((if_neg (fun h' => h (he.symm.trans h'))).trans (if_neg h).symm)
      · intro p _ hp
        have hFalse : ¬(c p).holds z := fun h => hp ((matchingConjunction_holds S p z).mp h).symm
        have hZero : indicator (c p).holds z = 0 := if_neg hFalse
        rw [hZero,Complex.ofReal_zero,zero_mul]
      · intro h
        exact (h (mem_allAssignments S p₀)).elim
    rw [funext hPoint]
    change WalshMajorized _ (fun z => ∑ p ∈ allAssignments S,
      positiveMask S z * (next p).acceptanceEnvelope want z)
    exact hSum

/-- Multiplying the decision-tree output indicator by a conjunction costs
no additional Walsh norm beyond the tree's leaf count. -/
theorem walshL1_gated_eval_le_leafCount (t : BlockReadTree I) (want : Bool) (c : Conjunction I) :
    walshL1 (indicator (fun z => c.holds z ∧ t.eval z = want)) ≤ t.leafCount := by
  have hm := (conjunction_majorized c).mul (eval_indicator_majorized t want)
  have he (z : Cube I) : (indicator (fun x => c.holds x ∧ t.eval x = want) z : ℂ) =
      (indicator c.holds z : ℂ) * (indicator (fun x => t.eval x = want) z : ℂ) := by
    by_cases hc : c.holds z <;> by_cases ht : t.eval z = want <;> simp [indicator,hc,ht]
  have h := walshL1_le_majorant_value ((funext he).symm ▸ hm)
  exact h.trans (by simpa only [positiveMask_all_true,one_mul] using t.acceptanceEnvelope_at_true_le want)

/-- The gated Boolean decision tree has Walsh ℓ1 at most two to its query
depth, regardless of the width of the gating term. -/
theorem walshL1_gated_eval_le (t : BlockReadTree I) (want : Bool) (c : Conjunction I) :
    walshL1 (indicator (fun z => c.holds z ∧ t.eval z = want)) ≤ (2:ℝ)^t.depth :=
  (t.walshL1_gated_eval_le_leafCount want c).trans (by exact_mod_cast t.leafCount_le_two_pow_depth)

end BlockReadTree

end

end LeanPapers.LowRankCuts

