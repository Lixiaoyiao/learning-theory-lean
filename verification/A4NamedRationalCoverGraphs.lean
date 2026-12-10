import A4RationalCoverBudget
import A4LebesgueCutDistinct
import A4CodedCoverCardinals

/-! Rational interval coverings stored as actual named function graphs. -/

open LeanPapers.DirectSums.Risk Lattice Set
open scoped bSet Flypitch ENNReal Cardinal

noncomputable section

namespace A4RationalCovers

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (Algebra I)

private def endpointValue {I : Type} (f : Name I) (k n : ℕ) (isRight : Bool) (a : Name I) : Algebra I :=
  bSet.pair (bSet.pair (bSet.of_nat k) (bSet.pair (bSet.of_nat n) (bSet.of_nat isRight.toNat))) a ∈ᴮ f

/-- The graph is functional, supplies all rational endpoints, and each
finite prefix in each row obeys the prescribed dyadic length bound. -/
def rationalCoverGraphValid {I : Type} (f : Name I) : Algebra I :=
  (bSet.is_func f ⊓
    ⨅ (k : ℕ) (n : ℕ) (right : Bool), ⨆ a : Name I,
      (a ∈ᴮ rationalNameCarrier I) ⊓ endpointValue f k n right a) ⊓
  (⨅ (k : ℕ) (m : ℕ), ⨆ p : {p : Fin m → ℚ × ℚ // rationalIntervalPrefixCost p ≤ (1/2 : ℝ≥0∞)^k},
    ⨅ n : Fin m, endpointValue f k n.val false (rationalNameTag (p.val n).1) ⊓
      endpointValue f k n.val true (rationalNameTag (p.val n).2))

/-- The point belongs to an open interval in every row of the named graph. -/
def rationalCoverGraphCovers {I : Type} (f z : Name I) : Algebra I :=
  ⨅ k : ℕ, ⨆ n : ℕ, ⨆ a : Name I, ⨆ b : Name I,
    (endpointValue f k n false a ⊓ endpointValue f k n true b) ⊓ namedRationalCutOpenIntervalValue a b z

theorem rationalCoverGraphValid_ext {I : Type} : bSet.B_ext (@rationalCoverGraphValid I) := by
  unfold rationalCoverGraphValid
  apply bSet.B_ext_inf
  · apply bSet.B_ext_inf
    · exact bSet.B_ext_iInf (h := fun _ => bSet.B_ext_iInf (h := fun _ => bSet.B_ext_iInf (h := fun _ =>
        bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp
          (h₁ := bSet.B_ext_inf bSet.B_ext_mem_right bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const)))))
    · exact bSet.B_ext_iInf (h := fun _ => bSet.B_ext_iInf (h := fun _ => bSet.B_ext_iInf (h := fun _ =>
        bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right))))
  · exact bSet.B_ext_iInf (h := fun _ => bSet.B_ext_iInf (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_iInf (h := fun _ => bSet.B_ext_inf bSet.B_ext_mem_right bSet.B_ext_mem_right))))

theorem rationalCoverGraphCovers_ext {I : Type} (z : Name I) : bSet.B_ext (fun f => rationalCoverGraphCovers f z) :=
  bSet.B_ext_iInf (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_mem_right bSet.B_ext_mem_right)
      bSet.B_ext_const))))

private theorem namedInterval_ext_left {I : Type} (b z : Name I) :
    bSet.B_ext (fun a => namedRationalCutOpenIntervalValue a b z) :=
  bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_const

private theorem namedInterval_ext_right {I : Type} (a z : Name I) :
    bSet.B_ext (fun b => namedRationalCutOpenIntervalValue a b z) :=
  bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun q => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_inf (rationalNameLess_congr_right q) bSet.B_ext_const)))

/-- Extract rational endpoints satisfying the budget on the entire Boolean
condition of validity. Any point covered by the graph passes the extracted
array's interval test on that condition. -/
theorem rationalCoverGraph_select {I : Type} (f : Name I) :
    let Γ := rationalCoverGraphValid f
    ∃ a b : ℕ → ℕ → Name I,
      (∀ k n, Γ ≤ (a k n ∈ᴮ rationalNameCarrier I) ⊓ (b k n ∈ᴮ rationalNameCarrier I)) ∧
      Γ ≤ namedRationalIntervalCoverBudgetValue a b ∧
      ∀ z : Name I, Γ ⊓ rationalCoverGraphCovers f z ≤ namedRationalIntervalCoverValue a b z := by
  let Γ := rationalCoverGraphValid f
  have hF : Γ ≤ bSet.is_func f := inf_le_left.trans inf_le_left
  have hAt (k n : ℕ) (side : Bool) : ∃ a : Name I, Γ ≤ (a ∈ᴮ rationalNameCarrier I) ⊓ endpointValue f k n side a := by
    have h : Γ ≤ ⨅ (k : ℕ) (n : ℕ) (side : Bool), ⨆ a : Name I,
        (a ∈ᴮ rationalNameCarrier I) ⊓ endpointValue f k n side a := inf_le_left.trans inf_le_right
    have hf := (((h.trans (iInf_le _ k)).trans (iInf_le _ n)).trans (iInf_le _ side))
    exact bSet.exists_convert hf (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  choose endpoint hEndpoint using hAt
  let a (k n : ℕ) := endpoint k n false
  let b (k n : ℕ) := endpoint k n true
  have hEq {Δ : Algebra I} (hΓ : Δ ≤ Γ) {x : Name I} {k n : ℕ} {side : Bool}
      (hResult : Δ ≤ endpointValue f k n side x) : Δ ≤ x =ᴮ endpoint k n side :=
    bSet.eq_of_is_func_of_eq (hΓ.trans hF) bSet.bv_refl hResult
      (hΓ.trans ((hEndpoint k n side).trans inf_le_right))
  refine ⟨a,b,fun k n => le_inf ((hEndpoint k n false).trans inf_le_left) ((hEndpoint k n true).trans inf_le_left),?_,?_⟩
  · apply le_iInf
    intro k
    apply le_iInf
    intro m
    let P (p : Fin m → ℚ × ℚ) : Algebra I :=
      ⨅ n : Fin m, endpointValue f k n.val false (rationalNameTag (p n).1) ⊓
        endpointValue f k n.val true (rationalNameTag (p n).2)
    let Good := {p : Fin m → ℚ × ℚ // rationalIntervalPrefixCost p ≤ (1/2:ℝ≥0∞)^k}
    have hi : Γ ≤ ⨆ p : Good, P p.val := ((inf_le_right : Γ ≤ _).trans (iInf_le _ k)).trans (iInf_le _ m)
    refine (le_inf le_rfl hi).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    apply le_iSup_of_le p
    apply le_iInf
    intro n
    have hp : Γ ⊓ P p.val ≤ endpointValue f k n.val false (rationalNameTag (p.val n).1) ⊓
        endpointValue f k n.val true (rationalNameTag (p.val n).2) := inf_le_right.trans (iInf_le _ n)
    exact le_inf (bSet.bv_symm (hEq inf_le_left (hp.trans inf_le_left)))
      (bSet.bv_symm (hEq inf_le_left (hp.trans inf_le_right)))
  · intro z
    apply le_iInf
    intro k
    let P (n : ℕ) (x y : Name I) :=
      (endpointValue f k n false x ⊓ endpointValue f k n true y) ⊓ namedRationalCutOpenIntervalValue x y z
    let Δ := Γ ⊓ rationalCoverGraphCovers f z
    have hi : Δ ≤ ⨆ n : ℕ, ⨆ x : Name I, ⨆ y : Name I, P n x y := inf_le_right.trans (iInf_le _ k)
    refine (le_inf le_rfl hi).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro n
    rw [inf_iSup_eq']
    apply iSup_le
    intro x
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    let Ω := Δ ⊓ P n x y
    have hΓ : Ω ≤ Γ := inf_le_left.trans inf_le_left
    have hx : Ω ≤ x =ᴮ a k n := hEq hΓ (inf_le_right.trans (inf_le_left.trans inf_le_left))
    have hy : Ω ≤ y =ᴮ b k n := hEq hΓ (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hOpen : Ω ≤ namedRationalCutOpenIntervalValue x y z := inf_le_right.trans inf_le_right
    have hLeft : Ω ≤ namedRationalCutOpenIntervalValue (a k n) y z :=
      (le_inf hx hOpen).trans (namedInterval_ext_left y z x (a k n))
    exact le_iSup_of_le n ((le_inf hy hLeft).trans (namedInterval_ext_right (a k n) z y (b k n)))

#print axioms rationalCoverGraph_select

end A4RationalCovers
