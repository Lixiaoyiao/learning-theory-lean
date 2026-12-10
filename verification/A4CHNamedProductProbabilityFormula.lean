import A4CHNamedProductBorelGeometryFormula
import A4CHNamedRectangleMassFormula
import A4CHNamedProbabilityFormulaExactness
import A4CHNamedProbabilityCanonical

/-! The product probability formula reads the exact generated sigma
algebra and the genuine rectangle law, and determines the product graph. -/

open A4Borel A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- Free arguments are joint sigma algebra, train and test carriers,
marginal sigma algebras, joint and marginal measure graphs, and multiplication. -/
def namedProductProbabilityFormula : bounded_formula L_ZFC 9 :=
  bd_and (PaperFormula.instantiate namedProductBorelFamilyFormula
    (.cons (v 0) (.cons (v 1) (.cons (v 2) (.cons (v 3) (.cons (v 4) .nil))))))
    (PaperFormula.instantiate namedRectangleMassFormula
      (.cons (v 5) (.cons (v 6) (.cons (v 7) (.cons (v 3) (.cons (v 4) (.cons (v 8) .nil)))))))

def namedProductProbabilityArguments (S X σ τ R train test joint mul : bSet B) : DVec (bSet B) 9 :=
  .cons R (.cons S (.cons X (.cons σ (.cons τ (.cons joint (.cons train (.cons test (.cons mul .nil))))))))

theorem namedProductProbabilityFormula_realize (S X σ τ R train test joint mul : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (namedProductProbabilityArguments S X σ τ R train test joint mul)
      namedProductProbabilityFormula .nil =
        (R =ᴮ namedProductBorel S X σ τ) ⊓ namedRectangleMassValue σ τ train test joint mul := by
  rw [namedProductProbabilityFormula,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,PaperFormula.realize_instantiate]
  exact congrArg₂ (· ⊓ ·) (namedProductBorelFamilyFormula_realize S X σ τ R)
    (namedRectangleMassFormula_realize σ τ train test joint mul)

theorem namedProbabilityCutGraph_congr_sigma {G : B} {Z σ τ graph nulls : bSet B}
    (hEq : G ≤ σ =ᴮ τ) (h : NamedProbabilityCutGraph G Z σ graph nulls) :
    NamedProbabilityCutGraph G Z τ graph nulls := by
  let p := namedProbabilityLawArguments Z σ graph (roundedCutCarrier B) (checkedCut 0) (checkedCut 1) nulls
    (namedProbabilityCutAdditionGraph B)
  let q := namedProbabilityLawArguments Z τ graph (roundedCutCarrier B) (checkedCut 0) (checkedCut 1) nulls
    (namedProbabilityCutAdditionGraph B)
  have hp : G ≤ boolean_realize_bounded_formula (S := V B) p namedProbabilityLawFormula .nil :=
    namedProbabilityCutGraph_iff_canonicalLawFormula.mp h
  have hEq' : G ≤ ⨅ i : Fin 8, (V B).eq (p.nth' i) (q.nth' i) := by
    apply le_iInf
    intro i
    fin_cases i <;> first | exact hEq | exact bSet.bv_refl
  exact namedProbabilityCutGraph_iff_canonicalLawFormula.mpr
    ((le_inf hEq' hp).trans (boolean_realize_bounded_formula_congr
      (inferInstance : Nonempty (V B)) p q namedProbabilityLawFormula .nil))

set_option maxHeartbeats 2400000 in
/-- Among actual probability graphs, the product formula recognizes
precisely the constructed product graph on the generated sigma algebra. -/
theorem namedProductProbabilityFormula_iff_reference {G : B}
    {S X σ τ R tg tn xg xn jg jn : bSet B}
    (train : NamedProbabilityCutReading G S σ tg tn) (test : NamedProbabilityCutReading G X τ xg xn)
    (hT : G ≤ bSet.is_func tg) (hX : G ≤ bSet.is_func xg)
    (jointLaw : NamedProbabilityCutGraph G (bSet.prod S X) R jg jn) :
    (G ≤ boolean_realize_bounded_formula (S := V B)
      (namedProductProbabilityArguments S X σ τ R tg xg jg (namedProbabilityCutProductGraph B))
      namedProductProbabilityFormula .nil) ↔
        G ≤ (R =ᴮ namedProductBorel S X σ τ) ⊓ (jg =ᴮ namedProductReferenceGraph train test hX) := by
  rw [namedProductProbabilityFormula_realize]
  let J := namedProductBorel S X σ τ
  let canonical := namedProductReferenceReading train test hX
  let refLaw := namedProductReference_isProbability train test hX
  let arith := namedProbabilityCutProductGraph_table (B := B) G
  constructor
  · intro h
    have hR : G ≤ R =ᴮ J := h.trans inf_le_left
    let law := namedProbabilityCutGraph_congr_sigma hR jointLaw
    obtain ⟨joint⟩ := law.exists_reading
    have hRect := (namedRectangleMassValue_iff_law train test joint hT hX
      (law.function.trans (inf_le_left.trans inf_le_left)) arith).mp (h.trans inf_le_right)
    exact le_inf hR (namedProductProbability_unique train test joint canonical hX law.function refLaw.function hRect
      (namedProductReference_rectangle train test hX))
  · intro h
    have hR : G ≤ R =ᴮ J := h.trans inf_le_left
    have hGraph : G ≤ jg =ᴮ namedProductReferenceGraph train test hX := h.trans inf_le_right
    let law := namedProbabilityCutGraph_congr_sigma hR jointLaw
    obtain ⟨joint⟩ := law.exists_reading
    have hFn := law.function.trans (inf_le_left.trans inf_le_left)
    have hMass (E : bSet B) : G ⊓ (E ∈ᴮ J) ≤ joint.mass E =ᴮ canonical.mass E :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans hFn) bSet.bv_refl (joint.lookup E)
        (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hGraph)) (canonical.lookup E))
    have hRect : NamedRectangleProductLaw G σ τ train.mass test.mass joint.mass := by
      intro U W
      let D := (G ⊓ (U ∈ᴮ σ)) ⊓ (W ∈ᴮ τ)
      have hDG : D ≤ G := inf_le_left.trans inf_le_left
      exact bSet.bv_trans ((le_inf hDG (namedProductBorel_rectangle_measurable (hDG.trans train.finite.sigma)
        (hDG.trans test.finite.sigma) (inf_le_left.trans inf_le_right) inf_le_right)).trans (hMass _))
        (namedProductReference_rectangle train test hX U W)
    exact le_inf hR ((namedRectangleMassValue_iff_law train test joint hT hX hFn arith).mpr hRect)

/-- The actual constructed probability law satisfies the literal
first-order product formula. -/
theorem namedProductReference_satisfies_formula {G : B} {S X σ τ tg tn xg xn : bSet B}
    (train : NamedProbabilityCutReading G S σ tg tn) (test : NamedProbabilityCutReading G X τ xg xn)
    (hT : G ≤ bSet.is_func tg) (hX : G ≤ bSet.is_func xg) :
    G ≤ boolean_realize_bounded_formula (S := V B)
      (namedProductProbabilityArguments S X σ τ (namedProductBorel S X σ τ) tg xg
        (namedProductReferenceGraph train test hX) (namedProbabilityCutProductGraph B))
      namedProductProbabilityFormula .nil :=
  (namedProductProbabilityFormula_iff_reference train test hT hX
    (namedProductReference_isProbability train test hX)).mpr (le_inf bSet.bv_refl bSet.bv_refl)

#print axioms namedProductProbabilityFormula_iff_reference
#print axioms namedProductReference_satisfies_formula
end A4CH
