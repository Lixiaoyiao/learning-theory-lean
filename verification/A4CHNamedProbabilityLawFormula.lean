import A4CHNamedProbabilityFiniteFormula
import A4CHNamedProbabilityContinuityFormula

/-! Read a first-order named marginal probability into the graph-side
probability laws used by the test-first risk construction. -/

open A4Borel A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Arguments in order: graph, measurable family, carrier, real carrier,
zero, one, null family, addition graph. -/
def namedProbabilityLawFormula : bounded_formula L_ZFC 8 :=
  bd_and namedProbabilityFiniteFormula (namedProbabilityContinuityFormula.cast (by decide))

def namedProbabilityLawArguments (X σ graph real zero one nulls add : bSet B) : DVec (bSet B) 8 :=
  .cons graph (.cons σ (.cons X (.cons real (.cons zero (.cons one (.cons nulls (.cons add .nil)))))))

theorem namedProbabilityLawFormula_realize (X σ graph real zero one nulls add : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (namedProbabilityLawArguments X σ graph real zero one nulls add) namedProbabilityLawFormula .nil =
      namedProbabilityFiniteValue X σ graph real zero one nulls add ⊓ namedProbabilityContinuityValue σ graph := by
  rw [namedProbabilityLawFormula,boolean_realize_bounded_formula_and,boolean_realize_cast_bounded_formula]
  exact congrArg₂ (· ⊓ ·) (namedProbabilityFiniteFormula_realize X σ graph real zero one nulls add)
    (namedProbabilityContinuityFormula_realize σ graph)

/-- On correctly interpreted arithmetic names, the literal probability
formula supplies every field of the countably additive graph law. -/
theorem namedProbabilityCutGraph_of_lawFormula {G : B} {X σ graph nulls add : bSet B}
    (hAdd : NamedCutAdditionSound G add)
    (h : G ≤ boolean_realize_bounded_formula (S := V B)
      (namedProbabilityLawArguments X σ graph (roundedCutCarrier B) (checkedCut 0) (checkedCut 1) nulls add)
      namedProbabilityLawFormula .nil) :
    NamedProbabilityCutGraph G X σ graph nulls := by
  rw [namedProbabilityLawFormula_realize] at h
  let F := namedFiniteProbabilityCutGraph_of_value (h.trans inf_le_left) hAdd
  exact ⟨F.sigma,F.function,F.ambient,F.zero,F.one,F.bounds,F.disjointAdd,
    fun D E r p hDG _ => namedProbabilityCountableAdd_of_continuity F.function (h.trans inf_le_right) D E r p hDG,
    F.null_iff⟩

/-- The canonical addition relation of the model's named Dedekind cuts.
Rows are indexed by the two represented cut names, with their actual
carrier membership weights. -/
def namedProbabilityCutAdditionGraph (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  let C := roundedCutCarrier B
  bSet.mk (C.type × C.type) (fun i => bSet.pair (bSet.pair (C.func i.1) (C.func i.2))
    (addCut (C.func i.1) (C.func i.2))) (fun i => C.bval i.1 ⊓ C.bval i.2)

theorem namedProbabilityCutAdditionGraph_sound (G : B) :
    NamedCutAdditionSound G (namedProbabilityCutAdditionGraph B) := by
  intro p q r
  let C := roundedCutCarrier B
  rw [namedProbabilityCutAdditionGraph,bSet.mem_unfold,inf_iSup_eq']
  apply iSup_le
  intro i
  let D := G ⊓ ((C.bval i.1 ⊓ C.bval i.2) ⊓
    (bSet.pair (bSet.pair p q) r =ᴮ bSet.pair (bSet.pair (C.func i.1) (C.func i.2))
      (addCut (C.func i.1) (C.func i.2))))
  have he := bSet.pair_eq_pair_iff.mp (inf_le_right.trans inf_le_right :
    D ≤ bSet.pair (bSet.pair p q) r =ᴮ bSet.pair (bSet.pair (C.func i.1) (C.func i.2))
      (addCut (C.func i.1) (C.func i.2)))
  have hh := bSet.pair_eq_pair_iff.mp he.1
  exact bSet.bv_trans (addCut_congr hh.1 hh.2) (bSet.bv_symm he.2)

theorem namedProbabilityCutAdditionGraph_complete {D : B} {p q r : bSet B}
    (hp : D ≤ p ∈ᴮ roundedCutCarrier B) (hq : D ≤ q ∈ᴮ roundedCutCarrier B)
    (hr : D ≤ addCut p q =ᴮ r) :
    D ≤ bSet.pair (bSet.pair p q) r ∈ᴮ namedProbabilityCutAdditionGraph B := by
  let C := roundedCutCarrier B
  rw [bSet.mem_unfold] at hp hq
  refine (le_inf (le_inf le_rfl hp) hq).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro j
  rw [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro i
  let Δ := (D ⊓ (C.bval i ⊓ (p =ᴮ C.func i))) ⊓ (C.bval j ⊓ (q =ᴮ C.func j))
  have hp' : Δ ≤ p =ᴮ C.func i := inf_le_left.trans (inf_le_right.trans inf_le_right)
  have hq' : Δ ≤ q =ᴮ C.func j := inf_le_right.trans inf_le_right
  have hr' : Δ ≤ r =ᴮ addCut (C.func i) (C.func j) :=
    bSet.bv_trans (bSet.bv_symm (inf_le_left.trans (inf_le_left.trans hr))) (addCut_congr hp' hq')
  rw [namedProbabilityCutAdditionGraph,bSet.mem_unfold]
  exact le_iSup_of_le (i,j) (le_inf (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
    (inf_le_right.trans inf_le_left)) (bSet.pair_congr (bSet.pair_congr hp' hq') hr'))

theorem namedProbabilityCutGraph_of_canonicalLawFormula {G : B} {X σ graph nulls : bSet B}
    (h : G ≤ boolean_realize_bounded_formula (S := V B)
      (namedProbabilityLawArguments X σ graph (roundedCutCarrier B) (checkedCut 0) (checkedCut 1) nulls
        (namedProbabilityCutAdditionGraph B)) namedProbabilityLawFormula .nil) :
    NamedProbabilityCutGraph G X σ graph nulls :=
  namedProbabilityCutGraph_of_lawFormula (namedProbabilityCutAdditionGraph_sound G) h

#print axioms namedProbabilityLawFormula_realize
#print axioms namedProbabilityCutGraph_of_lawFormula
#print axioms namedProbabilityCutGraph_of_canonicalLawFormula
end A4CH
