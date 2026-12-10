import A4CHNamedIntegralComplement
import A4CHNamedProductComplementScore

/-! The actual named section-integration identity is stable under
relative complement for normalized probability graphs. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedRelativeComplement_spec (Z A : bSet B) :
    (⊤ : B) ≤ relativeComplementValue Z A (namedRelativeComplement Z A) := by
  refine le_inf bSet.subset.mk_subset (le_iInf fun z => ?_)
  rw [← deduction,namedRelativeComplement_mem]
  apply le_inf
  · rw [← deduction]
    exact inf_le_right.trans inf_le_right
  · rw [← deduction]
    exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
theorem namedCut_eq_of_same_complement {D : B} {A C E : bSet B}
    (hA : D ≤ A ∈ᴮ roundedCutCarrier B) (hC : D ≤ C ∈ᴮ roundedCutCarrier B)
    (hE : D ≤ E ∈ᴮ roundedCutCarrier B)
    (hAC : D ≤ addCut A C =ᴮ checkedCut 1) (hAE : D ≤ addCut A E =ᴮ checkedCut 1) :
    D ≤ C =ᴮ E := by
  apply namedCut_eq_of_checked_mem (roundedCut_subset hC) (roundedCut_subset hE)
  intro q
  have hCA := bSet.bv_trans (le_top.trans (addCut_comm C A)) hAC
  have hEA := bSet.bv_trans (le_top.trans (addCut_comm E A)) hAE
  have h₁ := namedCut_complement_strictSublevel (1-q) hC hA hCA
  have h₂ := namedCut_complement_strictSublevel (1-q) hE hA hEA
  have hq : (1:ℚ)-(1-q) = q := by ring
  rw [hq] at h₁ h₂
  exact h₁.symm.trans h₂

namespace NamedProbabilityCutReading

variable {G : B} {Z σ graph nulls : bSet B}

/-- The volume of an actual named event and its relative complement
sums to one on any measurable forcing band. -/
theorem add_mass_complement (law : NamedProbabilityCutReading G Z σ graph nulls)
    {D : B} {A : bSet B} (hD : D ≤ G) (hA : D ≤ A ∈ᴮ σ) :
    D ≤ addCut (law.mass A) (law.mass (namedRelativeComplement Z A)) =ᴮ checkedCut 1 := by
  let C := namedRelativeComplement Z A
  have hσ := hD.trans law.finite.sigma
  have hC : D ≤ C ∈ᴮ σ := namedRelativeComplement_sigma hσ hA
  have hDis : D ≤ namedDisjointValue C A := namedEventDifference_disjoint D Z A
  have hU : D ≤ namedUnion₂ C A =ᴮ Z :=
    namedEventDifference_union_of_subset (sigmaEvent_subset hσ hA)
  have hAdd : D ≤ addCut (law.mass C) (law.mass A) =ᴮ law.mass (namedUnion₂ C A) :=
    (le_inf (le_inf hD (le_inf hC hA)) hDis).trans (law.finite.disjointAdd C A)
  exact bSet.bv_trans (le_top.trans (addCut_comm _ _))
    (bSet.bv_trans hAdd (bSet.bv_trans ((le_inf hD hU).trans (law.finite.congr _ _)) (hD.trans law.one)))

theorem section_integral_from_complement
    {S X σ τ ρ tr te jt tn xn jn H : bSet B}
    (train : NamedProbabilityCutReading G S σ tr tn)
    (test : NamedProbabilityCutReading G X τ te xn)
    (joint : NamedProbabilityCutReading G (bSet.prod S X) ρ jt jn)
    (hH : G ≤ H ∈ᴮ ρ) (f : NamedUnitTrainingScore G S σ)
    (hSec : ∀ s, G ⊓ (s ∈ᴮ S) ≤ namedRelationSection X H s ∈ᴮ τ)
    (hVal : ∀ s, G ⊓ (s ∈ᴮ S) ≤ f.value s =ᴮ test.mass (namedRelationSection X H s))
    (hEq : G ≤ f.namedIntegral train.mass =ᴮ joint.mass H) :
    let V := namedRelativeComplement (bSet.prod S X) H
    ∃ g : NamedUnitTrainingScore G S σ,
      (G ≤ V ∈ᴮ ρ) ∧ (∀ s, G ⊓ (s ∈ᴮ S) ≤ namedRelationSection X V s ∈ᴮ τ) ∧
      (∀ s, g.value s = test.mass (namedRelationSection X V s)) ∧
      G ≤ g.namedIntegral train.mass =ᴮ joint.mass V := by
  let V := namedRelativeComplement (bSet.prod S X) H
  let a (s : bSet B) := namedRelationSection X H s
  let v (s : bSet B) := namedRelationSection X V s
  have hV : G ≤ V ∈ᴮ ρ := namedRelativeComplement_sigma joint.finite.sigma hH
  have hSection (s : bSet B) : G ⊓ (s ∈ᴮ S) ≤ v s =ᴮ namedRelativeComplement X (a s) :=
    namedRelationSection_complement (le_top.trans (namedRelativeComplement_spec (bSet.prod S X) H)) inf_le_right
  have hMeas (s : bSet B) : G ⊓ (s ∈ᴮ S) ≤ v s ∈ᴮ τ :=
    bSet.mem_congr (bSet.bv_symm (hSection s)) bSet.bv_refl
      (namedRelativeComplement_sigma (inf_le_left.trans test.finite.sigma) (hSec s))
  have hSum (s : bSet B) : G ⊓ (s ∈ᴮ S) ≤ addCut (f.value s) (test.mass (v s)) =ᴮ checkedCut 1 := by
    have hV' := (le_inf inf_le_left (hSection s)).trans (test.finite.congr _ _)
    exact bSet.bv_trans (addCut_congr (hVal s) hV') (test.add_mass_complement inf_le_left (hSec s))
  let g := f.ofComplementaryValue train.finite.sigma (fun s => test.mass (v s))
    (fun s => (le_inf inf_le_left (hMeas s)).trans (test.finite.typed _))
    (fun s => (le_inf inf_le_left (hMeas s)).trans (test.finite.nonnegative _))
    (fun s => (le_inf inf_le_left (hMeas s)).trans (test.finite.bounded _)) hSum
  refine ⟨g,hV,hMeas,fun s => rfl,?_⟩
  have hAdd := f.namedIntegral_add_eq_one_of_pointwise g train.finite train.one hSum
  have hj := joint.add_mass_complement le_rfl hH
  apply namedCut_eq_of_same_complement (f.namedIntegral_unit train.finite).1 (g.namedIntegral_unit train.finite).1
    ((le_inf le_rfl hV).trans (joint.finite.typed _)) hAdd
  exact bSet.bv_trans (addCut_congr hEq bSet.bv_refl) hj

end NamedProbabilityCutReading

#print axioms NamedProbabilityCutReading.section_integral_from_complement

end A4CH
