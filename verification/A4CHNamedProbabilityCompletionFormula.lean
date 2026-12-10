import A4CHCompletionFormula
import A4CHNamedProductProbabilityFormula

/-! Complete first-order specification of completion, including the actual
extension of the Borel probability graph. -/

open Fol A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- The second graph extends the first on every event in the given family.
Arguments are the original family, original graph, and extended graph. -/
def extendsProbabilityFormula : F 3 :=
  bd_all (bd_imp (mem' (v 0) (v 1))
    (bd_all (bd_imp (mem' (pair' (v 1) (v 0)) (v 3)) (mem' (pair' (v 1) (v 0)) (v 4)))))

private def extendsProbabilityValue (σ g h : bSet B) : B :=
  ⨅ U : bSet B, (U ∈ᴮ σ) ⟹ ⨅ p : bSet B, (bSet.pair U p ∈ᴮ g) ⟹ (bSet.pair U p ∈ᴮ h)

private theorem extendsProbabilityFormula_realize (σ g h : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons σ (.cons g (.cons h .nil)))
      extendsProbabilityFormula .nil = extendsProbabilityValue σ g h := by
  simp only [extendsProbabilityFormula,extendsProbabilityValue,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_forall]

private theorem extendsProbability_masses {G : B} {X σ τ g h n m : bSet B}
    (μ : NamedProbabilityCutReading G X σ g n) (ν : NamedProbabilityCutReading G X τ h m)
    (hν : G ≤ bSet.is_func h) (hSub : G ≤ σ ⊆ᴮ τ)
    (he : G ≤ extendsProbabilityValue σ g h) (U : bSet B) :
    G ⊓ (U ∈ᴮ σ) ≤ ν.mass U =ᴮ μ.mass U := by
  let D := G ⊓ (U ∈ᴮ σ)
  have hAt : D ≤ ⨅ p : bSet B, (bSet.pair U p ∈ᴮ g) ⟹ (bSet.pair U p ∈ᴮ h) :=
    (le_inf (inf_le_left.trans (he.trans (iInf_le _ U))) inf_le_right).trans bv_imp_elim
  have hh : D ≤ bSet.pair U (μ.mass U) ∈ᴮ h :=
    (le_inf (hAt.trans (iInf_le _ (μ.mass U))) (μ.lookup U)).trans bv_imp_elim
  have hU : D ≤ U ∈ᴮ τ := bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
  exact bSet.eq_of_is_func_of_eq (inf_le_left.trans hν) bSet.bv_refl
    ((le_inf inf_le_left hU).trans (ν.lookup U)) hh

private theorem extendsProbability_of_masses {G : B} {X σ τ g h n m : bSet B}
    (μ : NamedProbabilityCutReading G X σ g n) (ν : NamedProbabilityCutReading G X τ h m)
    (hμ : G ≤ bSet.is_func g) (hSub : G ≤ σ ⊆ᴮ τ)
    (he : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ ν.mass U =ᴮ μ.mass U) :
    G ≤ extendsProbabilityValue σ g h := by
  apply le_iInf
  intro U
  rw [← _root_.deduction]
  apply le_iInf
  intro p
  rw [← _root_.deduction]
  let D := (G ⊓ (U ∈ᴮ σ)) ⊓ (bSet.pair U p ∈ᴮ g)
  have hD : D ≤ G := inf_le_left.trans inf_le_left
  have hU : D ≤ U ∈ᴮ τ :=
    bSet.mem_of_mem_subset (hD.trans hSub) (inf_le_left.trans inf_le_right)
  have hq : D ≤ μ.mass U =ᴮ p :=
    bSet.eq_of_is_func_of_eq (hD.trans hμ) bSet.bv_refl (inf_le_left.trans (μ.lookup U)) inf_le_right
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_trans (inf_le_left.trans (he U)) hq))
    bSet.bv_refl ((le_inf hD hU).trans (ν.lookup U))

/-- Free arguments: completed algebra, completed probability, outer nulls,
carrier, Borel algebra, Borel probability, reals, zero, one, addition. -/
def namedProbabilityCompletionFormula : F 10 :=
  let outer : F 10 := PaperFormula.instantiate outerNullFamilyFormula
    (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) (.cons (v 7) .nil)))))
  let family : F 10 := PaperFormula.instantiate completionFamilyFormula
    (.cons (v 0) (.cons (v 3) (.cons (v 4) (.cons (v 2) .nil))))
  let law : F 10 := PaperFormula.instantiate namedProbabilityLawFormula
    (.cons (v 1) (.cons (v 0) (.cons (v 3) (.cons (v 6) (.cons (v 7)
      (.cons (v 8) (.cons (v 2) (.cons (v 9) .nil))))))))
  let extendsLaw : F 10 := PaperFormula.instantiate extendsProbabilityFormula
    (.cons (v 4) (.cons (v 5) (.cons (v 1) .nil)))
  bd_and (bd_and (bd_and outer family) law) extendsLaw

def namedProbabilityCompletionArguments (R h N X σ g : bSet B) : DVec (bSet B) 10 :=
  .cons R (.cons h (.cons N (.cons X (.cons σ (.cons g
    (.cons (roundedCutCarrier B) (.cons (checkedCut 0) (.cons (checkedCut 1) (.cons (namedProbabilityCutAdditionGraph B) .nil)))))))))

private theorem namedProbabilityCompletionFormula_realize (R h N X σ g : bSet B) :
    boolean_realize_bounded_formula (S := V B) (namedProbabilityCompletionArguments R h N X σ g)
      namedProbabilityCompletionFormula .nil =
    (boolean_realize_bounded_formula (S := V B)
      (.cons N (.cons X (.cons σ (.cons g (.cons (checkedCut 0) .nil))))) outerNullFamilyFormula .nil ⊓
      (R =ᴮ namedCompletedFamily X σ N)) ⊓
    boolean_realize_bounded_formula (S := V B)
      (namedProbabilityLawArguments X R h (roundedCutCarrier B) (checkedCut 0) (checkedCut 1) N
        (namedProbabilityCutAdditionGraph B)) namedProbabilityLawFormula .nil ⊓
    extendsProbabilityValue σ g h := by
  simp only [namedProbabilityCompletionFormula,namedProbabilityCompletionArguments,namedProbabilityLawArguments,
    boolean_realize_bounded_formula_and,PaperFormula.realize_instantiate,
    DVec.map,boolean_realize_bounded_term,DVec.nth,completionFamilyFormula_realize,extendsProbabilityFormula_realize]
  rfl

private theorem namedCompletedFamily_congr_nulls {G : B} (X σ : bSet B) {N M : bSet B}
    (h : G ≤ N =ᴮ M) : G ≤ namedCompletedFamily X σ N =ᴮ namedCompletedFamily X σ M := by
  let R := namedCompletedFamily X σ N
  have hp := completionFamilyFormula_realize R X σ N
  have hq := completionFamilyFormula_realize R X σ M
  have hEq : G ≤ ⨅ i : Fin 4, (V B).eq
      ((DVec.cons R (.cons X (.cons σ (.cons N .nil)))).nth' i)
      ((DVec.cons R (.cons X (.cons σ (.cons M .nil)))).nth' i) := by
    apply le_iInf
    intro i
    fin_cases i <;> first | exact h | exact bSet.bv_refl
  exact ((le_inf hEq ((le_top.trans bSet.bv_refl).trans_eq hp.symm)).trans
    (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) _ _ completionFamilyFormula .nil)).trans_eq hq

set_option maxHeartbeats 1500000 in
/-- At the canonical arithmetic names the one formula recognizes exactly
the completed family, all outer-null events, and the completed probability. -/
theorem namedProbabilityCompletionFormula_iff_reference {G : B} {X σ g n : bSet B}
    (μ : NamedProbabilityCutReading G X σ g n) (hf : G ≤ bSet.is_func g)
    (C : NamedCompletedReferenceLaw μ) (R h N : bSet B) :
    G ≤ boolean_realize_bounded_formula (S := V B) (namedProbabilityCompletionArguments R h N X σ g)
      namedProbabilityCompletionFormula .nil ↔
    G ≤ (R =ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) ⊓
      ((h =ᴮ C.graph) ⊓ (N =ᴮ namedBorelOuterNull X σ μ.mass)) := by
  let N₀ := namedBorelOuterNull X σ μ.mass
  let R₀ := namedCompletedFamily X σ N₀
  have hSub : G ≤ σ ⊆ᴮ R₀ := by
    apply namedEvent_subset_of_mem
    intro U
    exact namedCompletedFamily_contains (inf_le_left.trans μ.finite.sigma) inf_le_right
      (inf_le_left.trans (namedBorelOuterNull_empty μ))
  constructor
  · intro hF
    rw [namedProbabilityCompletionFormula_realize] at hF
    have hN : G ≤ N =ᴮ N₀ := (outerNullFamilyFormula_iff_on μ hf N).mp
      (hF.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
    have hR := bSet.bv_trans (hF.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      (namedCompletedFamily_congr_nulls X σ hN)
    have hLaw := namedProbabilityCutGraph_of_canonicalLawFormula (hF.trans (inf_le_left.trans inf_le_right))
    have hν := namedProbabilityCutGraph_congr_sigma hR hLaw
    obtain ⟨ν⟩ := hν.exists_reading
    have he := extendsProbability_masses μ ν (hν.function.trans (inf_le_left.trans inf_le_left))
      hSub (hF.trans inf_le_right)
    exact le_inf hR (le_inf (namedProbabilityCompletion_unique μ C ν hν.function he) hN)
  · intro hEq
    let a := namedProbabilityCompletionArguments R₀ C.graph N₀ X σ g
    let b := namedProbabilityCompletionArguments R h N X σ g
    have hA : G ≤ boolean_realize_bounded_formula (S := V B) a namedProbabilityCompletionFormula .nil := by
      change G ≤ boolean_realize_bounded_formula (S := V B) (namedProbabilityCompletionArguments R₀ C.graph N₀ X σ g)
        namedProbabilityCompletionFormula .nil
      rw [namedProbabilityCompletionFormula_realize]
      exact le_inf (le_inf (le_inf ((outerNullFamilyFormula_iff_on μ hf N₀).mpr bSet.bv_refl) bSet.bv_refl)
        (namedProbabilityCutGraph_iff_canonicalLawFormula.mp C.is_probability))
        (extendsProbability_of_masses μ C.reading hf hSub C.preserves_borel_mass)
    have hb : G ≤ ⨅ i : Fin 10, (V B).eq (a.nth' i) (b.nth' i) := by
      apply le_iInf
      intro i
      fin_cases i <;> first
        | exact bSet.bv_symm (hEq.trans inf_le_left)
        | exact bSet.bv_symm (hEq.trans (inf_le_right.trans inf_le_left))
        | exact bSet.bv_symm (hEq.trans (inf_le_right.trans inf_le_right))
        | exact bSet.bv_refl
    exact (le_inf hb hA).trans
      (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) a b namedProbabilityCompletionFormula .nil)

#print axioms namedProbabilityCompletionFormula_iff_reference
end A4CH
