import A4CHAtomicProbability
import A4ActualSuccessSections

/-! The literal test-first probability formula on finite atomic inputs,
for arbitrary Boolean-valued decision, observation, and target names. -/

open Fol Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def successAtArgs (rule obs lab A Y t s x : bSet B) : DVec (bSet B) 8 :=
  DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y (DVec.cons t (DVec.cons s (DVec.cons x (DVec.nil))))))))

private theorem successAtArgs_realize (rule obs lab A Y t s x : bSet B) :
    boolean_realize_bounded_formula (S := V B) (successAtArgs rule obs lab A Y t s x) successAtFormula DVec.nil =
      successAtValue rule obs lab A Y t s x :=
  successAtFormula_realize _ _ _ _ _ _ _ _

private theorem genericSuccessAt_test_ext (rule obs lab A Y t s : bSet B) :
    bSet.B_ext (successAtValue rule obs lab A Y t s) := by
  intro x y
  rw [← successAtArgs_realize,← successAtArgs_realize]
  have hVec : (x =ᴮ y) ≤ ⨅ j : Fin 8, (V B).eq
      ((successAtArgs rule obs lab A Y t s x).nth j.val j.isLt) ((successAtArgs rule obs lab A Y t s y).nth j.val j.isLt) := by
    apply le_iInf
    intro j
    fin_cases j <;> first | exact le_rfl | exact bSet.bv_refl
  exact (inf_le_inf_right _ hVec).trans
    (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) _ _ successAtFormula DVec.nil)

def genericSuccessSection (rule obs lab A Y t s X : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun i => successAtValue rule obs lab A Y t s (X.func i))

theorem genericSuccessSection_mem (rule obs lab A Y t s X x : bSet B) :
    (x ∈ᴮ genericSuccessSection rule obs lab A Y t s X) =
      (x ∈ᴮ X) ⊓ successAtValue rule obs lab A Y t s x :=
  A4Borel.comprehension_mem_value _ _ (genericSuccessAt_test_ext rule obs lab A Y t s) x

private theorem genericSuccessSection_correct (rule obs lab A Y t s X event : bSet B) :
    successSectionValue rule obs lab A Y t s X event = (event =ᴮ genericSuccessSection rule obs lab A Y t s X) := by
  let E := genericSuccessSection rule obs lab A Y t s X
  have hMem (x : bSet B) : (x ∈ᴮ E) = (x ∈ᴮ X) ⊓ successAtValue rule obs lab A Y t s x :=
    genericSuccessSection_mem rule obs lab A Y t s X x
  have he : successSectionValue rule obs lab A Y t s X event =
      ⨅ x : bSet B, ((x ∈ᴮ event) ⟹ (x ∈ᴮ E)) ⊓ ((x ∈ᴮ E) ⟹ (x ∈ᴮ event)) := by
    unfold successSectionValue
    simp_rw [hMem]
    rfl
  change _ = (event =ᴮ E)
  rw [he]
  apply le_antisymm
  · apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      exact le_iInf (fun x => (iInf_le _ x).trans inf_le_left)
    · rw [bSet.subset_unfold']
      exact le_iInf (fun x => (iInf_le _ x).trans inf_le_right)
  · apply le_iInf
    intro x
    exact le_inf (_root_.deduction.mp (bSet.B_ext_mem_right event E))
      (_root_.deduction.mp ((le_inf (bSet.bv_symm inf_le_left) inf_le_right).trans (bSet.B_ext_mem_right E event)))

theorem genericSectionProbability_lookup (rule obs lab A Y t s X D p : bSet B) :
    sectionProbabilityValue rule obs lab A Y t s X D p =
      (bSet.pair (genericSuccessSection rule obs lab A Y t s X) p ∈ᴮ D) := by
  unfold sectionProbabilityValue
  simp only [genericSuccessSection_correct]
  apply le_antisymm (iSup_le fun _ => bSet.mem_congr (bSet.pair_congr inf_le_left bSet.bv_refl)
    bSet.bv_refl inf_le_right)
  exact le_iSup_of_le _ (le_inf bSet.bv_refl le_rfl)

private def sectionProbabilityArgs (rule obs lab A Y t s X D p : bSet B) : DVec (bSet B) 10 :=
  DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y (DVec.cons t (DVec.cons s (DVec.cons X (DVec.cons D (DVec.cons p (DVec.nil))))))))))

private theorem sectionProbabilityArgs_realize (rule obs lab A Y t s X D p : bSet B) :
    boolean_realize_bounded_formula (S := V B) (sectionProbabilityArgs rule obs lab A Y t s X D p)
      sectionProbabilityFormula DVec.nil = sectionProbabilityValue rule obs lab A Y t s X D p :=
  sectionProbabilityFormula_realize _ _ _ _ _ _ _ _ _ _

theorem genericSectionProbability_training_ext (rule obs lab A Y t X D p : bSet B) :
    bSet.B_ext (fun s => sectionProbabilityValue rule obs lab A Y t s X D p) := by
  intro x y
  change (x =ᴮ y) ⊓ sectionProbabilityValue rule obs lab A Y t x X D p ≤
    sectionProbabilityValue rule obs lab A Y t y X D p
  rw [← sectionProbabilityArgs_realize,← sectionProbabilityArgs_realize]
  have hVec : (x =ᴮ y) ≤ ⨅ j : Fin 10, (V B).eq
      ((sectionProbabilityArgs rule obs lab A Y t x X D p).nth j.val j.isLt)
      ((sectionProbabilityArgs rule obs lab A Y t y X D p).nth j.val j.isLt) := by
    apply le_iInf
    intro j
    fin_cases j <;> first | exact le_rfl | exact bSet.bv_refl
  exact (inf_le_inf_right _ hVec).trans
    (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) _ _ sectionProbabilityFormula DVec.nil)

variable {F : Type} [Fintype F]

/-- On the Boolean branch specified by its actual success indicators, the
section probability in the first-order risk formula equals the exact
weighted sum over the named test atoms. -/
theorem atomicSectionProbability_forces_mass (rule obs lab A Y t s : bSet B) (x : F → bSet B)
    (w : F → ℝ) (mask : F → Bool) {Γ : B}
    (hMask : ∀ i, Γ ≤ if mask i then successAtValue rule obs lab A Y t s (x i)
      else (successAtValue rule obs lab A Y t s (x i))ᶜ) :
    Γ ≤ sectionProbabilityValue rule obs lab A Y t s (atomicCarrier x) (atomicProbabilityGraph x w)
      (groundRealCut B (atomicMass w mask)) := by
  rw [genericSectionProbability_lookup]
  let E := genericSuccessSection rule obs lab A Y t s (atomicCarrier x)
  have hSub : Γ ≤ E ⊆ᴮ atomicCarrier x := bSet.subset.mk_subset
  have hPat : Γ ≤ atomicPattern x E mask := by
    apply le_iInf
    intro i
    have hAt : (x i ∈ᴮ E) = successAtValue rule obs lab A Y t s (x i) := by
      have hX : (⊤ : B) ≤ x i ∈ᴮ atomicCarrier x := bSet.mem_mk' (atomicCarrier x) i
      unfold E
      rw [genericSuccessSection_mem,top_le_iff.mp hX,top_inf_eq]
    rw [hAt]
    exact hMask i
  exact atomicProbabilityGraph_forces_mass x w mask hSub hPat

/-- The test-first formula cannot attach a second probability to the
same section of the actual atomic law. -/
theorem atomicSectionProbability_unique (rule obs lab A Y t s : bSet B) (x : F → bSet B)
    (w : F → ℝ) {Γ : B} {p q : bSet B}
    (hSep : ∀ i j, i ≠ j → (x i =ᴮ x j) = ⊥)
    (hp : Γ ≤ sectionProbabilityValue rule obs lab A Y t s (atomicCarrier x) (atomicProbabilityGraph x w) p)
    (hq : Γ ≤ sectionProbabilityValue rule obs lab A Y t s (atomicCarrier x) (atomicProbabilityGraph x w) q) :
    Γ ≤ p =ᴮ q := by
  rw [genericSectionProbability_lookup] at hp hq
  exact bSet.eq_of_is_func_of_eq (le_top.trans (atomicProbabilityGraph_is_func x w hSep)) bSet.bv_refl hp hq

#print axioms genericSectionProbability_training_ext
#print axioms atomicSectionProbability_forces_mass
#print axioms atomicSectionProbability_unique

end A4CH
