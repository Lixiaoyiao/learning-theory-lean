import A4DedekindCoverCardinals
import A4FormulaSubstitution

/-! First-order conditions for null sections and sections measurable in the
completion of an internal Borel probability space. -/

open LeanPapers.DirectSums.Risk A4RationalCovers Fol Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CompletedSections

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- The indicated section of a relation is contained in a member of the
given null family, with all comparisons restricted to the carrier. -/
def sectionOuterNullValue {I : Type} (rel row carrier nulls : Name I) : Algebra I :=
  ⨆ N : Name I, (N ∈ᴮ nulls) ⊓ ⨅ y : Name I,
    ((y ∈ᴮ carrier) ⊓ (bSet.pair row y ∈ᴮ rel)) ⟹ (y ∈ᴮ N)

/-- The section agrees with a member of the given Borel family except on a
member of the null family. This is the targetwise completion condition. -/
def completedSectionValue {I : Type} (rel row carrier borel nulls : Name I) : Algebra I :=
  ⨆ B : Name I, (B ∈ᴮ borel) ⊓ ⨆ N : Name I, (N ∈ᴮ nulls) ⊓ ⨅ y : Name I,
    (y ∈ᴮ carrier) ⟹ ((y ∈ᴮ N)ᶜ ⟹ bihimp (bSet.pair row y ∈ᴮ rel) (y ∈ᴮ B))

/-- Free variables in order: relation, row, carrier, null family. -/
def sectionOuterNullFormula : bounded_formula L_ZFC 4 :=
  bd_ex (bd_and (mem' (v 0) (v 4)) (bd_all
    (bd_imp (bd_and (mem' (v 0) (v 4)) (mem' (pair' (v 3) (v 0)) (v 2))) (mem' (v 0) (v 1)))))

/-- Free variables in order: relation, row, carrier, Borel family, null family. -/
def completedSectionFormula : bounded_formula L_ZFC 5 :=
  bd_ex (bd_and (mem' (v 0) (v 4)) (bd_ex (bd_and (mem' (v 0) (v 6))
    (bd_all (bd_imp (mem' (v 0) (v 5)) (bd_imp (bd_not (mem' (v 0) (v 1)))
      (bd_biimp (mem' (pair' (v 4) (v 0)) (v 3)) (mem' (v 0) (v 2)))))))))

theorem sectionOuterNullFormula_realize {I : Type} (rel row carrier nulls : Name I) :
    boolean_realize_bounded_formula (S := V (Algebra I))
      (DVec.cons rel (DVec.cons row (DVec.cons carrier (DVec.cons nulls DVec.nil))))
      sectionOuterNullFormula DVec.nil = sectionOuterNullValue rel row carrier nulls := by
  simp only [sectionOuterNullFormula,sectionOuterNullValue,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',boolean_realize_bounded_term,
    DVec.nth,V_forall,V_exists]
  rfl

theorem completedSectionFormula_realize {I : Type} (rel row carrier borel nulls : Name I) :
    boolean_realize_bounded_formula (S := V (Algebra I))
      (DVec.cons rel (DVec.cons row (DVec.cons carrier (DVec.cons borel (DVec.cons nulls DVec.nil)))))
      completedSectionFormula DVec.nil = completedSectionValue rel row carrier borel nulls := by
  simp only [completedSectionFormula,completedSectionValue,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_biimp,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula_not,
    boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',boolean_realize_bounded_term,
    DVec.nth,V_forall,V_exists]
  rfl

private theorem mem_namedFilter {I : Type} (carrier : Name I) (P : Name I → Algebra I)
    (hP : bSet.B_ext P) (y : Name I) :
    (y ∈ᴮ bSet.subset.mk (u := carrier) (fun i => P (carrier.func i))) = (y ∈ᴮ carrier) ⊓ P y := by
  apply le_antisymm
  · apply le_inf (bSet.mem_of_mem_subset.mk le_rfl)
    refine ((bSet.mem_subset.mk_iff (x := carrier)).mp le_rfl).trans ?_
    apply iSup_le
    intro i
    apply le_trans _ (hP (carrier.func i) y)
    apply le_inf
    · rw [bSet.bv_eq_symm]
      exact inf_le_left
    · exact inf_le_right.trans inf_le_left
  · apply (bSet.mem_subset.mk_iff (x := carrier)).mpr
    rw [bSet.mem_unfold, iSup_inf_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le i
    refine le_inf (inf_le_left.trans inf_le_right) (le_inf ?_ (inf_le_left.trans inf_le_left))
    exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (hP y (carrier.func i))

/-- A section as an actual named subset of a given carrier. -/
def namedSection {I : Type} (rel row carrier : Name I) : Name I :=
  bSet.subset.mk (u := carrier) (fun i => bSet.pair row (carrier.func i) ∈ᴮ rel)

theorem namedSection_mem {I : Type} (rel row carrier y : Name I) :
    (y ∈ᴮ namedSection rel row carrier) = (y ∈ᴮ carrier) ⊓ (bSet.pair row y ∈ᴮ rel) :=
  mem_namedFilter carrier _ bSet.B_ext_pair_mem_right y

/-- A set of named cuts is null if some length-valid rational interval
graph covers every member. -/
def rationalOuterNullValue {I : Type} (T : Name I) : Algebra I :=
  ⨆ c : Name I, rationalCoverGraphValid c ⊓
    ⨅ y : Name I, (y ∈ᴮ T) ⟹ rationalCoverGraphCovers c y

theorem rationalOuterNullValue_ext {I : Type} : bSet.B_ext (@rationalOuterNullValue I) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iInf (h := fun _ =>
    bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))))

/-- The internal family of outer-null subsets of a carrier of named cuts. -/
def rationalNullFamily {I : Type} (carrier : Name I) : Name I :=
  let P := bSet.bv_powerset carrier
  bSet.subset.mk (u := P) (fun i => rationalOuterNullValue (P.func i))

theorem rationalNullFamily_mem {I : Type} (carrier T : Name I) :
    (T ∈ᴮ rationalNullFamily carrier) = (T ⊆ᴮ carrier) ⊓ rationalOuterNullValue T := by
  unfold rationalNullFamily
  rw [mem_namedFilter _ _ rationalOuterNullValue_ext]
  have h : (T ∈ᴮ bSet.bv_powerset carrier) = (T ⊆ᴮ carrier) :=
    le_antisymm (bSet.bv_powerset_spec.mpr le_rfl) (bSet.bv_powerset_spec.mp le_rfl)
  rw [h]

private theorem rationalOuterNullValue_mono {I : Type} {S T : Name I} {Γ : Algebra I}
    (hST : Γ ≤ (S ⊆ᴮ T)) (hT : Γ ≤ rationalOuterNullValue T) : Γ ≤ rationalOuterNullValue S := by
  let P (c : Name I) := rationalCoverGraphValid c ⊓
    ⨅ y : Name I, (y ∈ᴮ T) ⟹ rationalCoverGraphCovers c y
  have hExt : bSet.B_ext P := bSet.B_ext_inf rationalCoverGraphValid_ext
    (bSet.B_ext_iInf (h := fun y => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
      (h₂ := rationalCoverGraphCovers_ext y)))
  obtain ⟨c,hc⟩ := bSet.exists_convert (ϕ := P) hT hExt
  apply le_iSup_of_le c
  refine le_inf (hc.trans inf_le_left) (le_iInf fun y => ?_)
  rw [← _root_.deduction]
  have hs : Γ ⊓ (y ∈ᴮ S) ≤ y ∈ᴮ T := bSet.mem_of_mem_subset (inf_le_left.trans hST) inf_le_right
  exact (le_inf (inf_le_left.trans (hc.trans (inf_le_right.trans (iInf_le _ y)))) hs).trans bv_imp_elim

private theorem namedFilter_null {I : Type} (carrier : Name I) (P : Name I → Algebra I)
    (hExt : bSet.B_ext P) :
    (⨆ N : Name I, (N ∈ᴮ rationalNullFamily carrier) ⊓ ⨅ y : Name I,
      ((y ∈ᴮ carrier) ⊓ P y) ⟹ (y ∈ᴮ N)) =
      rationalOuterNullValue (bSet.subset.mk (u := carrier) (fun i => P (carrier.func i))) := by
  let S := bSet.subset.mk (u := carrier) (fun i => P (carrier.func i))
  have hLe (N : Name I) : (⨅ y : Name I, ((y ∈ᴮ carrier) ⊓ P y) ⟹ (y ∈ᴮ N)) = (S ⊆ᴮ N) := by
    rw [bSet.subset_unfold']
    apply iInf_congr
    intro y
    exact congrArg (fun a => a ⟹ (y ∈ᴮ N)) (mem_namedFilter carrier P hExt y).symm
  simp_rw [hLe]
  apply le_antisymm
  · apply iSup_le
    intro N
    rw [rationalNullFamily_mem]
    exact rationalOuterNullValue_mono inf_le_right (inf_le_left.trans inf_le_right)
  · apply le_iSup_of_le S
    rw [rationalNullFamily_mem]
    exact le_inf (le_inf bSet.subset.mk_subset le_rfl) bSet.subset_self

theorem sectionOuterNullValue_eq_named {I : Type} (rel row carrier : Name I) :
    sectionOuterNullValue rel row carrier (rationalNullFamily carrier) =
      rationalOuterNullValue (namedSection rel row carrier) :=
  namedFilter_null carrier _ bSet.B_ext_pair_mem_right

private theorem iffValue_ext {I : Type} {F G : Name I → Algebra I}
    (hF : bSet.B_ext F) (hG : bSet.B_ext G) : bSet.B_ext (fun y => bihimp (F y) (G y)) := by
  have he (y : Name I) : bihimp (F y) (G y) = ((F y ⟹ G y) ⊓ (G y ⟹ F y)) := by
    simp only [bihimp,himp_eq,_root_.imp,sup_comm]
    exact inf_comm _ _
  simp_rw [he]
  exact bSet.B_ext_inf (bSet.B_ext_imp (h₁ := hF) (h₂ := hG))
    (bSet.B_ext_imp (h₁ := hG) (h₂ := hF))

/-- The actual named disagreement set between a section and a proposed
Borel representative, restricted to the measurable carrier. -/
def namedSectionDisagreement {I : Type} (rel row carrier B : Name I) : Name I :=
  bSet.subset.mk (u := carrier) (fun i =>
    (bihimp (bSet.pair row (carrier.func i) ∈ᴮ rel) (carrier.func i ∈ᴮ B))ᶜ)

theorem namedSectionDisagreement_mem {I : Type} (rel row carrier B y : Name I) :
    (y ∈ᴮ namedSectionDisagreement rel row carrier B) =
      (y ∈ᴮ carrier) ⊓ (bihimp (bSet.pair row y ∈ᴮ rel) (y ∈ᴮ B))ᶜ :=
  mem_namedFilter carrier _ (bSet.B_ext_neg (h :=
    iffValue_ext bSet.B_ext_pair_mem_right bSet.B_ext_mem_left)) y

private theorem guard_iff_eq {β : Type*} [BooleanAlgebra β] (x n p : β) :
    (x ⟹ (nᶜ ⟹ p)) = ((x ⊓ pᶜ) ⟹ n) := by
  simp only [_root_.imp,compl_compl,compl_inf]
  ac_rfl

/-- In the concrete rational outer-null family, the completion formula says
exactly that a Borel representative has rationally covered disagreement. -/
theorem completedSectionValue_eq_namedDisagreement {I : Type} (rel row carrier borel : Name I) :
    completedSectionValue rel row carrier borel (rationalNullFamily carrier) =
      ⨆ B : Name I, (B ∈ᴮ borel) ⊓ rationalOuterNullValue (namedSectionDisagreement rel row carrier B) := by
  unfold completedSectionValue
  apply iSup_congr
  intro B
  simp_rw [guard_iff_eq]
  exact congrArg (fun a => (B ∈ᴮ borel) ⊓ a)
    (namedFilter_null carrier _ (bSet.B_ext_neg (h := iffValue_ext bSet.B_ext_pair_mem_right bSet.B_ext_mem_left)))

/-- A subset is completed measurable when it has a Borel representative
off a member of the null family. -/
def completedSetValue {I : Type} (carrier borel nulls S : Name I) : Algebra I :=
  ⨆ B : Name I, (B ∈ᴮ borel) ⊓ ⨆ N : Name I, (N ∈ᴮ nulls) ⊓ ⨅ y : Name I,
    (y ∈ᴮ carrier) ⟹ ((y ∈ᴮ N)ᶜ ⟹ bihimp (y ∈ᴮ S) (y ∈ᴮ B))

private theorem completedSetValue_ext {I : Type} (carrier borel nulls : Name I) :
    bSet.B_ext (completedSetValue carrier borel nulls) := by
  unfold completedSetValue
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ :=
        bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := iffValue_ext bSet.B_ext_mem_right bSet.B_ext_const)))))))

/-- The completed family as an actual set name over the given carrier. -/
def completedTestFamily {I : Type} (carrier borel nulls : Name I) : Name I :=
  let P := bSet.bv_powerset carrier
  bSet.subset.mk (u := P) (fun i => completedSetValue carrier borel nulls (P.func i))

theorem completedTestFamily_mem {I : Type} (carrier borel nulls S : Name I) :
    (S ∈ᴮ completedTestFamily carrier borel nulls) = (S ⊆ᴮ carrier) ⊓ completedSetValue carrier borel nulls S := by
  unfold completedTestFamily
  rw [mem_namedFilter _ _ (completedSetValue_ext carrier borel nulls)]
  have h : (S ∈ᴮ bSet.bv_powerset carrier) = (S ⊆ᴮ carrier) :=
    le_antisymm (bSet.bv_powerset_spec.mpr le_rfl) (bSet.bv_powerset_spec.mp le_rfl)
  rw [h]

private theorem guarded_bihimp_inf {β : Type*} [BooleanAlgebra β] (x n p q : β) :
    (x ⟹ (nᶜ ⟹ bihimp (x ⊓ p) q)) = (x ⟹ (nᶜ ⟹ bihimp p q)) := by
  have aux (d : β) (hd : d ≤ x) : (d ≤ bihimp (x ⊓ p) q) ↔ d ≤ bihimp p q := by
    rw [le_bihimp_iff,le_bihimp_iff,← inf_assoc,inf_eq_left.mpr hd]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁,h₂.trans inf_le_right⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁,le_inf (inf_le_left.trans hd) h₂⟩
  apply le_antisymm
  · rw [← _root_.deduction,← _root_.deduction]
    apply (aux _ (inf_le_left.trans inf_le_right)).mp
    rw [_root_.deduction,_root_.deduction]
  · rw [← _root_.deduction,← _root_.deduction]
    apply (aux _ (inf_le_left.trans inf_le_right)).mpr
    rw [_root_.deduction,_root_.deduction]

/-- The explicit first-order section predicate is membership in the actual
completed family after forming the section's named set. -/
theorem namedSection_mem_completedTestFamily {I : Type} (rel row carrier borel nulls : Name I) :
    (namedSection rel row carrier ∈ᴮ completedTestFamily carrier borel nulls) =
      completedSectionValue rel row carrier borel nulls := by
  rw [completedTestFamily_mem,show (namedSection rel row carrier ⊆ᴮ carrier) = ⊤ from
    le_antisymm le_top bSet.subset.mk_subset,top_inf_eq]
  unfold completedSetValue completedSectionValue
  simp_rw [namedSection_mem,guarded_bihimp_inf]

#print axioms sectionOuterNullFormula_realize
#print axioms completedSectionFormula_realize
#print axioms sectionOuterNullValue_eq_named
#print axioms completedSectionValue_eq_namedDisagreement
#print axioms namedSection_mem_completedTestFamily

end A4CompletedSections
