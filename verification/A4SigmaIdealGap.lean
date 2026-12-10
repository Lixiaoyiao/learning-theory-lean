import A4CodedNullSigmaIdeal

/-! A closed sentence in which the witness family is required to be a sigma ideal. -/

open Fol Lattice LeanPapers.DirectSums.Risk
open scoped Flypitch bSet Cardinal

noncomputable section

namespace A4CodedNull

section BooleanModels

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def seqUnionMemberValue (f N z : bSet B) : B :=
  ⨆ S : bSet B, ((S ∈ᴮ N) ⊓ (z ∈ᴮ S)) ⊓ ⨆ i : bSet B, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i S ∈ᴮ f)

def sigmaIdealClosureValue (N : bSet B) : B :=
  (⨅ (T : bSet B) (S : bSet B), ((T ∈ᴮ N) ⊓ (S ⊆ᴮ T)) ⟹ (S ∈ᴮ N)) ⊓
  (⨅ (f : bSet B) (U : bSet B), (bSet.is_func' bSet.omega N f ⊓
    (⨅ z : bSet B, (z ∈ᴮ U) ⟹ seqUnionMemberValue f N z)) ⟹ (U ∈ᴮ N))

private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

def seqUnionMemberFormula : bounded_formula L_ZFC 3 :=
  bd_ex (bd_and (bd_and (mem' (v 0) (v 3)) (mem' (v 1) (v 0)))
    (bd_ex (bd_and (mem' (v 0) ω') (mem' (pair' (v 0) (v 1)) (v 3)))))

theorem realize_seqUnionMemberFormula (f N z : V B) :
    boolean_realize_bounded_formula (DVec.cons z (DVec.cons f (DVec.cons N DVec.nil)))
      seqUnionMemberFormula DVec.nil = seqUnionMemberValue f N z := by
  simp only [seqUnionMemberFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term,DVec.nth,V_exists]
  rfl

/-- The sole free variable is the family. A subset of a union of a named
sequence in the family must be a member of the family. -/
def sigmaIdealClosureFormula : bounded_formula L_ZFC 1 :=
  bd_and
    (bd_all (bd_all (bd_imp (bd_and (mem' (v 1) (v 2)) (subset'' (v 0) (v 1))) (mem' (v 0) (v 2)))))
    (bd_all (bd_all (bd_imp
      (bd_and (PaperFormula.instantiate is_func'_f (DVec.cons (v 1) (DVec.cons (v 2) (DVec.cons ω' DVec.nil))))
        (bd_all (bd_imp (mem' (v 0) (v 1)) (PaperFormula.instantiate seqUnionMemberFormula
          (DVec.cons (v 0) (DVec.cons (v 2) (DVec.cons (v 3) DVec.nil)))))))
      (mem' (v 0) (v 2)))))

theorem realize_sigmaIdealClosureFormula (N : V B) :
    boolean_realize_bounded_formula (DVec.cons N DVec.nil) sigmaIdealClosureFormula DVec.nil = sigmaIdealClosureValue N := by
  simp only [sigmaIdealClosureFormula,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula_subset',PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term,DVec.nth,realize_is_func'_f,realize_seqUnionMemberFormula,
    boolean_realize_bounded_formula,V_forall]
  rfl

/-- The family-gap sentence with downward and countable-union closure. The
included family-gap clauses ensure the ideal contains singletons and is proper. -/
def sigmaIdealGapSentence : sentence L_ZFC :=
  bd_ex (bd_ex (bd_and
    (PaperFormula.instantiate uncountableOrdinalFormula (DVec.cons (v 1) DVec.nil))
    (bd_and familyGapFormula (sigmaIdealClosureFormula.cast (by decide)))))

theorem sigmaIdealGapSentence_realize : boolean_realize_sentence (V B) sigmaIdealGapSentence =
    ⨆ (x : bSet B) (N : bSet B), (bSet.Ord x ⊓ (bSet.larger_than bSet.omega x)ᶜ) ⊓
      (familyGapValue x N ⊓ sigmaIdealClosureValue N) := by
  change boolean_realize_bounded_formula (S := V B) DVec.nil sigmaIdealGapSentence DVec.nil = _
  simp only [sigmaIdealGapSentence,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_cast_bounded_formula,DVec.trunc,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term,DVec.nth,realize_uncountableOrdinalFormula,realize_familyGapFormula,
    realize_sigmaIdealClosureFormula,V_exists]

end BooleanModels

section RandomModel

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev RandomAlgebra := RandomRealProbabilityAlgebra Coordinates
private abbrev RandomName := bSet RandomAlgebra
private abbrev R : RandomName := bSet.bv_powerset bSet.omega
private abbrev bound : RandomName := bSet.bv_powerset R
private abbrev family : RandomName := A4FamilyGap.codedNullFamily

private theorem codedFamily_mem (T : RandomName) :
    (T ∈ᴮ family) = (T ∈ᴮ bound) ⊓ randomCodedNull T := A4FamilyGap.codedNullFamily_mem T

private theorem le_codedNullSequenceValue (f : RandomName) :
    bSet.is_func' bSet.omega family f ≤ codedNullSequenceValue f := by
  apply le_inf inf_le_left
  apply le_iInf
  intro n
  rw [← _root_.deduction]
  have hg := ((show bSet.is_func' bSet.omega family f ≤ bSet.is_total bSet.omega family f from inf_le_right).trans
    (iInf_le _ n))
  refine ((le_inf (inf_le_left.trans hg) inf_le_right).trans bv_imp_elim).trans (iSup_mono fun T => ?_)
  rw [codedFamily_mem T]
  exact le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (inf_le_left.trans inf_le_right)

private theorem seqUnionMember_le (f z : RandomName) : seqUnionMemberValue f family z ≤
    (z ∈ᴮ R) ⊓ (z ∈ᴮ bSet.bv_union (bSet.image bSet.omega bound f)) := by
  apply iSup_le
  intro T
  let Γ := ((T ∈ᴮ family) ⊓ (z ∈ᴮ T)) ⊓ ⨆ i : RandomName, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i T ∈ᴮ f)
  have hT : Γ ≤ T ∈ᴮ bound := inf_le_left.trans (inf_le_left.trans ((codedFamily_mem T).le.trans inf_le_left))
  have hz : Γ ≤ z ∈ᴮ T := inf_le_left.trans inf_le_right
  refine le_inf (bSet.mem_of_mem_subset (bSet.bv_powerset_spec.mpr hT) hz) ?_
  apply bSet.mem_bv_union_iff.mpr
  exact le_iSup_of_le T (le_inf (bSet.mem_image_iff.mpr ⟨hT,inf_le_right⟩) hz)

theorem randomCodedNullFamily_sigmaIdeal : (⊤ : RandomAlgebra) ≤ sigmaIdealClosureValue family := by
  apply le_inf
  · apply le_iInf
    intro T
    apply le_iInf
    intro S
    rw [← _root_.deduction,codedFamily_mem S]
    let Γ := (⊤ : RandomAlgebra) ⊓ ((T ∈ᴮ family) ⊓ (S ⊆ᴮ T))
    have hT : Γ ≤ (T ∈ᴮ bound) ⊓ randomCodedNull T := inf_le_right.trans (inf_le_left.trans (codedFamily_mem T).le)
    have hSub : Γ ≤ S ⊆ᴮ T := inf_le_right.trans inf_le_right
    exact le_inf (bSet.bv_powerset_spec.mp ((le_inf hSub (bSet.bv_powerset_spec.mpr (hT.trans inf_le_left))).trans bSet.subset_trans))
      (randomCodedNull_mono hSub (hT.trans inf_le_right))
  · apply le_iInf
    intro f
    apply le_iInf
    intro U
    rw [← _root_.deduction,codedFamily_mem U]
    let Γ := (⊤ : RandomAlgebra) ⊓ (bSet.is_func' bSet.omega family f ⊓
      (⨅ z : RandomName, (z ∈ᴮ U) ⟹ seqUnionMemberValue f family z))
    have hFunc : Γ ≤ bSet.is_func' bSet.omega family f := inf_le_right.trans inf_le_left
    have hUnion : Γ ≤ randomCodedNull (bSet.bv_union (bSet.image bSet.omega bound f)) :=
      randomCodedNull_internal_union f (hFunc.trans (le_codedNullSequenceValue f))
    have hSub (z : RandomName) : Γ ⊓ (z ∈ᴮ U) ≤
        (z ∈ᴮ R) ⊓ (z ∈ᴮ bSet.bv_union (bSet.image bSet.omega bound f)) := by
      have hVal : Γ ≤ (z ∈ᴮ U) ⟹ seqUnionMemberValue f family z :=
        inf_le_right.trans (inf_le_right.trans (iInf_le _ z))
      exact ((le_inf (inf_le_left.trans hVal) inf_le_right).trans bv_imp_elim).trans (seqUnionMember_le f z)
    have hR : Γ ≤ U ⊆ᴮ R := by
      rw [bSet.subset_unfold']
      exact le_iInf fun z => _root_.deduction.mp ((hSub z).trans inf_le_left)
    have hAll : Γ ≤ U ⊆ᴮ bSet.bv_union (bSet.image bSet.omega bound f) := by
      rw [bSet.subset_unfold']
      exact le_iInf fun z => _root_.deduction.mp ((hSub z).trans inf_le_right)
    exact le_inf (bSet.bv_powerset_spec.mp hR) (randomCodedNull_mono hAll hUnion)

theorem randomModel_forces_sigmaIdealGapSentence : (⊤ : RandomAlgebra) ⊩[V RandomAlgebra] sigmaIdealGapSentence := by
  change (⊤ : RandomAlgebra) ≤ ⟦sigmaIdealGapSentence⟧[V RandomAlgebra]
  rw [sigmaIdealGapSentence_realize]
  refine le_iSup_of_le (bSet.check (PSet.card_ex (Cardinal.aleph 1))) (le_iSup_of_le family ?_)
  have hGap := A4FamilyGap.randomModel_familyGap
  exact le_inf (hGap.trans inf_le_left) (le_inf (hGap.trans inf_le_right) randomCodedNullFamily_sigmaIdeal)

end RandomModel

open collapse_algebra

theorem independence_of_sigmaIdealGapSentence : independent ZFC sigmaIdealGapSentence := by
  constructor
  · apply unprovable_of_model_neg (V 𝔹_collapse) bSet_models_ZFC nontrivial_bot_lt_top
    change (⊤ : 𝔹_collapse) ≤ ⟦(bd_not sigmaIdealGapSentence : sentence L_ZFC)⟧[V 𝔹_collapse]
    have hOld := A4FamilyGap.forces_neg_familyGapSentence_of_CH V_𝔹_collapse_models_CH
    change (⊤ : 𝔹_collapse) ≤ ⟦(bd_not familyGapSentence : sentence L_ZFC)⟧[V 𝔹_collapse] at hOld
    rw [boolean_realize_sentence_not,familyGapSentence_realize] at hOld
    rw [boolean_realize_sentence_not,sigmaIdealGapSentence_realize]
    exact hOld.trans (compl_le_compl (iSup_mono fun _ => iSup_mono fun _ => inf_le_inf_left _ inf_le_left))
  · apply unprovable_of_model_neg (V RandomAlgebra) bSet_models_ZFC nontrivial_bot_lt_top
    exact forced_in_not.mpr randomModel_forces_sigmaIdealGapSentence

#print axioms sigmaIdealGapSentence_realize
#print axioms randomCodedNullFamily_sigmaIdeal
#print axioms independence_of_sigmaIdealGapSentence

end A4CodedNull
