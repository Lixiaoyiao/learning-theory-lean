import A4CHDerivationExhaustion
import A4CHNamedHahnEventOps

/-! Test sections of actual model product Borel events.
The proof uses internal generated-sigma minimality and actual named
countable operations, with no Fubini property assumed. -/

open Lattice A4Borel A4CodedNull
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedRelationSection_rel_congr {G : B} {U V : bSet B} (X s : bSet B)
    (h : G ≤ U =ᴮ V) :
    G ≤ namedRelationSection X U s =ᴮ namedRelationSection X V s := by
  apply namedEvent_eq_of_mem
  intro x
  rw [namedRelationSection_mem,namedRelationSection_mem]
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) (inf_le_right.trans inf_le_right)))
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans h)) (inf_le_right.trans inf_le_right)))

theorem namedRelationSection_empty (X s : bSet B) :
    (⊤ : B) ≤ namedRelationSection X (∅ : bSet B) s =ᴮ (∅ : bSet B) := by
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro x
    rw [namedRelationSection_mem]
    exact (bSet.bot_of_mem_empty (inf_le_right.trans inf_le_right)).trans bot_le
  · exact bSet.empty_subset

theorem namedRelationSection_countable_union (X s : bSet B) (E : ℕ → bSet B) :
    (⊤ : B) ≤ namedRelationSection X (namedIndexedUnion E) s =ᴮ
      namedIndexedUnion (fun n => namedRelationSection X (E n) s) := by
  apply namedEvent_eq_of_mem
  intro x
  simp only [namedRelationSection_mem,namedIndexedUnion_mem,top_inf_eq,inf_iSup_eq']

theorem namedRelationSection_mono {G : B} {U V : bSet B} (X s : bSet B) (h : G ≤ U ⊆ᴮ V) :
    G ≤ namedRelationSection X U s ⊆ᴮ namedRelationSection X V s := by
  apply namedEvent_subset_of_mem
  intro x
  rw [namedRelationSection_mem,namedRelationSection_mem]
  exact le_inf (inf_le_right.trans inf_le_left) (bSet.mem_of_mem_subset (inf_le_left.trans h)
    (inf_le_right.trans inf_le_right))

theorem namedRelationSection_disjoint {G : B} {U V : bSet B} (X s : bSet B)
    (h : G ≤ namedDisjointValue U V) :
    G ≤ namedDisjointValue (namedRelationSection X U s) (namedRelationSection X V s) := by
  apply le_iInf
  intro x
  rw [← deduction,namedRelationSection_mem,namedRelationSection_mem]
  exact (le_inf (inf_le_left.trans (h.trans (iInf_le _ (bSet.pair s x))))
    (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
      (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans bv_imp_elim

private def allTestSections (S X τ U : bSet B) : B :=
  ⨅ s : bSet B, (s ∈ᴮ S) ⟹ (namedRelationSection X U s ∈ᴮ τ)

private theorem allTestSections_ext (S X τ : bSet B) : bSet.B_ext (allTestSections S X τ) :=
  bSet.B_ext_iInf (h := fun s => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
    (h₂ := bSet.B_ext_term (fun E => E ∈ᴮ τ) (fun U => namedRelationSection X U s)
      bSet.B_ext_mem_left (fun h => namedRelationSection_rel_congr X s h)))

/-- Joint subsets whose actual test sections all belong to the named
test sigma algebra. -/
def namedMeasurableSectionFamily (S X τ : bSet B) : bSet B :=
  bSet.subset.mk (u := bSet.bv_powerset (bSet.prod S X))
    (fun i => allTestSections S X τ ((bSet.bv_powerset (bSet.prod S X)).func i))

private theorem namedMeasurableSectionFamily_mem (S X τ U : bSet B) :
    (U ∈ᴮ namedMeasurableSectionFamily S X τ) = (U ⊆ᴮ bSet.prod S X) ⊓ allTestSections S X τ U := by
  unfold namedMeasurableSectionFamily
  rw [comprehension_mem_value _ _ (allTestSections_ext S X τ)]
  apply le_antisymm
  · exact le_inf (bSet.bv_powerset_spec.mpr inf_le_left) inf_le_right
  · exact le_inf (bSet.bv_powerset_spec.mp inf_le_left) inf_le_right

theorem namedRelationSection_complement {D : B} {S X U V s : bSet B}
    (hV : D ≤ relativeComplementValue (bSet.prod S X) U V) (hs : D ≤ s ∈ᴮ S) :
    D ≤ namedRelationSection X V s =ᴮ namedRelativeComplement X (namedRelationSection X U s) := by
  apply namedEvent_eq_of_mem
  intro x
  rw [namedRelationSection_mem,namedRelativeComplement_mem,namedRelationSection_mem]
  let K := D ⊓ (x ∈ᴮ X)
  let u := bSet.pair s x ∈ᴮ U
  let v := bSet.pair s x ∈ᴮ V
  have hAt : K ≤ biimp v uᶜ :=
    (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ (bSet.pair s x)))))
      (bSet.prod_mem (inf_le_left.trans hs) inf_le_right)).trans bv_imp_elim
  have hEq : K ⊓ v = K ⊓ uᶜ := le_antisymm
    (le_inf inf_le_left ((le_inf (inf_le_left.trans (hAt.trans biimp_mp)) inf_le_right).trans bv_imp_elim))
    (le_inf inf_le_left ((le_inf (inf_le_left.trans (hAt.trans biimp_mpr)) inf_le_right).trans bv_imp_elim))
  change D ⊓ ((x ∈ᴮ X) ⊓ v) = D ⊓ ((x ∈ᴮ X) ⊓ ((x ∈ᴮ X) ⊓ u)ᶜ)
  rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq,← inf_assoc,← inf_assoc]
  exact hEq

/-- Actual internal countable sigma closure for all events whose
sections are measurable, including mixed names for the counting function. -/
theorem namedMeasurableSectionFamily_sigma {G : B} {S X τ : bSet B}
    (hτ : G ≤ sigmaFamilyValue X τ) :
    G ≤ sigmaFamilyValue (bSet.prod S X) (namedMeasurableSectionFamily S X τ) := by
  let R := namedMeasurableSectionFamily S X τ
  have hZero : G ≤ (∅ : bSet B) ∈ᴮ τ :=
    hτ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  refine le_inf (le_inf (le_inf bSet.subset.mk_subset ?_) ?_) ?_
  · rw [namedMeasurableSectionFamily_mem]
    refine le_inf bSet.empty_subset (le_iInf fun s => ?_)
    rw [← deduction]
    exact bSet.mem_congr (bSet.bv_symm (le_top.trans (namedRelationSection_empty X s))) bSet.bv_refl
      (inf_le_left.trans hZero)
  · apply le_iInf
    intro U
    apply le_iInf
    intro V
    rw [← deduction,namedMeasurableSectionFamily_mem,namedMeasurableSectionFamily_mem]
    let D := G ⊓ (((U ⊆ᴮ bSet.prod S X) ⊓ allTestSections S X τ U) ⊓ relativeComplementValue (bSet.prod S X) U V)
    change D ≤ _
    have hDG : D ≤ G := inf_le_left
    have hV : D ≤ relativeComplementValue (bSet.prod S X) U V := inf_le_right.trans inf_le_right
    refine le_inf (hV.trans inf_le_left) (le_iInf fun s => ?_)
    rw [← deduction]
    have hU : D ⊓ (s ∈ᴮ S) ≤ namedRelationSection X U s ∈ᴮ τ :=
      (le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ s))))) inf_le_right).trans
        bv_imp_elim
    have hEq := namedRelationSection_complement (inf_le_left.trans hV) (inf_le_right : D ⊓ (s ∈ᴮ S) ≤ s ∈ᴮ S)
    exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl
      (namedRelativeComplement_sigma (inf_le_left.trans (hDG.trans hτ)) hU)
  · apply le_iInf
    intro f
    apply le_iInf
    intro U
    rw [← deduction]
    let D := G ⊓ (bSet.is_func' bSet.omega R f ⊓ seqUnionValue R f U)
    change D ≤ U ∈ᴮ R
    have hDG : D ≤ G := inf_le_left
    have hF : D ≤ bSet.is_func' bSet.omega R f := inf_le_right.trans inf_le_left
    have hU : D ≤ seqUnionValue R f U := inf_le_right.trans inf_le_right
    have hAt (n : ℕ) : ∃ E : bSet B, D ≤ (E ∈ᴮ R) ⊓ (bSet.pair (bSet.of_nat n) E ∈ᴮ f) :=
      bSet.exists_convert ((le_inf ((hF.trans inf_le_right).trans (iInf_le _ (bSet.of_nat n)))
        bSet.of_nat_mem_omega).trans bv_imp_elim) (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
    choose E hE using hAt
    have hEq := namedSeqUnion_lookup E hE hF hU
    have hProps (n : ℕ) : D ≤ (E n ⊆ᴮ bSet.prod S X) ⊓ allTestSections S X τ (E n) :=
      ((hE n).trans inf_le_left).trans_eq (namedMeasurableSectionFamily_mem S X τ (E n))
    have hSub : D ≤ namedIndexedUnion E ⊆ᴮ bSet.prod S X := by
      apply namedEvent_subset_of_mem
      intro z
      rw [namedIndexedUnion_mem,inf_iSup_eq']
      exact iSup_le fun n => bSet.mem_of_mem_subset (inf_le_left.trans ((hProps n).trans inf_le_left)) inf_le_right
    rw [namedMeasurableSectionFamily_mem]
    refine le_inf (bSet.bv_rw'' (ϕ := fun V => V ⊆ᴮ bSet.prod S X) (bSet.bv_symm hEq) hSub bSet.B_ext_subset_left)
      (le_iInf fun s => ?_)
    rw [← deduction]
    have hMeas (n : ℕ) : D ⊓ (s ∈ᴮ S) ≤ namedRelationSection X (E n) s ∈ᴮ τ :=
      (le_inf (inf_le_left.trans ((hProps n).trans (inf_le_right.trans (iInf_le _ s)))) inf_le_right).trans bv_imp_elim
    have hUnion := namedIndexedUnion_sigma (fun n => namedRelationSection X (E n) s)
      (inf_le_left.trans (hDG.trans hτ)) hMeas
    have he : D ⊓ (s ∈ᴮ S) ≤ namedRelationSection X U s =ᴮ
        namedIndexedUnion (fun n => namedRelationSection X (E n) s) :=
      bSet.bv_trans (namedRelationSection_rel_congr X s (inf_le_left.trans hEq))
      (le_top.trans (namedRelationSection_countable_union X s E))
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hUnion

private theorem rectangle_measurableSection {G : B} {S X σ τ U V : bSet B}
    (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ)
    (hU : G ≤ U ∈ᴮ σ) (hV : G ≤ V ∈ᴮ τ) :
    G ≤ bSet.prod U V ∈ᴮ namedMeasurableSectionFamily S X τ := by
  rw [namedMeasurableSectionFamily_mem]
  have hUs := sigmaEvent_subset hσ hU
  have hVs := sigmaEvent_subset hτ hV
  refine le_inf ?_ (le_iInf fun s => ?_)
  · apply namedEvent_subset_of_mem
    intro z
    let D := G ⊓ (z ∈ᴮ bSet.prod U V)
    obtain ⟨u,hu,v,hv,he⟩ := bSet.mem_prod_iff₂.mp (show D ≤ z ∈ᴮ bSet.prod U V from inf_le_right)
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (bSet.prod_mem
      (bSet.mem_of_mem_subset (inf_le_left.trans hUs) hu) (bSet.mem_of_mem_subset (inf_le_left.trans hVs) hv))
  rw [← deduction]
  let D := G ⊓ (s ∈ᴮ S)
  let W := namedRelationSection X (bSet.prod U V) s
  have hD : D = (D ⊓ (s ∈ᴮ U)) ⊔ (D ⊓ (s ∈ᴮ U)ᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [show G ⊓ (s ∈ᴮ S) = D from rfl,hD]
  apply sup_le
  · let C := D ⊓ (s ∈ᴮ U)
    have he : C ≤ W =ᴮ V := by
      apply namedEvent_eq_of_mem
      intro x
      rw [namedRelationSection_mem]
      apply le_antisymm
      · exact le_inf inf_le_left (bSet.mem_right_of_prod_mem (inf_le_right.trans inf_le_right))
      · exact le_inf inf_le_left (le_inf
          (bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hVs))) inf_le_right)
          (bSet.prod_mem (inf_le_left.trans inf_le_right) inf_le_right))
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (inf_le_left.trans (inf_le_left.trans hV))
  · let C := D ⊓ (s ∈ᴮ U)ᶜ
    have he : C ≤ W =ᴮ (∅ : bSet B) := by
      apply bSet.subset_ext ?_ bSet.empty_subset
      apply namedEvent_subset_of_mem
      intro x
      rw [namedRelationSection_mem]
      exact ((le_inf (bSet.mem_left_of_prod_mem (inf_le_right.trans inf_le_right))
        (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le).trans bot_le
    have hZero := hτ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (inf_le_left.trans (inf_le_left.trans hZero))

/-- The actual rectangle names with both factors in the given marginal
sigma algebras. -/
def namedRectangleGenerators (S X σ τ : bSet B) : bSet B :=
  bSet.subset.mk (u := bSet.bv_powerset (bSet.prod S X)) (fun k =>
    ⨆ U : bSet B, ⨆ V : bSet B, ((U ∈ᴮ σ) ⊓ (V ∈ᴮ τ)) ⊓
      ((bSet.bv_powerset (bSet.prod S X)).func k =ᴮ bSet.prod U V))

theorem namedRectangleGenerators_mem (S X σ τ E : bSet B) :
    (E ∈ᴮ namedRectangleGenerators S X σ τ) = (E ∈ᴮ bSet.bv_powerset (bSet.prod S X)) ⊓
      ⨆ U : bSet B, ⨆ V : bSet B, ((U ∈ᴮ σ) ⊓ (V ∈ᴮ τ)) ⊓ (E =ᴮ bSet.prod U V) := by
  unfold namedRectangleGenerators
  exact comprehension_mem_value _ _ (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left))) E

/-- Each measurable rectangle is in the actual generated product sigma
algebra. -/
theorem namedProductBorel_rectangle_measurable {G : B} {S X σ τ U V : bSet B}
    (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ)
    (hU : G ≤ U ∈ᴮ σ) (hV : G ≤ V ∈ᴮ τ) :
    G ≤ bSet.prod U V ∈ᴮ generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ) := by
  have hGen : G ≤ namedRectangleGenerators S X σ τ ⊆ᴮ bSet.bv_powerset (bSet.prod S X) := bSet.subset.mk_subset
  apply bSet.mem_of_mem_subset (generatedBorelName_contains hGen)
  rw [namedRectangleGenerators_mem]
  have h := rectangle_measurableSection hσ hτ hU hV
  rw [namedMeasurableSectionFamily_mem] at h
  exact le_inf (bSet.bv_powerset_spec.mp (h.trans inf_le_left))
    (le_iSup_of_le U (le_iSup_of_le V (le_inf (le_inf hU hV) bSet.bv_refl)))

/-- Every internally product-Borel event has genuine measurable test
sections at all valid named training records. -/
theorem namedProductBorel_testSection_measurable {G : B} {S X σ τ E s : bSet B}
    (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ)
    (hE : G ≤ E ∈ᴮ generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ))
    (hs : G ≤ s ∈ᴮ S) :
    G ≤ namedRelationSection X E s ∈ᴮ τ := by
  let R := namedMeasurableSectionFamily S X τ
  have hGen : G ≤ namedRectangleGenerators S X σ τ ⊆ᴮ R := by
    apply namedEvent_subset_of_mem
    intro U
    rw [namedRectangleGenerators_mem,inf_iSup_eq',inf_iSup_eq']
    apply iSup_le
    intro A
    rw [inf_iSup_eq',inf_iSup_eq']
    apply iSup_le
    intro C
    let D := G ⊓ ((U ∈ᴮ bSet.bv_powerset (bSet.prod S X)) ⊓
      (((A ∈ᴮ σ) ⊓ (C ∈ᴮ τ)) ⊓ (U =ᴮ bSet.prod A C)))
    change D ≤ U ∈ᴮ R
    have h := rectangle_measurableSection (inf_le_left.trans hσ) (inf_le_left.trans hτ)
      (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)) : D ≤ A ∈ᴮ σ)
      (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)) : D ≤ C ∈ᴮ τ)
    exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans (inf_le_right.trans inf_le_right))) bSet.bv_refl h
  have hAll := bSet.mem_of_mem_subset (generatedBorelName_minimal hGen (namedMeasurableSectionFamily_sigma hτ)) hE
  rw [namedMeasurableSectionFamily_mem] at hAll
  exact (le_inf (hAll.trans (inf_le_right.trans (iInf_le _ s))) hs).trans bv_imp_elim

#print axioms namedMeasurableSectionFamily_sigma
#print axioms namedProductBorel_rectangle_measurable
#print axioms namedProductBorel_testSection_measurable
end A4CH

