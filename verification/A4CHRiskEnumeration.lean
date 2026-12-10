import A4CHBorelCardinality
import A4SectionRiskCuts

/-! Every internal subfamily of binary-labelled Borel concepts has an
omega-one enumeration in the collapse model. Reindex the actual
admissibility and both first-order risk cuts along this enumeration. -/

open Fol Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem ctxInf {Γ a b c d : B} (h₁ : Γ ⊓ a = Γ ⊓ b) (h₂ : Γ ⊓ c = Γ ⊓ d) :
    Γ ⊓ (a ⊓ c) = Γ ⊓ (b ⊓ d) := by
  calc
    Γ ⊓ (a ⊓ c) = (Γ ⊓ a) ⊓ c := (inf_assoc _ _ _).symm
    _ = (Γ ⊓ b) ⊓ c := congrArg (· ⊓ c) h₁
    _ = (Γ ⊓ c) ⊓ b := inf_right_comm _ _ _
    _ = (Γ ⊓ d) ⊓ b := congrArg (· ⊓ b) h₂
    _ = Γ ⊓ (b ⊓ d) := by rw [inf_assoc,inf_comm d b]

private theorem ctxSup {Γ a b c d : B} (h₁ : Γ ⊓ a = Γ ⊓ b) (h₂ : Γ ⊓ c = Γ ⊓ d) :
    Γ ⊓ (a ⊔ c) = Γ ⊓ (b ⊔ d) := by
  simp only [inf_sup_left,h₁,h₂]

private theorem ctxNot {Γ a b : B} (h : Γ ⊓ a = Γ ⊓ b) : Γ ⊓ aᶜ = Γ ⊓ bᶜ := by
  have he (c : B) : Γ ⊓ (Γ ⊓ c)ᶜ = Γ ⊓ cᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← he a,← he b,h]

private theorem ctxImp {Γ a b c d : B} (h₁ : Γ ⊓ a = Γ ⊓ b) (h₂ : Γ ⊓ c = Γ ⊓ d) :
    Γ ⊓ (a ⟹ c) = Γ ⊓ (b ⟹ d) :=
  ctxSup (ctxNot h₁) h₂

private theorem ctxISup {ι : Type*} {Γ : B} {F G : ι → B} (h : ∀ i, Γ ⊓ F i = Γ ⊓ G i) :
    Γ ⊓ (⨆ i, F i) = Γ ⊓ (⨆ i, G i) := by
  simp only [inf_iSup_eq',h]

private theorem ctxIInf {ι : Type*} {Γ : B} {F G : ι → B} (h : ∀ i, Γ ⊓ F i = Γ ⊓ G i) :
    Γ ⊓ (⨅ i, F i) = Γ ⊓ (⨅ i, G i) := by
  have step {F G : ι → B} (h' : ∀ i, Γ ⊓ F i ≤ Γ ⊓ G i) :
      Γ ⊓ (⨅ i, F i) ≤ Γ ⊓ (⨅ i, G i) :=
    le_inf inf_le_left (le_iInf fun i => (inf_le_inf_left Γ (iInf_le F i)).trans ((h' i).trans inf_le_right))
  exact le_antisymm (step fun i => (h i).le) (step fun i => (h i).ge)

def forallAlong (U f : bSet B) (P : bSet B → B) : B :=
  ⨅ i : bSet B, (i ∈ᴮ U) ⟹ ⨅ t : bSet B, (bSet.pair i t ∈ᴮ f) ⟹ P t

def existsAlong (U f : bSet B) (P : bSet B → B) : B :=
  ⨆ i : bSet B, (i ∈ᴮ U) ⊓ ⨆ t : bSet B, (bSet.pair i t ∈ᴮ f) ⊓ P t

theorem exists_along_named_surjection {Γ : B} {U H f : bSet B} (P : bSet B → B)
    (hf : Γ ≤ bSet.is_surj_onto U H f) :
    Γ ⊓ (⨆ t : bSet B, (t ∈ᴮ H) ⊓ P t) = Γ ⊓ existsAlong U f P := by
  have he := ctxNot (forall_along_named_surjection (fun t => (P t)ᶜ) hf)
  simpa only [existsAlong,compl_iInf,imp,compl_sup,compl_compl] using he

def admissibleAlong (d : ModelRiskCutNames B) (U f rule : bSet B) : B :=
  ruleGraphValue rule d.training d.testing d.obsCarrier d.labelCarrier ⊓
    forallAlong U f (fun t =>
      sectionAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
        d.training d.testing d.trainNull d.testComplete ⊓
      probabilityAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
        d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess)

theorem admissible_along_named_surjection {Γ : B} (d : ModelRiskCutNames B) {U f : bSet B}
    (hf : Γ ≤ bSet.is_surj_onto U d.targets f) (rule : bSet B) :
    Γ ⊓ d.admissible rule = Γ ⊓ admissibleAlong d U f rule := by
  unfold ModelRiskCutNames.admissible admissibleRuleValue admissibleAlong
  exact ctxInf rfl (forall_along_named_surjection _ hf)

def riskUpperAlong (d : ModelRiskCutNames B) (U f threshold : bSet B) : B :=
  ⨆ q : bSet B, (q ∈ᴮ d.rationals) ⊓ ((bSet.pair q threshold ∈ᴮ d.ratLess) ⊓
    ⨆ rule : bSet B, admissibleAlong d U f rule ⊓ forallAlong U f (fun t =>
      ⨅ mesh : bSet B, (mesh ∈ᴮ bSet.omega) ⟹ ((mesh =ᴮ d.natZero)ᶜ ⟹ (d.below rule t mesh q)ᶜ)))

def riskLowerAlong (d : ModelRiskCutNames B) (U f threshold : bSet B) : B :=
  ⨆ q : bSet B, (q ∈ᴮ d.rationals) ⊓ ((bSet.pair threshold q ∈ᴮ d.ratLess) ⊓
    (⨅ rule : bSet B, admissibleAlong d U f rule ⟹ existsAlong U f (fun t =>
      ⨆ mesh : bSet B, (mesh ∈ᴮ bSet.omega) ⊓ (((mesh =ᴮ d.natZero)ᶜ) ⊓ d.below rule t mesh q))))

theorem riskUpper_along_named_surjection {Γ : B} (d : ModelRiskCutNames B) {U f : bSet B}
    (hf : Γ ≤ bSet.is_surj_onto U d.targets f) (threshold : bSet B) :
    Γ ⊓ riskUpperValue d threshold = Γ ⊓ riskUpperAlong d U f threshold := by
  unfold riskUpperValue riskUpperAlong
  apply ctxISup
  intro q
  apply ctxInf rfl
  apply ctxInf rfl
  apply ctxISup
  intro rule
  exact ctxInf (admissible_along_named_surjection d hf rule) (forall_along_named_surjection _ hf)

theorem riskLower_along_named_surjection {Γ : B} (d : ModelRiskCutNames B) {U f : bSet B}
    (hf : Γ ≤ bSet.is_surj_onto U d.targets f) (threshold : bSet B) :
    Γ ⊓ riskLowerValue d threshold = Γ ⊓ riskLowerAlong d U f threshold := by
  unfold riskLowerValue riskLowerAlong
  apply ctxISup
  intro q
  apply ctxInf rfl
  apply ctxInf rfl
  apply ctxIInf
  intro rule
  exact ctxImp (admissible_along_named_surjection d hf rule) (exists_along_named_surjection _ hf)

open collapse_algebra in
/-- Every nonempty internal subclass of measurable concepts has an
enumeration, even when the Boolean model has new sets in the subclass. -/
theorem collapse_enumerates_countablyGeneratedBorelSubfamily {Γ : 𝔹_collapse}
    {X generators targets : bSet 𝔹_collapse} (hFunc : Γ ≤ bSet.is_func generators)
    (hSub : Γ ≤ targets ⊆ᴮ namedBorelConcepts X binaryReals
      (bSet.image bSet.omega (bSet.bv_powerset X) generators) namedCoordinateGenerators)
    (hNonempty : Γ ≤ bSet.exists_mem targets) :
    Γ ≤ bSet.surjects_onto omegaOne targets :=
  collapse_enumerates_real_coded_family
    (bSet.injects_into_trans (bSet.injects_into_of_subset hSub)
      (namedBorelConcepts_injects_reals (imageGeneratedBorel_injects_reals hFunc))) hNonempty

private theorem exists_named_surjection {Γ : B} {U H : bSet B}
    (h : Γ ≤ bSet.surjects_onto U H) : ∃ f : bSet B, Γ ≤ bSet.is_surj_onto U H f := by
  have he : bSet.B_ext (fun f => bSet.is_function U H f ⊓ bSet.is_surj U H f) :=
    bSet.B_ext_inf bSet.B_ext_is_function_right (bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_iSup (h := fun _ =>
        bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right))))
  obtain ⟨f,hf⟩ := bSet.exists_convert (bSet.exists_surjection_of_surjects_onto h) he
  exact ⟨f,le_inf (hf.trans (inf_le_left.trans inf_le_left)) (hf.trans inf_le_right)⟩

open collapse_algebra in
/-- The very same internal enumeration of an arbitrary nonempty measurable
subclass reindexes both realized risk-cut formulas at every threshold.
This also reindexes all target tests inside the admissibility condition. -/
theorem collapse_reindexes_countablyGeneratedRiskCuts {Γ : 𝔹_collapse}
    {X generators : bSet 𝔹_collapse} (d : ModelRiskCutNames 𝔹_collapse)
    (hFunc : Γ ≤ bSet.is_func generators)
    (hSub : Γ ≤ d.targets ⊆ᴮ namedBorelConcepts X binaryReals
      (bSet.image bSet.omega (bSet.bv_powerset X) generators) namedCoordinateGenerators)
    (hNonempty : Γ ≤ bSet.exists_mem d.targets) :
    ∃ f : bSet 𝔹_collapse, Γ ≤ bSet.is_surj_onto omegaOne d.targets f ∧
      (∀ threshold : bSet 𝔹_collapse,
        Γ ⊓ boolean_realize_bounded_formula (S := V 𝔹_collapse) (d.arguments threshold) riskUpperFormula DVec.nil =
          Γ ⊓ riskUpperAlong d omegaOne f threshold) ∧
      (∀ threshold : bSet 𝔹_collapse,
        Γ ⊓ boolean_realize_bounded_formula (S := V 𝔹_collapse) (d.arguments threshold) riskLowerFormula DVec.nil =
          Γ ⊓ riskLowerAlong d omegaOne f threshold) := by
  obtain ⟨f,hf⟩ := exists_named_surjection (collapse_enumerates_countablyGeneratedBorelSubfamily hFunc hSub hNonempty)
  refine ⟨f,hf,fun threshold => ?_,fun threshold => ?_⟩
  · rw [riskUpperFormula_realize,riskUpper_along_named_surjection d hf threshold]
  · rw [riskLowerFormula_realize,riskLower_along_named_surjection d hf threshold]

#print axioms collapse_enumerates_countablyGeneratedBorelSubfamily
#print axioms collapse_reindexes_countablyGeneratedRiskCuts

end A4CH

