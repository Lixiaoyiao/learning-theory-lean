import A4NamedProbabilitySections
import A4CircleRationalSections

/-! Natural tags and actual named point representations for the marked circle. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4Probability
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def tagEvent {I : Type} (f : Sample I → ℕ) (hf : Measurable f) (n : ℕ) : Algebra I :=
  ofSet {ω | f ω = n} (hf (measurableSet_singleton n))

/-- An actual name for the natural value of a measurable function. -/
def tagName {I : Type} (f : Sample I → ℕ) (hf : Measurable f) : Name I :=
  bSet.mixture (tagEvent f hf) bSet.of_nat

private theorem tagEvent_le_eq {I : Type} (f : Sample I → ℕ) (hf : Measurable f) (n : ℕ) :
    tagEvent f hf n ≤ (tagName f hf =ᴮ bSet.of_nat n) := by
  apply bSet.mixing_lemma'
  intro j k
  by_cases h : j = k
  · subst k
    exact le_top.trans bSet.bv_refl
  · have he : ({ω : Sample I | f ω = j} : Set (Sample I)) ∩ {ω | f ω = k} = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ hx => h (hx.1.symm.trans hx.2))
    have hJ : MeasurableSet {ω : Sample I | f ω = j} := hf (measurableSet_singleton j)
    have hK : MeasurableSet {ω : Sample I | f ω = k} := hf (measurableSet_singleton k)
    change (ofSet {ω : Sample I | f ω = j} hJ : Algebra I) ⊓ ofSet {ω | f ω = k} hK ≤ _
    rw [← ofSet_inter hJ hK]
    exact ((ofSet_congr he _ MeasurableSet.empty).trans ofSet_empty).le.trans bot_le

private theorem iSup_tagEvent {I : Type} (f : Sample I → ℕ) (hf : Measurable f) :
    (⨆ n, tagEvent f hf n) = ⊤ := by
  have h : (⋃ n : ℕ, {ω : Sample I | f ω = n}) = univ :=
    eq_univ_of_forall (fun ω => mem_iUnion.mpr ⟨f ω,rfl⟩)
  unfold tagEvent
  rw [← ofSet_iUnion]
  exact (ofSet_congr h _ MeasurableSet.univ).trans ofSet_univ

/-- Equality with a checked natural has exactly the truth value of the
corresponding native measurable fiber. -/
theorem tagName_eq_checked_nat {I : Type} (f : Sample I → ℕ) (hf : Measurable f) (n : ℕ) :
    (tagName f hf =ᴮ bSet.of_nat n) = ofSet {ω | f ω = n} (hf (measurableSet_singleton n)) := by
  let v := (tagName f hf =ᴮ bSet.of_nat n)
  change v = tagEvent f hf n
  apply le_antisymm _ (tagEvent_le_eq f hf n)
  change v ≤ tagEvent f hf n
  rw [← top_inf_eq v,← iSup_tagEvent f hf,iSup_inf_eq]
  apply iSup_le
  intro j
  by_cases h : j = n
  · subst j
    exact inf_le_left
  · have hEq : tagEvent f hf j ⊓ v ≤ (bSet.of_nat j : Name I) =ᴮ bSet.of_nat n :=
      bSet.bv_trans (bSet.bv_symm (inf_le_left.trans (tagEvent_le_eq f hf j))) inf_le_right
    rw [bSet.of_nat_inj' h] at hEq
    exact hEq.trans bot_le

/-- Equality of natural-valued readings on a Boolean condition gives equality
of their tag names on that condition. -/
theorem tagName_eq_of_ae_on {I : Type} (f g : Sample I → ℕ) (hf : Measurable f) (hg : Measurable g)
    {A : Set (Sample I)} (hA : MeasurableSet A)
    (hAgree : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → f ω = g ω) :
    (ofSet A hA : Algebra I) ≤ (tagName f hf =ᴮ tagName g hg) := by
  let Γ : Algebra I := ofSet A hA
  change Γ ≤ _
  calc
    Γ = Γ ⊓ (⨆ n, tagEvent f hf n) := by rw [iSup_tagEvent,inf_top_eq]
    _ = ⨆ n, Γ ⊓ tagEvent f hf n := inf_iSup_eq'
    _ ≤ _ := by
      apply iSup_le
      intro n
      have hv : Γ ⊓ tagEvent f hf n ≤ tagEvent g hg n := by
        have hF : MeasurableSet {ω : Sample I | f ω = n} := hf (measurableSet_singleton n)
        have hG : MeasurableSet {ω : Sample I | g ω = n} := hg (measurableSet_singleton n)
        change (ofSet A hA : Algebra I) ⊓ ofSet {ω | f ω = n} hF ≤ ofSet {ω | g ω = n} hG
        rw [← ofSet_inter hA hF]
        apply (ofSet_le_iff _ _).mpr
        filter_upwards [hAgree] with ω hω hx
        exact (hω hx.1).symm.trans hx.2
      exact bSet.bv_trans (inf_le_right.trans (tagEvent_le_eq f hf n))
        (bSet.bv_symm (hv.trans (tagEvent_le_eq g hg n)))

theorem tagName_const {I : Type} (n : ℕ) :
    (⊤ : Algebra I) ≤ tagName (fun _ : Sample I => n) measurable_const =ᴮ bSet.of_nat n := by
  have he : ({ω : Sample I | (fun _ : Sample I => n) ω = n} : Set (Sample I)) = univ := by simp
  have ht : tagEvent (fun _ : Sample I => n) measurable_const n = (⊤ : Algebra I) :=
    (ofSet_congr he _ MeasurableSet.univ).trans ofSet_univ
  exact ht.ge.trans (tagEvent_le_eq _ _ _)

theorem tagName_mem_of_range {I : Type} {k : ℕ} (f : Sample I → ℕ) (hf : Measurable f)
    (hRange : ∀ ω, f ω < k) :
    (⊤ : Algebra I) ≤ tagName f hf ∈ᴮ bSet.check'' (fun i : Fin k => bSet.of_nat i.val) := by
  let C : Name I := bSet.check'' (fun i : Fin k => bSet.of_nat i.val)
  change (⊤ : Algebra I) ≤ tagName f hf ∈ᴮ C
  refine (iSup_tagEvent f hf).ge.trans (iSup_le fun n => ?_)
  by_cases hn : n < k
  · have ht : (⊤ : Algebra I) ≤ bSet.of_nat n ∈ᴮ C :=
      bSet.mem_mk' C (⟨n,hn⟩ : Fin k)
    exact bSet.bv_rw' (H := tagEvent_le_eq f hf n) (ϕ := fun x => x ∈ᴮ C)
      (h_congr := bSet.B_ext_mem_left) (H_new := le_top.trans ht)
  · have he : ({ω : Sample I | f ω = n} : Set (Sample I)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun ω hω => hn (hω ▸ hRange ω))
    exact ((ofSet_congr he _ MeasurableSet.empty).trans ofSet_empty).le.trans bot_le

private theorem measurable_inputTag {I : Type} {f : Sample I → Input} (hf : Measurable f) :
    Measurable fun ω => (f ω).1.val :=
  (measurable_of_countable Fin.val).comp (measurable_fst.comp hf)

private theorem measurable_inputOrdinary {I : Type} {f : Sample I → Input} (hf : Measurable f) :
    Measurable fun ω => realRepresentative (f ω).2 :=
  realRepresentative_embedding.measurable.comp (measurable_snd.comp hf)

/-- A point in the marked-circle input space is an internal pair of its
checked tag and the Dedekind cut of its `(0,1]` circle representative. -/
def namedMarkedCircleInput {I : Type} (f : Sample I → Input) (hf : Measurable f) : Name I :=
  bSet.pair (tagName (fun ω => (f ω).1.val) (measurable_inputTag hf))
    (measurableRationalCutName (fun ω => realRepresentative (f ω).2) (measurable_inputOrdinary hf))

theorem namedMarkedCircleInput_eq_of_ae_on {I : Type} (f g : Sample I → Input) (hf : Measurable f) (hg : Measurable g)
    {A : Set (Sample I)} (hA : MeasurableSet A)
    (hAgree : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → f ω = g ω) :
    (ofSet A hA : Algebra I) ≤ (namedMarkedCircleInput f hf =ᴮ namedMarkedCircleInput g hg) :=
  bSet.pair_congr (tagName_eq_of_ae_on _ _ (measurable_inputTag hf) (measurable_inputTag hg) hA
    (hAgree.mono (fun _ h hx => congrArg (fun x : Input => x.1.val) (h hx))))
    (measuredCut_eq_of_ae_on _ _ (measurable_inputOrdinary hf) (measurable_inputOrdinary hg) hA
      (hAgree.mono (fun _ h hx => congrArg (fun x : Input => realRepresentative x.2) (h hx))))

/-- Every member of the internal binary carrier has an exact measurable
binary representation on the condition of membership. -/
theorem binaryName_measurable_representation {I : Type} {Γ : Algebra I} (z : Name I)
    (hz : Γ ≤ z ∈ᴮ binaryCarrier I) :
    ∃ f : Sample I → Stream, ∃ hf : Measurable f, Γ ≤ z =ᴮ measurableBinaryName f hf := by
  obtain ⟨f,hf,h⟩ := exists_reading_of_name z
  let w := measurableBinaryName f hf
  have hRead (n : ℕ) : (bSet.of_nat n ∈ᴮ z) = (bSet.of_nat n ∈ᴮ w) :=
    (h n).symm.trans (measurableBinaryName_reads f hf n)
  have hx : Γ ≤ z ⊆ᴮ bSet.omega := bSet.bv_powerset_spec.mpr hz
  have hw : (⊤ : Algebra I) ≤ w ⊆ᴮ bSet.omega := bSet.check_set_of_indicator_subset
  have subset_iffOnOmega {x y : Name I} (hSub : Γ ≤ x ⊆ᴮ bSet.omega)
      (hAt : ∀ n : ℕ, (bSet.of_nat n ∈ᴮ x) ≤ (bSet.of_nat n ∈ᴮ y)) : Γ ≤ x ⊆ᴮ y := by
    let P (a : Name I) := (a ∈ᴮ x) ⟹ (a ∈ᴮ y)
    have hExt : bSet.B_ext P := bSet.B_ext_imp (h₁ := bSet.B_ext_mem_left) (h₂ := bSet.B_ext_mem_left)
    have hAll : (⊤ : Algebra I) ≤ ⨅ a : Name I, (a ∈ᴮ bSet.omega) ⟹ P a := by
      refine LE.le.trans_eq ?_ (bSet.bounded_forall (v := bSet.omega) (h_congr := hExt))
      apply le_iInf
      intro n
      simp only [bSet.omega_bval,bSet.omega_func,top_imp]
      rw [← deduction,top_inf_eq]
      exact hAt n.down
    rw [bSet.subset_unfold']
    apply le_iInf
    intro a
    rw [← deduction]
    have hΩ : Γ ⊓ (a ∈ᴮ x) ≤ a ∈ᴮ bSet.omega := bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
    have hP := (le_inf (le_top.trans (hAll.trans (iInf_le _ a))) hΩ).trans bv_imp_elim
    exact (le_inf hP inf_le_right).trans bv_imp_elim
  refine ⟨f,hf,(le_inf (subset_iffOnOmega hx (fun n => (hRead n).le))
    (subset_iffOnOmega (le_top.trans hw) (fun n => (hRead n).ge))).trans (bSet.eq_of_subset_subset _ _)⟩

#print axioms tagName_eq_of_ae_on
#print axioms namedMarkedCircleInput_eq_of_ae_on
#print axioms binaryName_measurable_representation

end A4MarkedCircle
