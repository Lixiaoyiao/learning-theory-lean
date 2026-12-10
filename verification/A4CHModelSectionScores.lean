import A4CHNamedSectionScore

/-! Extract the measured scores consumed by the literal mesh theorem
from the actual learner admissibility and high-score sublevel formulas. -/

open A4Borel A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The section and probability clauses of the literal admissibility
formula supply one exceptional training set and a genuine score. -/
theorem exists_namedLearnerScore_of_admissibility {Γ : B} (d : ModelRiskCutNames B)
    (rule t : bSet B) {testNull : bSet B}
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (hSigma : Γ ≤ sigmaFamilyValue d.training d.trainComplete)
    (hNulls : Γ ≤ d.trainNull ⊆ᴮ d.trainComplete)
    (hReal : d.reals = roundedCutCarrier B) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hFun : Γ ≤ bSet.is_func d.testMeasure)
    (hRat : ∀ q : ℚ, Γ ≤ rationalTag q ∈ᴮ d.rationals)
    (hSection : Γ ≤ sectionAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      d.training d.testing d.trainNull d.testComplete)
    (hProbability : Γ ≤ probabilityAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess) :
    ∃ N : bSet B, (Γ ≤ N ∈ᴮ d.trainNull) ∧
      ∃ f : NamedUnitTrainingScore Γ d.training d.trainComplete,
        ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤
          bSet.pair (namedModelSuccessSection d rule t s) (f.value s) ∈ᴮ d.testMeasure := by
  let E := namedModelSuccessSection d rule t
  have hS : Γ ≤ ⨆ N : bSet B, (N ∈ᴮ d.trainNull) ⊓ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹
      ((s ∈ᴮ N)ᶜ ⟹ (E s ∈ᴮ d.testComplete)) := by
    refine hSection.trans (iSup_le fun N => le_iSup_of_le N (le_inf inf_le_left ?_))
    apply le_iInf
    intro s
    rw [← deduction,← deduction]
    let S (s : bSet B) := ⨆ P : bSet B, (P ∈ᴮ d.testComplete) ⊓
      successSectionValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing P
    let A := (N ∈ᴮ d.trainNull) ⊓ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ ((s ∈ᴮ N)ᶜ ⟹ S s)
    let D := (A ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ
    change D ≤ E s ∈ᴮ d.testComplete
    have hImp : D ≤ (s ∈ᴮ d.training) ⟹ ((s ∈ᴮ N)ᶜ ⟹ S s) :=
      inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ s)))
    have h : D ≤ (s ∈ᴮ N)ᶜ ⟹ S s := (le_inf hImp (inf_le_left.trans inf_le_right)).trans bv_imp_elim
    have hEx : D ≤ S s := (le_inf h inf_le_right).trans bv_imp_elim
    refine hEx.trans (iSup_le fun P => ?_)
    rw [modelSuccessSection_formula]
    exact bSet.mem_congr inf_le_right bSet.bv_refl inf_le_left
  obtain ⟨N,hN⟩ := bSet.exists_convert hS (bSet.B_ext_inf bSet.B_ext_mem_left
    (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ :=
      bSet.B_ext_imp (h₁ := bSet.B_ext_neg (h := bSet.B_ext_mem_right)) (h₂ := bSet.B_ext_const)))))
  have hN' := hN.trans inf_le_left
  have hMeas (s : bSet B) : (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤ E s ∈ᴮ d.testComplete := by
    have hs := (hN.trans (inf_le_right.trans (iInf_le _ s)))
    rwa [← deduction,← deduction] at hs
  have hBelow (q : ℚ) : Γ ≤ ⨆ V : bSet B, (V ∈ᴮ d.trainComplete) ⊓
      ⨅ s : bSet B, biimp (s ∈ᴮ V) ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d (rationalTag q) (E s)) := by
    have h := (le_inf (hProbability.trans (iInf_le _ (rationalTag q))) (hRat q)).trans bv_imp_elim
    simpa only [namedMeasuredEventBelow,modelSuccessProbability_lookup,E] using h
  exact ⟨N,hN',exists_namedSectionScore d E N ν hSigma (bSet.mem_of_mem_subset hNulls hN')
    hReal hLess hFun hMeas hBelow⟩

/-- On a measurable high-score event every test-section probability is
read on the whole training carrier. -/
theorem exists_namedHighScore_of_sublevels {Γ : B} (d : ModelRiskCutNames B)
    (H : bSet B) {testNull : bSet B}
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (hSigma : Γ ≤ sigmaFamilyValue d.training d.trainComplete)
    (hReal : d.reals = roundedCutCarrier B) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hFun : Γ ≤ bSet.is_func d.testMeasure)
    (hRat : ∀ q : ℚ, Γ ≤ rationalTag q ∈ᴮ d.rationals)
    (hSection : ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ namedRelationSection d.testing H s ∈ᴮ d.testComplete)
    (hSublevels : Γ ≤ namedProxyProbabilitySublevels d H) :
    ∃ f : NamedUnitTrainingScore Γ d.training d.trainComplete,
      ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤
        bSet.pair (namedRelationSection d.testing H s) (f.value s) ∈ᴮ d.testMeasure := by
  let E := namedRelationSection d.testing H
  have hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ d.trainComplete :=
    hSigma.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hBelow (q : ℚ) : Γ ≤ ⨆ V : bSet B, (V ∈ᴮ d.trainComplete) ⊓
      ⨅ s : bSet B, biimp (s ∈ᴮ V) ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d (rationalTag q) (E s)) :=
    (le_inf (hSublevels.trans (iInf_le _ (rationalTag q))) (hRat q)).trans bv_imp_elim
  obtain ⟨f,hf⟩ := exists_namedSectionScore d E ∅ ν hSigma hEmpty hReal hLess hFun
    (fun s => inf_le_left.trans (hSection s)) hBelow
  refine ⟨f,fun s => ?_⟩
  have hNo : (s ∈ᴮ (∅ : bSet B)) = ⊥ := bot_unique (bSet.bot_of_mem_empty le_rfl)
  simpa only [hNo,compl_bot,inf_top_eq,E] using hf s

#print axioms exists_namedLearnerScore_of_admissibility
#print axioms exists_namedHighScore_of_sublevels

end A4CH
