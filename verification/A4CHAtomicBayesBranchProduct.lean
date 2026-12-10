import A4CHAtomicBayesBranch
import A4CHAtomicNamedReadingsOn

/-! The exact Bayes pair-compatibility hypothesis of the local selector
is derived on every atomic key from the named rectangle law. -/

open Lattice A4Borel A4CodedNull A4SectionRisk A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedAtomicBayesConflict_at_all_atoms_of_pairBorel {Γ : B} (d : ModelRiskCutNames B)
    {σ graph nulls testNull : bSet B} {a0 : ℚ} {t : OmegaScoreIndex B → bSet B}
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (ρ : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing) σ graph nulls)
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a0)
    (hLab : Γ ≤ bSet.is_func d.labelGraph)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete μ.mass ν.mass ρ.mass)
    (hSingleton : ∀ s : bSet B, Γ ⊓ (s ∈ᴮ d.training) ≤ ({s} : bSet B) ∈ᴮ d.trainComplete)
    (hPair : ∀ i j, Γ ≤ namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph t i j ∈ᴮ σ)
    (hIdeal : Γ ≤ sigmaIdealClosureValue testNull)
    (hFibre : ∀ E : bSet B, Γ ≤ E ∈ᴮ σ →
      ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ namedRelationSection d.testing E s ∈ᴮ d.testComplete)
    (hMeasRect : ∀ U V : bSet B, (Γ ⊓ (U ∈ᴮ d.trainComplete)) ⊓ (V ∈ᴮ d.testComplete) ≤ bSet.prod U V ∈ᴮ σ) :
    let At := namedTrainingPointAtoms d.training d.trainNull
    ∀ s a (i j : OmegaScoreIndex B), (Γ ⊓ (s ∈ᴮ At)) ⊓ (a ∈ᴮ d.obsCarrier) ≤
      namedRelationSection d.testing (namedAtomicCompatibilityError d.testing omegaOne
        (namedAtomicBayesHighGraph d t (fun i => (P.score.layers i).support) s a)
        (namedAtomicFibreLabelGraph d t s) ((omegaOne : bSet B).func i))
        ((omegaOne : bSet B).func j) ∈ᴮ testNull := by
  dsimp only
  intro s a i j
  let At := namedTrainingPointAtoms d.training d.trainNull
  let D := (Γ ⊓ (s ∈ᴮ At)) ⊓ (a ∈ᴮ d.obsCarrier)
  let E := namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph t i j
  let F := namedRelationSection d.testing E s
  have hD : D ≤ Γ := inf_le_left.trans inf_le_left
  have hAt : D ≤ (s ∈ᴮ d.training) ⊓ (({s} : bSet B) ∈ᴮ d.trainNull)ᶜ :=
    (show D ≤ s ∈ᴮ At from inf_le_left.trans inf_le_right).trans_eq (namedTrainingPointAtoms_mem ..)
  have hEt : Γ ≤ E ∈ᴮ nulls := P.pairNull i j
  have hE : Γ ≤ E ∈ᴮ σ := hPair i j
  have hS : D ≤ s ∈ᴮ d.training := hAt.trans inf_le_left
  have hF : D ≤ F ∈ᴮ d.testComplete := (le_inf hD hS).trans (hFibre E hE s)
  have hU : D ≤ ({s} : bSet B) ∈ᴮ d.trainComplete := (le_inf hD hS).trans (hSingleton s)
  have hF0 : D ≤ F ∈ᴮ testNull :=
    namedJointNull_testFibre_null_at_atom (μ.restrict hD) (ν.restrict hD) (ρ.restrict hD) (hRect.restrict hD)
      s E hU (hAt.trans inf_le_right) (hD.trans hE) (hD.trans hEt) hF
      ((le_inf (le_inf hD hU) hF).trans (hMeasRect _ _))
  have hSub := namedAtomicBayesConflict_fibre_subset d P s a i j hS (hD.trans hLab)
  exact (le_inf (((hD.trans (hIdeal.trans inf_le_left)).trans (iInf_le _ F)).trans (iInf_le _ _))
    (le_inf hF0 hSub)).trans bv_imp_elim

theorem namedAtomicBayesConflict_at_all_atoms {Γ : B} (d : ModelRiskCutNames B)
    {σ graph nulls testNull : bSet B} {a0 : ℚ} {t : OmegaScoreIndex B → bSet B}
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (ρ : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing) σ graph nulls)
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a0)
    (hLab : Γ ≤ bSet.is_func d.labelGraph)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete μ.mass ν.mass ρ.mass)
    (hSingleton : ∀ s : bSet B, Γ ⊓ (s ∈ᴮ d.training) ≤ ({s} : bSet B) ∈ᴮ d.trainComplete)
    (hNulls : Γ ≤ nulls ⊆ᴮ σ) (hIdeal : Γ ≤ sigmaIdealClosureValue testNull)
    (hFibre : ∀ E : bSet B, Γ ≤ E ∈ᴮ σ →
      ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ namedRelationSection d.testing E s ∈ᴮ d.testComplete)
    (hMeasRect : ∀ U V : bSet B, (Γ ⊓ (U ∈ᴮ d.trainComplete)) ⊓ (V ∈ᴮ d.testComplete) ≤ bSet.prod U V ∈ᴮ σ) :
    let At := namedTrainingPointAtoms d.training d.trainNull
    ∀ s a (i j : OmegaScoreIndex B), (Γ ⊓ (s ∈ᴮ At)) ⊓ (a ∈ᴮ d.obsCarrier) ≤
      namedRelationSection d.testing (namedAtomicCompatibilityError d.testing omegaOne
        (namedAtomicBayesHighGraph d t (fun i => (P.score.layers i).support) s a)
        (namedAtomicFibreLabelGraph d t s) ((omegaOne : bSet B).func i))
        ((omegaOne : bSet B).func j) ∈ᴮ testNull :=
  namedAtomicBayesConflict_at_all_atoms_of_pairBorel d μ ν ρ P hLab hRect hSingleton
    (fun i j => bSet.mem_of_mem_subset hNulls (P.pairNull i j)) hIdeal hFibre hMeasRect

#print axioms namedAtomicBayesConflict_at_all_atoms

end A4CH
