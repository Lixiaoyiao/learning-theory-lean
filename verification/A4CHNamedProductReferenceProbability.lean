import A4CHNamedProductMeasureCountable
import A4CHNamedProductBorelScores

/-! The actual generated Borel product probability and its graph,
constructed from any two actual named reference probability readings. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {Γ : B} {S X σ τ tm tn vm vn : bSet B}

/-- The product Borel sigma algebra supplies all the canonical scores
needed for the product measure construction, on arbitrary local conditions. -/
def namedProductBorelScoreChoice (μ : NamedProbabilityCutReading Γ S σ tm tn)
    (ν : NamedProbabilityCutReading Γ X τ vm vn) (hFun : Γ ≤ bSet.is_func vm) :
    NamedProductScoreChoice Γ S X σ τ ν.mass :=
  NamedProductScoreChoice.of_available (fun D hD H hH => by
    obtain ⟨f,hValue,_⟩ := exists_namedProductBorel_sectionScore
      (ν.on hD) (hD.trans μ.finite.sigma) (hD.trans hFun) hH
    refine ⟨f,fun s => ?_⟩
    rw [hValue s]
    exact bSet.bv_refl)

abbrev namedProductReferenceMass (μ : NamedProbabilityCutReading Γ S σ tm tn)
    (ν : NamedProbabilityCutReading Γ X τ vm vn) (hFun : Γ ≤ bSet.is_func vm) : bSet B → bSet B :=
  (namedProductBorelScoreChoice μ ν hFun).mass μ.mass

abbrev namedProductReferenceGraph (μ : NamedProbabilityCutReading Γ S σ tm tn)
    (ν : NamedProbabilityCutReading Γ X τ vm vn) (hFun : Γ ≤ bSet.is_func vm) : bSet B :=
  namedProbabilityGraphOfMass Γ (namedProductBorel S X σ τ) (namedProductReferenceMass μ ν hFun)

abbrev namedProductReferenceZeros (μ : NamedProbabilityCutReading Γ S σ tm tn)
    (ν : NamedProbabilityCutReading Γ X τ vm vn) (hFun : Γ ≤ bSet.is_func vm) : bSet B :=
  namedProbabilityZeroFamily (namedProductBorel S X σ τ) (namedProductReferenceGraph μ ν hFun)

/-- The genuine countably additive graph of the Borel product
probability, with no input product-measure law. -/
theorem namedProductReference_isProbability
    (μ : NamedProbabilityCutReading Γ S σ tm tn) (ν : NamedProbabilityCutReading Γ X τ vm vn)
    (hFun : Γ ≤ bSet.is_func vm) :
    NamedProbabilityCutGraph Γ (bSet.prod S X) (namedProductBorel S X σ τ)
      (namedProductReferenceGraph μ ν hFun) (namedProductReferenceZeros μ ν hFun) :=
  (namedProductBorelScoreChoice μ ν hFun).probabilityGraph μ ν

/-- Read the constructed product by the same mass used to define its graph. -/
def namedProductReferenceReading
    (μ : NamedProbabilityCutReading Γ S σ tm tn) (ν : NamedProbabilityCutReading Γ X τ vm vn)
    (hFun : Γ ≤ bSet.is_func vm) :
    NamedProbabilityCutReading Γ (bSet.prod S X) (namedProductBorel S X σ τ)
      (namedProductReferenceGraph μ ν hFun) (namedProductReferenceZeros μ ν hFun) :=
  (namedProductBorelScoreChoice μ ν hFun).reading μ ν

theorem namedProductReference_rectangle
    (μ : NamedProbabilityCutReading Γ S σ tm tn) (ν : NamedProbabilityCutReading Γ X τ vm vn)
    (hFun : Γ ≤ bSet.is_func vm) :
    NamedRectangleProductLaw Γ σ τ μ.mass ν.mass (namedProductReferenceReading μ ν hFun).mass :=
  (namedProductBorelScoreChoice μ ν hFun).rectangle μ ν rfl

/-- For every measurable joint event and every admissible score for its
test sections, the actual product law is its exact strict-layer integral. -/
theorem namedProductReference_sectionIntegral {D : B}
    (μ : NamedProbabilityCutReading Γ S σ tm tn) (ν : NamedProbabilityCutReading Γ X τ vm vn)
    (hFun : Γ ≤ bSet.is_func vm) (H : bSet B) (hD : D ≤ Γ)
    (hH : D ≤ H ∈ᴮ namedProductBorel S X σ τ) (f : NamedUnitTrainingScore D S σ)
    (hValue : ∀ s, D ⊓ (s ∈ᴮ S) ≤ f.value s =ᴮ ν.mass (namedRelationSection X H s)) :
    D ≤ (namedProductReferenceReading μ ν hFun).mass H =ᴮ f.namedIntegral μ.mass := by
  let Q := namedProductBorelScoreChoice μ ν hFun
  exact bSet.bv_trans (Q.mass_of_measurable μ.mass H hH)
    (NamedUnitTrainingScore.namedIntegral_congr_on (Q.score H) f (le_inf hD hH) le_rfl hD μ.finite
      (fun s => bSet.bv_trans (Q.score_value_on H hD hH s) (bSet.bv_symm (hValue s))))

#print axioms namedProductReference_isProbability
#print axioms namedProductReference_rectangle
#print axioms namedProductReference_sectionIntegral

end A4CH
