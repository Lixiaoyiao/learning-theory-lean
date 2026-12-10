import A4NamedPairedMapRectangle
import A4NamedProbabilityPushforward

/-! An actual measurable map preserving the marginal probability
preserves every finite iid law on the full generated Borel algebra. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {G : B} {X Y σ τ f gx nx gy ny : bSet B}

def NamedIidProductSeries.pushforward
    {μ : NamedProbabilityCutReading G X σ gx nx} {ν : NamedProbabilityCutReading G Y τ gy ny}
    (P : NamedIidProductSeries μ)
    (hf : G ≤ bSet.is_function X Y f)
    (hPre : ∀ U : bSet B, G ⊓ (U ∈ᴮ τ) ≤ namedPreimage f X U ∈ᴮ σ)
    (hMass : ∀ U : bSet B, G ⊓ (U ∈ᴮ τ) ≤ μ.mass (namedPreimage f X U) =ᴮ ν.mass U) :
    NamedIidProductSeries ν := by
  let S (r : ℕ) := namedIidCarrier r X
  let T (r : ℕ) := namedIidCarrier r Y
  let J (r : ℕ) := namedIidCylinderSigma r (T r) τ
  let F (r : ℕ) := namedRepeatedMap X Y f r
  let W (r : ℕ) := namedProbabilityPushforwardGraph (P.reading r) (F r) (J r)
  have hF (r : ℕ) : G ≤ bSet.is_function (S r) (T r) (F r) := namedRepeatedMap_is_function r hf
  have hJ (r : ℕ) : G ≤ sigmaFamilyValue (T r) (J r) :=
    le_top.trans (namedIidCylinderSigma_sigma r (T r) τ)
  have hP (r : ℕ) (E : bSet B) : G ⊓ (E ∈ᴮ J r) ≤
      namedPreimage (F r) (S r) E ∈ᴮ namedIidCylinderSigma r (S r) σ :=
    namedRepeatedMap_preimage_borel hf hPre r E
  refine ⟨W,fun r => namedProbabilityZeroFamily (J r) (W r),
    fun r => namedProbabilityPushforward (P.reading r) (hF r) (hJ r) (hP r),
    fun r => namedProbabilityPushforward_is_probability (P.reading r) (hF r) (hJ r) (hP r), ?_⟩
  intro r U V
  let D := (G ⊓ (U ∈ᴮ τ)) ⊓ (V ∈ᴮ J r)
  have hD : D ≤ G := inf_le_left.trans inf_le_left
  have hu : D ≤ G ⊓ (U ∈ᴮ τ) := inf_le_left
  have hv : D ≤ G ⊓ (V ∈ᴮ J r) := le_inf hD inf_le_right
  let A := namedPreimage f X U
  let C := namedPreimage (F r) (S r) V
  have hRect : D ≤ namedPreimage (F (r+1)) (S (r+1)) (bSet.prod U V) =ᴮ bSet.prod A C :=
    hD.trans (namedPairedMap_preimage_rectangle hf (hF r) U V)
  have e₀ := (le_inf hD hRect).trans ((P.reading (r+1)).finite.congr _ _)
  have e₁ := (le_inf (le_inf hD (hu.trans (hPre U))) (hv.trans (hP r V))).trans (P.rectangles r A C)
  have e₂ := nonnegativeMulCut_congr_on (hu.trans (hMass U))
    (show D ≤ (P.reading r).mass C =ᴮ (P.reading r).mass C from bSet.bv_refl)
  exact bSet.bv_trans e₀ (bSet.bv_trans e₁ e₂)

theorem NamedIidProductSeries.mass_preimage_eq
    {μ : NamedProbabilityCutReading G X σ gx nx} {ν : NamedProbabilityCutReading G Y τ gy ny}
    (P : NamedIidProductSeries μ) (Q : NamedIidProductSeries ν)
    (hf : G ≤ bSet.is_function X Y f)
    (hPre : ∀ U : bSet B, G ⊓ (U ∈ᴮ τ) ≤ namedPreimage f X U ∈ᴮ σ)
    (hMass : ∀ U : bSet B, G ⊓ (U ∈ᴮ τ) ≤ μ.mass (namedPreimage f X U) =ᴮ ν.mass U)
    (r : ℕ) (U : bSet B) :
    G ⊓ (U ∈ᴮ namedIidCylinderSigma r (namedIidCarrier r Y) τ) ≤
      (P.reading r).mass (namedPreimage (namedRepeatedMap X Y f r) (namedIidCarrier r X) U) =ᴮ (Q.reading r).mass U := by
  let W := P.pushforward hf hPre hMass
  have hQ := (Q.probability r).function.trans (inf_le_left.trans inf_le_left)
  exact (W.reading r).mass_eq_of_graph_eq (Q.reading r) hQ (W.graph_eq Q r) U

#print axioms NamedIidProductSeries.mass_preimage_eq

end A4CH