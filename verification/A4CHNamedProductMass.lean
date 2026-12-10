import A4CHNamedProbabilityLocal
import A4CHNamedIntegralAdd
import A4CHNamedRectangleIntegral
import A4CHNamedProductFubini
import A4CHNamedIidMeasureGraph

/-! Construct an actual product probability from canonical measurable
test section scores, on the internal product Borel sigma algebra. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

abbrev namedProductBorel (S X σ τ : bSet B) : bSet B :=
  generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ)

/-- Each internal event has an actual measurable training score on its
measurability band, with the named test-section probability as value. -/
structure NamedProductScoreChoice (Γ : B) (S X σ τ : bSet B) (test : bSet B → bSet B) where
  score : ∀ H : bSet B, NamedUnitTrainingScore (Γ ⊓ (H ∈ᴮ namedProductBorel S X σ τ)) S σ
  value : ∀ H s : bSet B, (Γ ⊓ (H ∈ᴮ namedProductBorel S X σ τ)) ⊓ (s ∈ᴮ S) ≤
    (score H).value s =ᴮ test (namedRelationSection X H s)

def NamedProductScoreChoice.of_available {Γ : B} {S X σ τ : bSet B} {test : bSet B → bSet B}
    (h : ∀ D : B, D ≤ Γ → ∀ H : bSet B, D ≤ H ∈ᴮ namedProductBorel S X σ τ →
      ∃ f : NamedUnitTrainingScore D S σ, ∀ s : bSet B, D ⊓ (s ∈ᴮ S) ≤
        f.value s =ᴮ test (namedRelationSection X H s)) :
    NamedProductScoreChoice Γ S X σ τ test where
  score H := (h _ inf_le_left H inf_le_right).choose
  value H := (h _ inf_le_left H inf_le_right).choose_spec

namespace NamedProductScoreChoice

variable {Γ D : B} {S X σ τ tm tn vm vn : bSet B} {test : bSet B → bSet B}
variable (Q : NamedProductScoreChoice Γ S X σ τ test)

def mass (train : bSet B → bSet B) (H : bSet B) : bSet B :=
  let a := H ∈ᴮ namedProductBorel S X σ τ
  bSet.two_term_mixture a aᶜ inf_compl_eq_bot ((Q.score H).namedIntegral train) (checkedCut 0)

theorem mass_of_measurable (train : bSet B → bSet B) (H : bSet B)
    (hH : D ≤ H ∈ᴮ namedProductBorel S X σ τ) :
    D ≤ Q.mass train H =ᴮ (Q.score H).namedIntegral train :=
  hH.trans (bSet.mixing_lemma_two_term _ _ inf_compl_eq_bot _ _).1

theorem mass_of_not_measurable (train : bSet B → bSet B) (H : bSet B)
    (hH : D ≤ (H ∈ᴮ namedProductBorel S X σ τ)ᶜ) :
    D ≤ Q.mass train H =ᴮ checkedCut 0 :=
  hH.trans (bSet.mixing_lemma_two_term _ _ inf_compl_eq_bot _ _).2

theorem score_value_on (H : bSet B) (hD : D ≤ Γ)
    (hH : D ≤ H ∈ᴮ namedProductBorel S X σ τ) (s : bSet B) :
    D ⊓ (s ∈ᴮ S) ≤ (Q.score H).value s =ᴮ test (namedRelationSection X H s) :=
  (inf_le_inf_right _ (le_inf hD hH)).trans (Q.value H s)

set_option maxHeartbeats 1200000 in
theorem mass_congr {train : bSet B → bSet B} (μ : NamedFiniteCutLaw Γ S σ train)
    (ν : NamedFiniteCutLaw Γ X τ test) (U V : bSet B) :
    Γ ⊓ (U =ᴮ V) ≤ Q.mass train U =ᴮ Q.mass train V := by
  let A := Γ ⊓ (U =ᴮ V)
  let b := U ∈ᴮ namedProductBorel S X σ τ
  have hSplit : A = (A ⊓ b) ⊔ (A ⊓ bᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  change A ≤ _
  rw [hSplit]
  apply sup_le
  · let D := A ⊓ b
    have hDΓ : D ≤ Γ := inf_le_left.trans inf_le_left
    have hU : D ≤ U ∈ᴮ namedProductBorel S X σ τ := inf_le_right
    have hUV : D ≤ U =ᴮ V := inf_le_left.trans inf_le_right
    have hV : D ≤ V ∈ᴮ namedProductBorel S X σ τ := bSet.mem_congr hUV bSet.bv_refl hU
    have hVal (s : bSet B) : D ⊓ (s ∈ᴮ S) ≤ (Q.score U).value s =ᴮ (Q.score V).value s := by
      have hSec : D ⊓ (s ∈ᴮ S) ≤ namedRelationSection X U s =ᴮ namedRelationSection X V s :=
        namedRelationSection_rel_congr X s (inf_le_left.trans hUV)
      exact bSet.bv_trans (Q.score_value_on U hDΓ hU s)
        (bSet.bv_trans ((le_inf (inf_le_left.trans hDΓ) hSec).trans (ν.congr _ _))
          (bSet.bv_symm (Q.score_value_on V hDΓ hV s)))
    have he := NamedUnitTrainingScore.namedIntegral_congr_on
      (Q.score U) (Q.score V) (le_inf hDΓ hU) (le_inf hDΓ hV) hDΓ μ hVal
    exact bSet.bv_trans (Q.mass_of_measurable train U hU)
      (bSet.bv_trans he (bSet.bv_symm (Q.mass_of_measurable train V hV)))
  · let D := A ⊓ bᶜ
    have hU : D ≤ (U ∈ᴮ namedProductBorel S X σ τ)ᶜ := inf_le_right
    have hUV : D ≤ U =ᴮ V := inf_le_left.trans inf_le_right
    have hV : D ≤ (V ∈ᴮ namedProductBorel S X σ τ)ᶜ :=
      (le_inf hUV hU).trans (bSet.B_ext_neg (h := bSet.B_ext_mem_left) U V)
    exact bSet.bv_trans (Q.mass_of_not_measurable train U hU)
      (bSet.bv_symm (Q.mass_of_not_measurable train V hV))

set_option maxHeartbeats 1550000 in
/-- The constructed product mass satisfies the exact rectangle equation
for every pair of actual internal measurable factors. -/
theorem rectangle (Q : NamedProductScoreChoice Γ S X σ τ (test := test))
    (μ : NamedProbabilityCutReading Γ S σ tm tn) (ν : NamedProbabilityCutReading Γ X τ vm vn)
    (hTest : test = ν.mass) :
    NamedRectangleProductLaw Γ σ τ μ.mass ν.mass (Q.mass μ.mass) := by
  subst test
  intro A C
  let D := (Γ ⊓ (A ∈ᴮ σ)) ⊓ (C ∈ᴮ τ)
  let W := bSet.prod A C
  have hD : D ≤ Γ := inf_le_left.trans inf_le_left
  have hA : D ≤ A ∈ᴮ σ := inf_le_left.trans inf_le_right
  have hC : D ≤ C ∈ᴮ τ := inf_le_right
  have hW : D ≤ W ∈ᴮ namedProductBorel S X σ τ :=
    namedProductBorel_rectangle_measurable (hD.trans μ.finite.sigma) (hD.trans ν.finite.sigma) hA hC
  obtain ⟨f,hValue,_,_⟩ := namedRectangle_section_score (hD.trans μ.finite.sigma) (ν.on hD) hA hC
  have hVal (s : bSet B) : D ⊓ (s ∈ᴮ S) ≤ (Q.score W).value s =ᴮ f.value s := by
    rw [hValue s]
    exact Q.score_value_on W hD hW s
  have hInt := NamedUnitTrainingScore.namedIntegral_congr_on (Q.score W) f (le_inf hD hW) le_rfl hD μ.finite hVal
  have hProd := namedRectangle_section_integral (μ.finite.on hD) f (ν.on hD) hA hC hValue
  exact bSet.bv_trans (Q.mass_of_measurable μ.mass W hW) (bSet.bv_trans hInt hProd)

end NamedProductScoreChoice

#print axioms NamedProductScoreChoice.mass_congr
#print axioms NamedProductScoreChoice.rectangle

end A4CH
