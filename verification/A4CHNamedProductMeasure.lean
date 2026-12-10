import A4CHNamedProductMass

/-! Finite and countable additivity of the measure constructed from
actual measurable scores of the product Borel test sections. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
namespace NamedProductScoreChoice

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {Γ D : B} {S X σ τ tm tn vm vn : bSet B}
variable (μ : NamedProbabilityCutReading Γ S σ tm tn) (ν : NamedProbabilityCutReading Γ X τ vm vn)
variable (Q : NamedProductScoreChoice Γ S X σ τ ν.mass)

theorem mass_one : Γ ≤ Q.mass μ.mass (bSet.prod S X) =ᴮ checkedCut 1 := by
  have hS := sigmaFamilyValue_ambient μ.finite.sigma
  have hX := sigmaFamilyValue_ambient ν.finite.sigma
  have he := (le_inf (le_inf le_rfl hS) hX).trans (Q.rectangle μ ν rfl S X)
  exact bSet.bv_trans he (bSet.bv_trans (nonnegativeMulCut_congr_on μ.one ν.one)
    (le_top.trans (by simpa only [one_mul] using (nonnegativeMulCut_checked (B := B) 1 1 zero_le_one zero_le_one))))

theorem mass_empty : Γ ≤ Q.mass μ.mass (∅ : bSet B) =ᴮ checkedCut 0 := by
  have hX := sigmaFamilyValue_ambient ν.finite.sigma
  have he := (le_inf (le_inf le_rfl μ.finite.empty_mem) hX).trans (Q.rectangle μ ν rfl ∅ X)
  have hEmpty : Γ ≤ bSet.prod (∅ : bSet B) X =ᴮ (∅ : bSet B) := by
    apply bSet.subset_ext _ bSet.empty_subset
    apply namedEvent_subset_of_mem
    intro z
    obtain ⟨a,ha,_,_,_⟩ := bSet.mem_prod_iff₂.mp
      (inf_le_right : Γ ⊓ (z ∈ᴮ bSet.prod (∅ : bSet B) X) ≤ z ∈ᴮ bSet.prod (∅ : bSet B) X)
    exact (bSet.bot_of_mem_empty ha).trans bot_le
  have hE := (le_inf le_rfl hEmpty).trans (Q.mass_congr μ.finite ν.finite _ _)
  exact bSet.bv_trans (bSet.bv_symm hE) (bSet.bv_trans he (bSet.bv_trans (nonnegativeMulCut_congr_on μ.finite.empty ν.one)
    (le_top.trans (by simpa only [zero_mul] using (nonnegativeMulCut_checked (B := B) 0 1 le_rfl zero_le_one)))))

set_option maxHeartbeats 1400000 in
theorem mass_disjoint_add (U V : bSet B) (hD : D ≤ Γ)
    (hU : D ≤ U ∈ᴮ namedProductBorel S X σ τ) (hV : D ≤ V ∈ᴮ namedProductBorel S X σ τ)
    (hDis : D ≤ namedDisjointValue U V) :
    D ≤ addCut (Q.mass μ.mass U) (Q.mass μ.mass V) =ᴮ Q.mass μ.mass (namedUnion₂ U V) := by
  let W := namedUnion₂ U V
  have hσ : D ≤ sigmaFamilyValue (bSet.prod S X) (namedProductBorel S X σ τ) :=
    le_top.trans (generatedBorelName_sigmaFamily _ _)
  have hW : D ≤ W ∈ᴮ namedProductBorel S X σ τ := namedUnion₂_sigma hσ hU hV
  let f := (Q.score U).on (le_inf hD hU)
  let g := (Q.score V).on (le_inf hD hV)
  let h := (Q.score W).on (le_inf hD hW)
  have hs (s : bSet B) : D ⊓ (s ∈ᴮ S) ≤ addCut (f.value s) (g.value s) =ᴮ h.value s := by
    let A := namedRelationSection X U s
    let C := namedRelationSection X V s
    let E := D ⊓ (s ∈ᴮ S)
    have hEG : E ≤ Γ := inf_le_left.trans hD
    have hS : E ≤ s ∈ᴮ S := inf_le_right
    have hA : E ≤ A ∈ᴮ τ := namedProductBorel_testSection_measurable (hEG.trans μ.finite.sigma)
      (hEG.trans ν.finite.sigma) (inf_le_left.trans hU) hS
    have hC : E ≤ C ∈ᴮ τ := namedProductBorel_testSection_measurable (hEG.trans μ.finite.sigma)
      (hEG.trans ν.finite.sigma) (inf_le_left.trans hV) hS
    have he : E ≤ addCut (ν.mass A) (ν.mass C) =ᴮ ν.mass (namedUnion₂ A C) :=
      (le_inf (le_inf hEG (le_inf hA hC)) (namedRelationSection_disjoint X s (inf_le_left.trans hDis))).trans
        (ν.finite.disjointAdd A C)
    have hSec : E ≤ namedRelationSection X W s =ᴮ namedUnion₂ A C :=
      le_top.trans (namedRelationSection_union₂ X s U V)
    have hν := (le_inf hEG hSec).trans (ν.finite.congr _ _)
    exact bSet.bv_trans (addCut_congr (Q.score_value_on U hD hU s) (Q.score_value_on V hD hV s))
      (bSet.bv_trans he (bSet.bv_symm (bSet.bv_trans (Q.score_value_on W hD hW s) hν)))
  have he := f.namedIntegral_add_of_pointwise g h (μ.finite.on hD) (hD.trans μ.one) hs
  exact bSet.bv_trans (addCut_congr (Q.mass_of_measurable μ.mass U hU) (Q.mass_of_measurable μ.mass V hV))
    (bSet.bv_trans he (bSet.bv_symm (Q.mass_of_measurable μ.mass W hW)))

theorem mass_bounds (U : bSet B) :
    (Γ ⊓ (U ∈ᴮ namedProductBorel S X σ τ) ≤ Q.mass μ.mass U ∈ᴮ roundedCutCarrier B) ∧
    (Γ ⊓ (U ∈ᴮ namedProductBorel S X σ τ) ≤ checkedCut 0 ⊆ᴮ Q.mass μ.mass U) ∧
    Γ ⊓ (U ∈ᴮ namedProductBorel S X σ τ) ≤ Q.mass μ.mass U ⊆ᴮ checkedCut 1 := by
  let D := Γ ⊓ (U ∈ᴮ namedProductBorel S X σ τ)
  have hD : D ≤ Γ := inf_le_left
  have hEq := Q.mass_of_measurable μ.mass U (inf_le_right : D ≤ U ∈ᴮ namedProductBorel S X σ τ)
  have h := (Q.score U).namedIntegral_unit (μ.finite.on hD)
  exact ⟨bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl h.1,
    bSet.bv_rw'' (bSet.bv_symm hEq) h.2.1 bSet.B_ext_subset_right,
    bSet.bv_rw'' (bSet.bv_symm hEq) h.2.2 bSet.B_ext_subset_left⟩

theorem finite : NamedFiniteCutLaw Γ (bSet.prod S X) (namedProductBorel S X σ τ) (Q.mass μ.mass) := by
  refine ⟨le_top.trans (generatedBorelName_sigmaFamily _ _),fun U => (Q.mass_bounds μ ν U).1,
    fun U => (Q.mass_bounds μ ν U).2.1,fun U => (Q.mass_bounds μ ν U).2.2,
    Q.mass_congr μ.finite ν.finite,Q.mass_empty μ ν,?_⟩
  intro U V
  exact Q.mass_disjoint_add μ ν U V (inf_le_left.trans inf_le_left)
    (inf_le_left.trans (inf_le_right.trans inf_le_left)) (inf_le_left.trans (inf_le_right.trans inf_le_right))
    inf_le_right

#print axioms mass_disjoint_add
#print axioms finite

end NamedProductScoreChoice
end A4CH
