import A4CHNamedSectionScoreFamily
import A4CHNamedRectangleAlgebraOps
import A4CHNamedRectangleScore
import A4CHNamedIntegralGrid

/-! Actual section scores of finite rectangle unions and equality of
their named integrals with the joint probability. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B I : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedRectPartition_score_family {G : B} [Fintype I]
    {S X σ τ graph nulls H : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (hσ : G ≤ sigmaFamilyValue S σ)
    (A C : I → bSet B)
    (hA : ∀ i, G ≤ A i ∈ᴮ σ) (hC : ∀ i, G ≤ C i ∈ᴮ τ)
    (hCover : G ≤ S ⊆ᴮ namedIndexedUnion A)
    (hDisj : ∀ i j, i ≠ j → G ≤ namedDisjointValue (A i) (A j))
    (hH : G ≤ H =ᴮ namedRectUnion A C) :
    G ≤ H ∈ᴮ namedProductSectionScoreFamily (S := S) ν σ := by
  have hMeas := namedRectUnion_productBorel_mem A C hσ ν.finite.sigma hA hC
  rw [namedProductSectionScoreFamily_mem]
  refine le_inf (bSet.mem_congr (bSet.bv_symm hH) bSet.bv_refl hMeas) (le_inf le_rfl (le_iInf fun q => ?_))
  let p (i : I) := (checkedCut q ⊆ᴮ ν.mass (C i))ᶜ
  let U := namedIndexedUnion (fun i => namedEventOnBand (A i) (p i))
  let V := namedCanonicalTestSublevel (S := S) ν H q
  have hU : G ≤ U ∈ᴮ σ := namedFiniteUnion_sigma _ hσ (fun i => namedEventOnBand_sigma hσ (hA i) (p i))
  have hUS := sigmaEvent_subset hσ hU
  have he : G ≤ V =ᴮ U := by
    apply namedEvent_eq_of_mem
    intro s
    let D := G ⊓ (s ∈ᴮ S)
    have hGU : G ⊓ (s ∈ᴮ U) = D ⊓ (s ∈ᴮ U) := by
      have hs := bSet.mem_of_mem_subset (inf_le_left.trans hUS)
        (inf_le_right : G ⊓ (s ∈ᴮ U) ≤ s ∈ᴮ U)
      rw [inf_right_comm G (s ∈ᴮ S),inf_eq_left.mpr hs]
    rw [hGU]
    have hV : G ⊓ (s ∈ᴮ V) = D ⊓ (checkedCut q ⊆ᴮ ν.mass (namedRelationSection X H s))ᶜ := by
      rw [show V = namedCanonicalTestSublevel (S := S) ν H q from rfl,namedCanonicalTestSublevel_mem]
      rw [← inf_assoc,← inf_assoc,show G ⊓ (s ∈ᴮ S) = D from rfl,
        inf_eq_left.mpr (show D ≤ G from inf_le_left)]
    rw [hV]
    have hSplit : D = ⨆ i : I, D ⊓ (s ∈ᴮ A i) := by
      have hh := bSet.mem_of_mem_subset (inf_le_left.trans hCover) (inf_le_right : D ≤ s ∈ᴮ S)
      rw [namedIndexedUnion_mem] at hh
      rw [← inf_iSup_eq']
      exact (inf_eq_left.mpr hh).symm
    have hBits (i : I) :
        (D ⊓ (s ∈ᴮ A i)) ⊓ (checkedCut q ⊆ᴮ ν.mass (namedRelationSection X H s))ᶜ =
          (D ⊓ (s ∈ᴮ A i)) ⊓ p i := by
      let T := D ⊓ (s ∈ᴮ A i)
      have hTG : T ≤ G := inf_le_left.trans inf_le_left
      have hSec := namedRectUnion_section_eq_at A C i hTG hH hDisj inf_le_right
        (hTG.trans (sigmaEvent_subset ν.finite.sigma (hC i)))
      exact namedCutSublevel_eq_on q ((le_inf hTG hSec).trans (ν.finite.congr _ _))
    calc
      _ = (⨆ i : I, D ⊓ (s ∈ᴮ A i)) ⊓ (checkedCut q ⊆ᴮ ν.mass (namedRelationSection X H s))ᶜ :=
        congrArg (· ⊓ (checkedCut q ⊆ᴮ ν.mass (namedRelationSection X H s))ᶜ) hSplit
      _ = ⨆ i : I, (D ⊓ (s ∈ᴮ A i)) ⊓ p i := by
        rw [iSup_inf_eq']
        exact iSup_congr hBits
      _ = _ := by
        simp only [U,namedIndexedUnion_mem,namedEventOnBand_mem,inf_iSup_eq',inf_assoc]
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hU

/-- Arbitrary finite unions have actual measurable section-mass scores. -/
theorem namedFiniteRectUnion_score_family {G : B} [Fintype I] {S X σ τ graph nulls H : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (hσ : G ≤ sigmaFamilyValue S σ)
    (A C : I → bSet B)
    (hA : ∀ i, G ≤ A i ∈ᴮ σ) (hC : ∀ i, G ≤ C i ∈ᴮ τ)
    (hH : G ≤ H =ᴮ namedRectUnion A C) :
    G ≤ H ∈ᴮ namedProductSectionScoreFamily (S := S) ν σ := by
  let P := namedFiniteBooleanCell S A
  let Q := namedRectMaskColumn C
  have hP (p : I → Bool) : G ≤ P p ∈ᴮ σ := namedFiniteBooleanCell_sigma A p hσ hA
  have hQ (p : I → Bool) : G ≤ Q p ∈ᴮ τ := namedRectMaskColumn_sigma C p ν.finite.sigma hC
  have hCover : G ≤ S ⊆ᴮ namedIndexedUnion P := by
    apply namedEvent_subset_of_mem
    intro s
    rw [namedIndexedUnion_mem,← namedFiniteBooleanCell_cover S A s]
    exact inf_le_right
  have he := namedRectUnion_mask_refinement A C (fun i => sigmaEvent_subset hσ (hA i))
    (fun i => sigmaEvent_subset ν.finite.sigma (hC i))
  exact namedRectPartition_score_family ν hσ P Q hP hQ hCover
    (fun _ _ h => le_top.trans (namedFiniteBooleanCell_disjoint S A h)) (bSet.bv_trans hH he)

/-- The named integral of the actual section score equals the joint
mass of every finite measurable rectangle union. -/
theorem namedFiniteRectUnion_section_integral {G : B} [Fintype I]
    {S X σ τ trainGraph trainNull testGraph testNull jointGraph jointNull H : bSet B}
    (μ : NamedProbabilityCutReading G S σ trainGraph trainNull)
    (ν : NamedProbabilityCutReading G X τ testGraph testNull)
    (ρ : NamedProbabilityCutReading G (bSet.prod S X)
      (generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ)) jointGraph jointNull)
    (hRect : NamedRectangleProductLaw G σ τ μ.mass ν.mass ρ.mass)
    (A C : I → bSet B) (hA : ∀ i, G ≤ A i ∈ᴮ σ) (hC : ∀ i, G ≤ C i ∈ᴮ τ)
    (hH : G ≤ H =ᴮ namedRectUnion A C) (hFun : G ≤ bSet.is_func testGraph) :
    ∃ f : NamedUnitTrainingScore G S σ,
      (∀ s, f.value s = ν.mass (namedRelationSection X H s)) ∧
      G ≤ f.namedIntegral μ.mass =ᴮ ρ.mass H := by
  have hσ := μ.finite.sigma
  have hFamily := namedFiniteRectUnion_score_family ν hσ A C hA hC hH
  let f := namedProductSectionScore ν le_rfl hσ hFamily
  have hRead := namedProductSectionScore_lookup ν le_rfl hσ hFamily
  have hHmeas := (hFamily.trans_eq (namedProductSectionScoreFamily_mem ν σ H)).trans inf_le_left
  have hTypedJ := (le_inf le_rfl hHmeas).trans (ρ.finite.typed H)
  have hTypedF := (f.namedIntegral_unit μ.finite).1
  have hBounds (m : ℕ) (hm : 0 < m) :
      (G ≤ f.namedIntegral μ.mass ⊆ᴮ addCut (ρ.mass H) (checkedCut (1/(m:ℚ)))) ∧
      (G ≤ ρ.mass H ⊆ᴮ addCut (f.namedIntegral μ.mass) (checkedCut (1/(m:ℚ)))) := by
    have hRectMeas (U V : bSet B) : (G ⊓ (U ∈ᴮ σ)) ⊓ (V ∈ᴮ τ) ≤
        bSet.prod U V ∈ᴮ generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ) :=
      namedProductBorel_rectangle_measurable (inf_le_left.trans (inf_le_left.trans hσ))
        (inf_le_left.trans (inf_le_left.trans ν.finite.sigma)) (inf_le_left.trans inf_le_right) inf_le_right
    have hJoint := namedFiniteRectUnion_grid_fubini μ.finite ν ρ.finite hRect hRectMeas A C f hA hC hH hFun hRead m hm
    have hInt := f.namedIntegral_grid_bounds μ.finite μ.one m hm
    have hGap := namedScoreGridSum_upper_eq_add_lower f μ.finite μ.one m hm
    refine ⟨?_,?_⟩
    · have hu := bSet.bv_rw'' hGap (hInt.trans inf_le_right) bSet.B_ext_subset_right
      exact bSet.subset_trans' hu (addCut_subset_mono (hJoint.trans inf_le_left) bSet.subset_self)
    · have hu := bSet.bv_rw'' hGap (hJoint.trans inf_le_right) bSet.B_ext_subset_right
      exact bSet.subset_trans' hu (addCut_subset_mono (hInt.trans inf_le_left) bSet.subset_self)
  refine ⟨f,fun _ => rfl,bSet.subset_ext ?_ ?_⟩
  · apply namedCutSlackLE_of_arbitrarily_small hTypedF hTypedJ
    intro δ hδ
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    have hn' : (1/((n+1 : ℕ):ℚ)) ≤ δ := by simpa only [Nat.cast_add,Nat.cast_one] using hn.le
    exact namedCutSlackLE_mono hTypedJ hn'
      (namedCutSlackLE_of_subset_add_checked hTypedJ (hBounds (n+1) (Nat.succ_pos n)).1)
  · apply namedCutSlackLE_of_arbitrarily_small hTypedJ hTypedF
    intro δ hδ
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    have hn' : (1/((n+1 : ℕ):ℚ)) ≤ δ := by simpa only [Nat.cast_add,Nat.cast_one] using hn.le
    exact namedCutSlackLE_mono hTypedF hn'
      (namedCutSlackLE_of_subset_add_checked hTypedF (hBounds (n+1) (Nat.succ_pos n)).2)

#print axioms namedFiniteRectUnion_score_family
#print axioms namedFiniteRectUnion_section_integral
end A4CH

