import A4NamedCompletedFactorProduct
import A4NamedNestedCompletions
import A4CHNamedIidProbabilitySeriesLaw

/-! The finite product of completed marginals and the finite product
of the original Borel law have the same completed measure. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev nullCompletion {G : B} {X σ g m : bSet B} (p : NamedProbabilityCutReading G X σ g m) :=
  namedBorelOuterNull X σ p.mass

private abbrev complete {G : B} {X σ g m : bSet B} (p : NamedProbabilityCutReading G X σ g m) :=
  namedCompletedFamily X σ (nullCompletion p)

private theorem subCompletion {G : B} {X σ g m : bSet B} (p : NamedProbabilityCutReading G X σ g m) :
    G ≤ σ ⊆ᴮ complete p := by
  apply namedEvent_subset_of_mem
  intro U
  exact namedCompletedFamily_contains (inf_le_left.trans p.finite.sigma) inf_le_right
    (inf_le_left.trans (namedBorelOuterNull_empty p))

set_option maxHeartbeats 1200000 in
private theorem productBorel_mono {G : B} {X Y σ τ S T : bSet B}
    (hσ : G ≤ σ ⊆ᴮ S) (hτ : G ≤ τ ⊆ᴮ T)
    (hS : G ≤ sigmaFamilyValue X S) (hT : G ≤ sigmaFamilyValue Y T) :
    G ≤ namedProductBorel X Y σ τ ⊆ᴮ namedProductBorel X Y S T := by
  apply generatedBorelName_minimal _ (le_top.trans (generatedBorelName_sigmaFamily _ _))
  apply namedEvent_subset_of_mem
  intro W
  rw [namedRectangleGenerators_mem,inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro A
  rw [inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro C
  let D := G ⊓ ((W ∈ᴮ bSet.bv_powerset (bSet.prod X Y)) ⊓
    (((A ∈ᴮ σ) ⊓ (C ∈ᴮ τ)) ⊓ (W =ᴮ bSet.prod A C)))
  have hD : D ≤ G := inf_le_left
  have hA : D ≤ A ∈ᴮ S := bSet.mem_of_mem_subset (hD.trans hσ)
    (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)))
  have hC : D ≤ C ∈ᴮ T := bSet.mem_of_mem_subset (hD.trans hτ)
    (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
  exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans (inf_le_right.trans inf_le_right)))
    bSet.bv_refl (namedProductBorel_rectangle_measurable (hD.trans hS) (hD.trans hT) hA hC)

section Series
variable {G : B} {X σ graph n₀ : bSet B}
variable {μ : NamedProbabilityCutReading G X σ graph n₀}

private abbrev F (X : bSet B) (n : ℕ) (σ : bSet B) := namedIidCylinderSigma n (namedIidCarrier n X) σ

private def SeriesCell (P : NamedIidProductSeries μ) (Q : NamedIidProductSeries μ.completion.reading) (n : ℕ) :=
  (G ≤ F X n σ ⊆ᴮ F X n (complete μ)) ∧
  (G ≤ F X n (complete μ) ⊆ᴮ complete (P.reading n)) ∧
  ∀ U, G ⊓ (U ∈ᴮ F X n (complete μ)) ≤ (Q.reading n).mass U =ᴮ (P.reading n).completion.reading.mass U

set_option maxHeartbeats 2000000 in
private theorem seriesCell_zero (P : NamedIidProductSeries μ) (Q : NamedIidProductSeries μ.completion.reading) :
    SeriesCell P Q 0 := by
  let U := F X 0 σ
  let V := F X 0 (complete μ)
  let A := P.reading 0
  let C := Q.reading 0
  have hUV : G ≤ U =ᴮ V := bSet.bv_trans (namedSingleton_sigma_eq_powerset A.finite.sigma)
    (bSet.bv_symm (namedSingleton_sigma_eq_powerset C.finite.sigma))
  obtain ⟨g,m,D,hD,hProb⟩ := C.exists_restrict_sigma A.finite.sigma
    (bSet.subset_subset_of_eq' hUV).1
  have hEq := namedSingletonProbabilityGraph_unique D A hProb.function (P.probability 0).function
  have hIncl : G ≤ V ⊆ᴮ U := (bSet.subset_subset_of_eq' hUV).2
  refine ⟨(bSet.subset_subset_of_eq' hUV).1,bSet.subset_trans' hIncl (subCompletion A),?_⟩
  intro W
  let K := G ⊓ (W ∈ᴮ V)
  have hin : K ≤ G ⊓ (W ∈ᴮ U) := le_inf inf_le_left (bSet.mem_of_mem_subset (inf_le_left.trans hIncl) inf_le_right)
  have he := hin.trans (D.mass_eq_of_graph_eq A ((P.probability 0).function.trans (inf_le_left.trans inf_le_left)) hEq W)
  rw [hD W] at he
  exact bSet.bv_trans he (bSet.bv_symm (hin.trans (A.completion.preserves_borel_mass W)))

set_option maxHeartbeats 2400000 in
private theorem seriesCell_succ (P : NamedIidProductSeries μ) (Q : NamedIidProductSeries μ.completion.reading)
    (n : ℕ) (ih : SeriesCell P Q n) : SeriesCell P Q (n+1) := by
  let Y := namedIidCarrier n X
  let U := F X n σ
  let V := F X n (complete μ)
  let R := P.reading (n+1)
  let S := Q.reading (n+1)
  let A := P.reading n
  let C := Q.reading n
  let L := namedProductBorel X Y σ U
  let M := namedProductBorel X Y (complete μ) V
  have hL : G ≤ F X (n+1) σ =ᴮ L := namedIidCylinderSigma_succ_eq_product n μ.finite.sigma
  have hM : G ≤ F X (n+1) (complete μ) =ᴮ M :=
    namedIidCylinderSigma_succ_eq_product n μ.completion.reading.finite.sigma
  have hL' := bSet.subset_subset_of_eq' hL
  have hM' := bSet.subset_subset_of_eq' hM
  have hLM : G ≤ L ⊆ᴮ M := productBorel_mono (subCompletion μ) ih.1
    μ.completion.reading.finite.sigma C.finite.sigma
  obtain ⟨a,b,J,hJ,hProbJ⟩ := R.exists_restrict_sigma
    (show G ≤ sigmaFamilyValue (bSet.prod X Y) L from le_top.trans (generatedBorelName_sigmaFamily _ _)) hL'.2
  obtain ⟨c,d,K,hK,hProbK⟩ := S.exists_restrict_sigma
    (show G ≤ sigmaFamilyValue (bSet.prod X Y) M from le_top.trans (generatedBorelName_sigmaFamily _ _)) hM'.2
  have hRectJ : NamedRectangleProductLaw G σ U μ.mass A.mass J.mass := by
    intro E F
    rw [hJ]
    exact P.rectangles n E F
  have hRectK : NamedRectangleProductLaw G (complete μ) V μ.completion.reading.mass C.mass K.mass := by
    intro E F
    rw [hK]
    exact Q.rectangles n E F
  have hMC : G ≤ M ⊆ᴮ complete J := by
    apply bSet.subset_trans' (productBorel_mono bSet.subset_self ih.2.1 μ.completion.reading.finite.sigma
      A.completion.reading.finite.sigma)
    exact namedCompletedProduct_contains_product μ A J hRectJ
  obtain ⟨e,f,W,hW,hProbW⟩ := J.completion.reading.exists_restrict_sigma
    (show G ≤ sigmaFamilyValue (bSet.prod X Y) M from le_top.trans (generatedBorelName_sigmaFamily _ _)) hMC
  have hRectW : NamedRectangleProductLaw G (complete μ) V μ.completion.reading.mass C.mass W.mass := by
    intro E F
    rw [hW]
    let D := (G ⊓ (E ∈ᴮ complete μ)) ⊓ (F ∈ᴮ V)
    have hDG : D ≤ G := inf_le_left.trans inf_le_left
    have hE : D ≤ E ∈ᴮ complete μ := inf_le_left.trans inf_le_right
    have hF : D ≤ F ∈ᴮ V := inf_le_right
    have hFc : D ≤ F ∈ᴮ complete A := bSet.mem_of_mem_subset (hDG.trans ih.2.1) hF
    have hProduct := (namedCompletedProduct_rectangle μ A J hRectJ E F hDG hE hFc).2
    exact bSet.bv_trans hProduct (nonnegativeMulCut_congr_on bSet.bv_refl
      (bSet.bv_symm ((le_inf hDG hF).trans (ih.2.2 F))))
  have hGraph := namedProductProbability_unique μ.completion.reading C K W
    ((Q.probability n).function.trans (inf_le_left.trans inf_le_left)) hProbK.function hProbW.function hRectK hRectW
  have hJComp : G ≤ L ⊆ᴮ complete R := bSet.subset_trans' hL'.2 (subCompletion R)
  have hJMass : ∀ T, G ⊓ (T ∈ᴮ L) ≤ J.mass T =ᴮ R.completion.reading.mass T := by
    intro T
    rw [hJ]
    exact bSet.bv_symm ((le_inf inf_le_left (bSet.mem_of_mem_subset
      (inf_le_left.trans hL'.2) inf_le_right)).trans (R.completion.preserves_borel_mass T))
  obtain ⟨hComp,_,hCompMass⟩ := namedNestedCompletions_agree R J hL'.1 hJComp hJMass
  have hMC' : G ≤ M ⊆ᴮ complete R := bSet.subset_trans' hMC
    (bSet.subset_subset_of_eq' hComp).1
  refine ⟨bSet.subset_trans' hL'.1 (bSet.subset_trans' hLM hM'.2),
    bSet.subset_trans' hM'.1 hMC',?_⟩
  intro T
  let D := G ⊓ (T ∈ᴮ F X (n+1) (complete μ))
  have hD : D ≤ G := inf_le_left
  have hT : D ≤ T ∈ᴮ M := bSet.mem_of_mem_subset (hD.trans hM'.1) inf_le_right
  have he := (le_inf hD hT).trans (K.mass_eq_of_graph_eq W
    (hProbW.function.trans (inf_le_left.trans inf_le_left)) hGraph T)
  rw [hK T,hW T] at he
  exact bSet.bv_trans he ((le_inf hD (bSet.mem_of_mem_subset (hD.trans hMC) hT)).trans (hCompMass T))

/-- Exact agreement of the completions of any two named IID series,
one using the original Borel marginal and one its completed marginal. -/
theorem NamedIidProductSeries.completedBase_agree
    (P : NamedIidProductSeries μ) (Q : NamedIidProductSeries μ.completion.reading) (n : ℕ) :
    (G ≤ complete (Q.reading n) =ᴮ complete (P.reading n)) ∧
    (G ≤ nullCompletion (Q.reading n) =ᴮ nullCompletion (P.reading n)) ∧
    ∀ U, G ⊓ (U ∈ᴮ complete (Q.reading n)) ≤
      (Q.reading n).completion.reading.mass U =ᴮ (P.reading n).completion.reading.mass U := by
  have h (n : ℕ) : SeriesCell P Q n := Nat.rec (seriesCell_zero P Q) (seriesCell_succ P Q) n
  exact namedNestedCompletions_agree (P.reading n) (Q.reading n) (h n).1 (h n).2.1 (h n).2.2

#print axioms NamedIidProductSeries.completedBase_agree

end Series
end A4CH
