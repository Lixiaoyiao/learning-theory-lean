import A4CHNamedIidProbability
import A4CHNamedIidSigmaProduct
import A4CHNamedProbabilityCanonical

/-! A common recursive law for all finite IID powers. The recursion on
rectangle probabilities uniquely determines each internal measure graph. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem NamedProbabilityCutReading.mass_eq_of_graph_eq
    {G : B} {X σ g h n m : bSet B} (μ : NamedProbabilityCutReading G X σ g n)
    (ν : NamedProbabilityCutReading G X σ h m) (hν : G ≤ bSet.is_func h)
    (he : G ≤ g =ᴮ h) (U : bSet B) :
    G ⊓ (U ∈ᴮ σ) ≤ μ.mass U =ᴮ ν.mass U :=
  bSet.eq_of_is_func_of_eq (inf_le_left.trans hν) bSet.bv_refl
    (bSet.mem_congr bSet.bv_refl (inf_le_left.trans he) (μ.lookup U)) (ν.lookup U)

theorem namedSingletonProbabilityGraph_unique {G : B} {x σ g h n m : bSet B}
    (μ : NamedProbabilityCutReading G ({x} : bSet B) σ g n)
    (ν : NamedProbabilityCutReading G ({x} : bSet B) σ h m)
    (hμ : G ≤ bSet.is_function σ (roundedCutCarrier B) g)
    (hν : G ≤ bSet.is_function σ (roundedCutCarrier B) h) :
    G ≤ g =ᴮ h := by
  apply namedProbabilityGraph_eq_of_borel_masses μ ν hμ hν
  intro U
  let X := ({x} : bSet B)
  let D := G ⊓ (U ∈ᴮ σ)
  let p := x ∈ᴮ U
  have hSub : D ≤ U ⊆ᴮ X := sigmaEvent_subset (inf_le_left.trans μ.finite.sigma) inf_le_right
  have hTrue : D ⊓ p ≤ U =ᴮ X := by
    refine bSet.subset_ext (inf_le_left.trans hSub) ?_
    apply namedEvent_subset_of_mem
    intro z
    exact bSet.mem_congr (bSet.bv_symm (bSet.eq_mem_singleton inf_le_right)) bSet.bv_refl
      (inf_le_left.trans inf_le_right)
  have hFalse : D ⊓ pᶜ ≤ U =ᴮ (∅ : bSet B) := by
    refine bSet.subset_ext ?_ bSet.empty_subset
    apply namedEvent_subset_of_mem
    intro z
    have hz := bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hSub))
      (inf_le_right : (D ⊓ pᶜ) ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ U)
    have hp := bSet.mem_congr (bSet.eq_mem_singleton hz) bSet.bv_refl
      (inf_le_right : (D ⊓ pᶜ) ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ U)
    exact ((le_inf hp (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le).trans bot_le
  change D ≤ _
  rw [show D = (D ⊓ p) ⊔ (D ⊓ pᶜ) by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq] ]
  apply sup_le
  · have a := (le_inf (inf_le_left.trans inf_le_left) hTrue).trans (μ.finite.congr _ _)
    have b := (le_inf (inf_le_left.trans inf_le_left) hTrue).trans (ν.finite.congr _ _)
    exact bSet.bv_trans (bSet.bv_trans a (inf_le_left.trans (inf_le_left.trans μ.one)))
      (bSet.bv_symm (bSet.bv_trans b (inf_le_left.trans (inf_le_left.trans ν.one))))
  · have a := (le_inf (inf_le_left.trans inf_le_left) hFalse).trans (μ.finite.congr _ _)
    have b := (le_inf (inf_le_left.trans inf_le_left) hFalse).trans (ν.finite.congr _ _)
    exact bSet.bv_trans (bSet.bv_trans a (inf_le_left.trans (inf_le_left.trans μ.finite.empty)))
      (bSet.bv_symm (bSet.bv_trans b (inf_le_left.trans (inf_le_left.trans ν.finite.empty))))

structure NamedIidProductSeries {G : B} {X σ g z : bSet B}
    (base : NamedProbabilityCutReading G X σ g z) where
  graph : ℕ → bSet B
  nulls : ℕ → bSet B
  reading : ∀ n, NamedProbabilityCutReading G (namedIidCarrier n X)
    (namedIidCylinderSigma n (namedIidCarrier n X) σ) (graph n) (nulls n)
  probability : ∀ n, NamedProbabilityCutGraph G (namedIidCarrier n X)
    (namedIidCylinderSigma n (namedIidCarrier n X) σ) (graph n) (nulls n)
  rectangles : ∀ n, NamedRectangleProductLaw G σ (namedIidCylinderSigma n (namedIidCarrier n X) σ)
    base.mass (reading n).mass (reading (n+1)).mass

private structure NamedIidProductCell (G : B) (X σ : bSet B) (n : ℕ) where
  graph : bSet B
  nulls : bSet B
  reading : NamedProbabilityCutReading G (namedIidCarrier n X)
    (namedIidCylinderSigma n (namedIidCarrier n X) σ) graph nulls
  probability : NamedProbabilityCutGraph G (namedIidCarrier n X)
    (namedIidCylinderSigma n (namedIidCarrier n X) σ) graph nulls

private theorem namedIidProductCell_succ {G : B} {X σ g z : bSet B}
    (μ : NamedProbabilityCutReading G X σ g z) (n : ℕ) (P : NamedIidProductCell G X σ n) :
    ∃ Q : NamedIidProductCell G X σ (n+1), NamedRectangleProductLaw G σ
      (namedIidCylinderSigma n (namedIidCarrier n X) σ) μ.mass P.reading.mass Q.reading.mass := by
  have hF := P.probability.function.trans (inf_le_left.trans inf_le_left)
  let J := namedProductReferenceReading μ P.reading hF
  have hSub := namedIidCylinderSigma_succ_subset n μ.finite.sigma
  have hSigma : G ≤ sigmaFamilyValue (namedIidCarrier (n+1) X)
      (namedIidCylinderSigma (n+1) (namedIidCarrier (n+1) X) σ) :=
    le_top.trans (namedIidCylinderSigma_sigma _ _ _)
  obtain ⟨m,k,ν,hmass,hprob⟩ := J.exists_restrict_sigma hSigma hSub
  refine ⟨⟨m,k,ν,hprob⟩,fun U W => ?_⟩
  change _ ≤ ν.mass _ =ᴮ _
  rw [hmass]
  exact namedProductReference_rectangle μ P.reading hF U W

private theorem namedIidProductCell_zero {G : B} {X σ g z : bSet B}
    (μ : NamedProbabilityCutReading G X σ g z) (hf : G ≤ bSet.is_func g) :
    Nonempty (NamedIidProductCell G X σ 0) := by
  obtain ⟨m,k,ν,hν,_,_⟩ := μ.iid_exists hf 0
  exact ⟨⟨m,k,ν,hν⟩⟩

def NamedProbabilityCutReading.iidProductSeries {G : B} {X σ g z : bSet B}
    (μ : NamedProbabilityCutReading G X σ g z) (hf : G ≤ bSet.is_func g) :
    NamedIidProductSeries μ := by
  let F : (n : ℕ) → NamedIidProductCell G X σ n :=
    Nat.rec (Classical.choice (namedIidProductCell_zero μ hf))
      (fun n prev => Classical.choose (namedIidProductCell_succ μ n prev))
  exact ⟨fun n => (F n).graph,fun n => (F n).nulls,fun n => (F n).reading,fun n => (F n).probability,
    fun n => Classical.choose_spec (namedIidProductCell_succ μ n (F n))⟩

set_option maxHeartbeats 1000000 in
theorem NamedIidProductSeries.graph_eq {G : B} {X σ g z : bSet B}
    {μ : NamedProbabilityCutReading G X σ g z} (P Q : NamedIidProductSeries μ) (n : ℕ) :
    G ≤ P.graph n =ᴮ Q.graph n := by
  induction n with
  | zero =>
    exact namedSingletonProbabilityGraph_unique (P.reading 0) (Q.reading 0)
      (P.probability 0).function (Q.probability 0).function
  | succ n ih =>
    let Y := namedIidCarrier n X
    let τ := namedIidCylinderSigma n Y σ
    let J := namedProductBorel X Y σ τ
    have hSub := (namedIidCylinderSigma_succ_eq_product n μ.finite.sigma).trans
      (bSet.subset_subset_of_eq _ _) |>.trans inf_le_right
    have hJ : G ≤ sigmaFamilyValue (bSet.prod X Y) J :=
      le_top.trans (generatedBorelName_sigmaFamily _ _)
    obtain ⟨g₁,n₁,A,hA,F₁⟩ := (P.reading (n+1)).exists_restrict_sigma hJ hSub
    obtain ⟨g₂,n₂,C,hC,F₂⟩ := (Q.reading (n+1)).exists_restrict_sigma hJ hSub
    have hf : G ≤ bSet.is_func (P.graph n) :=
      (P.probability n).function.trans (inf_le_left.trans inf_le_left)
    have hci : G ≤ bSet.is_func (Q.graph n) :=
      (Q.probability n).function.trans (inf_le_left.trans inf_le_left)
    have hAC : G ≤ g₁ =ᴮ g₂ := by
      apply namedProductProbability_unique μ (P.reading n) A C hf F₁.function F₂.function
      · intro U W
        rw [hA]
        exact P.rectangles n U W
      · intro U W
        rw [hC]
        have hEq : (G ⊓ (U ∈ᴮ σ)) ⊓ (W ∈ᴮ τ) ≤ (P.reading n).mass W =ᴮ (Q.reading n).mass W :=
          (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
          ((P.reading n).mass_eq_of_graph_eq (Q.reading n) hci ih W)
        exact bSet.bv_trans (Q.rectangles n U W) (nonnegativeMulCut_congr_on bSet.bv_refl (bSet.bv_symm hEq))
    apply namedProbabilityGraph_eq_of_borel_masses (P.reading (n+1)) (Q.reading (n+1))
      (P.probability (n+1)).function (Q.probability (n+1)).function
    intro W
    have hIn := bSet.mem_of_mem_subset (inf_le_left.trans (namedIidCylinderSigma_succ_subset n μ.finite.sigma))
      (inf_le_right : G ⊓ (W ∈ᴮ namedIidCylinderSigma (n+1) (namedIidCarrier (n+1) X) σ) ≤ _)
    rw [← hA W,← hC W]
    exact (le_inf inf_le_left hIn).trans
      (A.mass_eq_of_graph_eq C (F₂.function.trans (inf_le_left.trans inf_le_left)) hAC W)

#print axioms NamedProbabilityCutReading.iidProductSeries
#print axioms NamedIidProductSeries.graph_eq
end A4CH
