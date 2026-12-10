import A4CHNamedRectangleAlgebraOps
import A4CHNamedMonotoneClass

/-! Apply named monotone-class minimality to the actual Boolean algebra
of finite unions of measurable rectangles. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def finiteRectangleRepresentation (σ τ H : bSet B) : B :=
  ⨆ n : ℕ, ⨆ A : Fin n → bSet B, ⨆ C : Fin n → bSet B,
    (((⨅ i : Fin n, A i ∈ᴮ σ) ⊓ (⨅ i : Fin n, C i ∈ᴮ τ)) ⊓ (H =ᴮ namedRectUnion A C))

/-- The actual named Boolean algebra of finite unions of measurable rectangles. -/
def namedFiniteRectangleAlgebra (S X σ τ : bSet B) : bSet B :=
  bSet.subset.mk (u := bSet.bv_powerset (bSet.prod S X))
    (fun k => finiteRectangleRepresentation σ τ ((bSet.bv_powerset (bSet.prod S X)).func k))

private theorem namedFiniteRectangleAlgebra_mem (S X σ τ H : bSet B) :
    (H ∈ᴮ namedFiniteRectangleAlgebra S X σ τ) =
      (H ∈ᴮ bSet.bv_powerset (bSet.prod S X)) ⊓ finiteRectangleRepresentation σ τ H := by
  unfold namedFiniteRectangleAlgebra
  exact comprehension_mem_value _ _ (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)))) H

theorem namedFiniteRectangleAlgebra_enter {G : B} {I : Type} [Fintype I] {S X σ τ H : bSet B}
    (A C : I → bSet B) (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ)
    (hA : ∀ i, G ≤ A i ∈ᴮ σ) (hC : ∀ i, G ≤ C i ∈ᴮ τ)
    (hH : G ≤ H =ᴮ namedRectUnion A C) :
    G ≤ H ∈ᴮ namedFiniteRectangleAlgebra S X σ τ := by
  have hs := sigmaEvent_subset (le_top.trans (generatedBorelName_sigmaFamily _ _))
    (namedRectUnion_productBorel_mem A C hσ hτ hA hC)
  have hh : G ≤ H ⊆ᴮ bSet.prod S X :=
    bSet.bv_rw'' (ϕ := fun U => U ⊆ᴮ bSet.prod S X) (bSet.bv_symm hH) hs bSet.B_ext_subset_left
  rw [namedFiniteRectangleAlgebra_mem]
  refine le_inf (bSet.bv_powerset_spec.mp hh) ?_
  let e := (Fintype.equivFin I).symm
  exact le_iSup_of_le (Fintype.card I) (le_iSup_of_le (A ∘ e) (le_iSup_of_le (C ∘ e)
    (le_inf (le_inf (le_iInf fun i => hA (e i)) (le_iInf fun i => hC (e i)))
      (bSet.bv_trans hH (bSet.bv_symm (le_top.trans (namedRectUnion_reindex e A C)))))))

/-- Use the actual finite rectangle representation locally on every
Boolean band, without selecting a global ground length. -/
theorem namedFiniteRectangleAlgebra_cases {G Q : B} {S X σ τ H : bSet B}
    (hH : G ≤ H ∈ᴮ namedFiniteRectangleAlgebra S X σ τ)
    (hStep : ∀ (D : B) (n : ℕ) (A C : Fin n → bSet B), D ≤ G →
      (∀ i, D ≤ A i ∈ᴮ σ) → (∀ i, D ≤ C i ∈ᴮ τ) →
      D ≤ H =ᴮ namedRectUnion A C → D ≤ Q) :
    G ≤ Q := by
  rw [namedFiniteRectangleAlgebra_mem] at hH
  have hw := hH.trans inf_le_right
  unfold finiteRectangleRepresentation at hw
  refine (le_inf le_rfl hw).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro n
  rw [inf_iSup_eq']
  apply iSup_le
  intro A
  rw [inf_iSup_eq']
  apply iSup_le
  intro C
  exact hStep _ n A C inf_le_left
    (fun i => inf_le_right.trans (inf_le_left.trans (inf_le_left.trans (iInf_le _ i))))
    (fun i => inf_le_right.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ i))))
    (inf_le_right.trans inf_le_right)

theorem namedFiniteRectangleAlgebra_complement {G : B} {S X σ τ : bSet B}
    (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ) :
    G ≤ namedMonotoneComplementValue (bSet.prod S X) (namedFiniteRectangleAlgebra S X σ τ) := by
  apply le_iInf
  intro H
  rw [← deduction]
  let D := G ⊓ (H ∈ᴮ namedFiniteRectangleAlgebra S X σ τ)
  apply namedFiniteRectangleAlgebra_cases (show D ≤ H ∈ᴮ namedFiniteRectangleAlgebra S X σ τ from inf_le_right)
  intro L n A C hLD hA hC hH
  have hLG : L ≤ G := hLD.trans inf_le_left
  have he := bSet.bv_trans (namedComplement_congr hH)
    (namedRectUnion_complement_refined A C (hLG.trans hσ) (hLG.trans hτ) hA hC)
  exact namedFiniteRectangleAlgebra_enter _ _ (hLG.trans hσ) (hLG.trans hτ)
    (fun p => namedFiniteBooleanCell_sigma A p (hLG.trans hσ) hA)
    (fun p => namedRelativeComplement_sigma (hLG.trans hτ) (namedRectMaskColumn_sigma C p (hLG.trans hτ) hC)) he

theorem namedFiniteRectangleAlgebra_intersection {G : B} {S X σ τ : bSet B}
    (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ) :
    G ≤ namedMonotoneIntersectionValue (namedFiniteRectangleAlgebra S X σ τ) := by
  apply le_iInf
  intro H
  apply le_iInf
  intro K
  rw [← deduction]
  let R := namedFiniteRectangleAlgebra S X σ τ
  let D := G ⊓ ((H ∈ᴮ R) ⊓ (K ∈ᴮ R))
  have hH : D ≤ H ∈ᴮ R := inf_le_right.trans inf_le_left
  have hK : D ≤ K ∈ᴮ R := inf_le_right.trans inf_le_right
  apply namedFiniteRectangleAlgebra_cases hH
  intro L n A C hLD hA hC hH
  apply namedFiniteRectangleAlgebra_cases (hLD.trans hK)
  intro F m U V hFL hU hV hKV
  have hG : F ≤ G := hFL.trans (hLD.trans inf_le_left)
  have h₁ := namedIntersection_congr (A := H) hKV
  have h₂ := bSet.bv_trans (le_top.trans (namedIntersection_comm H (namedRectUnion U V)))
    (namedIntersection_congr (A := namedRectUnion U V) (hFL.trans hH))
  have h₃ := bSet.bv_trans (Γ := F) (le_top.trans (namedIntersection_comm (namedRectUnion U V) (namedRectUnion A C)))
    (le_top.trans (namedRectUnion_inter A C U V))
  exact namedFiniteRectangleAlgebra_enter (fun p : Fin n × Fin m => namedEventIntersection (A p.1) (U p.2))
    (fun p : Fin n × Fin m => namedEventIntersection (C p.1) (V p.2))
    (hG.trans hσ) (hG.trans hτ)
    (fun p => namedEventIntersection_sigma (hG.trans hσ) (hFL.trans (hA p.1)) (hU p.2))
    (fun p => namedEventIntersection_sigma (hG.trans hτ) (hFL.trans (hC p.1)) (hV p.2))
    (bSet.bv_trans h₁ (bSet.bv_trans h₂ h₃))

theorem namedRectangleGenerators_subset_finite {G : B} {S X σ τ : bSet B}
    (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ) :
    G ≤ namedRectangleGenerators S X σ τ ⊆ᴮ namedFiniteRectangleAlgebra S X σ τ := by
  apply namedEvent_subset_of_mem
  intro H
  rw [namedRectangleGenerators_mem,inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro A
  rw [inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro C
  let D := G ⊓ ((H ∈ᴮ bSet.bv_powerset (bSet.prod S X)) ⊓
    (((A ∈ᴮ σ) ⊓ (C ∈ᴮ τ)) ⊓ (H =ᴮ bSet.prod A C)))
  have hDG : D ≤ G := inf_le_left
  have hA : D ≤ A ∈ᴮ σ := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))
  have hC : D ≤ C ∈ᴮ τ := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
  have hEq : D ≤ H =ᴮ bSet.prod A C := inf_le_right.trans (inf_le_right.trans inf_le_right)
  exact namedFiniteRectangleAlgebra_enter (fun _ : Fin 1 => A) (fun _ : Fin 1 => C)
    (hDG.trans hσ) (hDG.trans hτ) (fun _ => hA) (fun _ => hC)
    (bSet.bv_trans hEq (bSet.bv_symm (le_top.trans (namedRectUnion_singleton A C))))

/-- Genuine product Borel monotone-class extension. Membership of all
finite rectangle unions, together with complements and increasing
limits, covers every product Borel event in the model. -/
theorem namedProductBorel_subset_of_monotone_rectangles {G : B} {S X σ τ M : bSet B}
    (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ)
    (hM : G ≤ M ⊆ᴮ bSet.bv_powerset (bSet.prod S X))
    (hComp : G ≤ namedMonotoneComplementValue (bSet.prod S X) M)
    (hInc : G ≤ namedIncreasingClosureValue M)
    (hFinite : ∀ (D : B) (n : ℕ) (A C : Fin n → bSet B), D ≤ G →
      (∀ i, D ≤ A i ∈ᴮ σ) → (∀ i, D ≤ C i ∈ᴮ τ) → D ≤ namedRectUnion A C ∈ᴮ M) :
    G ≤ generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ) ⊆ᴮ M := by
  let Z := bSet.prod S X
  let A := namedFiniteRectangleAlgebra S X σ τ
  have hA : G ≤ A ⊆ᴮ bSet.bv_powerset Z := bSet.subset.mk_subset
  have hEmpty : G ≤ (∅ : bSet B) ∈ᴮ A :=
    namedFiniteRectangleAlgebra_enter (fun _ : Fin 0 => (∅ : bSet B)) (fun _ : Fin 0 => (∅ : bSet B))
      hσ hτ Fin.elim0 Fin.elim0 (bSet.bv_symm (le_top.trans (namedRectUnion_empty _ _)))
  have hAM : G ≤ A ⊆ᴮ M := by
    apply namedEvent_subset_of_mem
    intro H
    let D := G ⊓ (H ∈ᴮ A)
    apply namedFiniteRectangleAlgebra_cases (show D ≤ H ∈ᴮ A from inf_le_right)
    intro F n U V hFD hU hV hEq
    exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl
      (hFinite F n U V (hFD.trans inf_le_left) hU hV)
  have hMon := namedGeneratedBorel_subset_of_monotone_class hA hEmpty
    (namedFiniteRectangleAlgebra_complement hσ hτ) (namedFiniteRectangleAlgebra_intersection hσ hτ)
    hAM hM hComp hInc
  have hIn : G ≤ namedRectangleGenerators S X σ τ ⊆ᴮ generatedBorelName Z A :=
    (le_inf (namedRectangleGenerators_subset_finite hσ hτ) (generatedBorelName_contains hA)).trans bSet.subset_trans
  exact (le_inf (generatedBorelName_minimal hIn (le_top.trans (generatedBorelName_sigmaFamily _ _))) hMon).trans
    bSet.subset_trans

#print axioms namedFiniteRectangleAlgebra_complement
#print axioms namedFiniteRectangleAlgebra_intersection
#print axioms namedProductBorel_subset_of_monotone_rectangles
end A4CH

