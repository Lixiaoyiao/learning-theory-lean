import A4CHNamedSigmaOps
import A4CHFiniteWeightedCuts

/-! Exact finite additivity on named events and restriction to selected
pieces of a named finite partition. -/

open A4BooleanReal A4Borel A4CodedNull Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The finite probability facts used by the Bayes comparison. They can
be applied to a completed test law on any given training condition. -/
structure NamedFiniteCutLaw (Γ : B) (X σ : bSet B) (μ : bSet B → bSet B) : Prop where
  sigma : Γ ≤ sigmaFamilyValue X σ
  typed : ∀ U : bSet B, Γ ⊓ (U ∈ᴮ σ) ≤ μ U ∈ᴮ roundedCutCarrier B
  nonnegative : ∀ U : bSet B, Γ ⊓ (U ∈ᴮ σ) ≤ checkedCut 0 ⊆ᴮ μ U
  bounded : ∀ U : bSet B, Γ ⊓ (U ∈ᴮ σ) ≤ μ U ⊆ᴮ checkedCut 1
  congr : ∀ U V : bSet B, Γ ⊓ (U =ᴮ V) ≤ μ U =ᴮ μ V
  empty : Γ ≤ μ ∅ =ᴮ checkedCut 0
  disjointAdd : ∀ U V : bSet B, Γ ⊓ ((U ∈ᴮ σ) ⊓ (V ∈ᴮ σ)) ⊓ namedDisjointValue U V ≤
    addCut (μ U) (μ V) =ᴮ μ (namedUnion₂ U V)

theorem NamedFiniteCutLaw.empty_mem {Γ : B} {X σ : bSet B} {μ : bSet B → bSet B}
    (h : NamedFiniteCutLaw Γ X σ μ) : Γ ≤ (∅ : bSet B) ∈ᴮ σ :=
  h.sigma.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))

def namedRelativeInter (X U V : bSet B) : bSet B :=
  namedRelativeComplement X (namedUnion₂ (namedRelativeComplement X U) (namedRelativeComplement X V))

theorem namedRelativeInter_mem (X U V z : bSet B) :
    (z ∈ᴮ namedRelativeInter X U V) = (z ∈ᴮ X) ⊓ ((z ∈ᴮ U) ⊓ (z ∈ᴮ V)) := by
  unfold namedRelativeInter
  simp only [namedRelativeComplement_mem,namedUnion₂_mem]
  rw [← inf_sup_left,compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq,compl_sup]
  simp only [compl_compl]

theorem namedRelativeInter_sigma {Γ : B} {X σ U V : bSet B}
    (hσ : Γ ≤ sigmaFamilyValue X σ) (hU : Γ ≤ U ∈ᴮ σ) (hV : Γ ≤ V ∈ᴮ σ) :
    Γ ≤ namedRelativeInter X U V ∈ᴮ σ :=
  namedRelativeComplement_sigma hσ
    (namedUnion₂_sigma hσ (namedRelativeComplement_sigma hσ hU) (namedRelativeComplement_sigma hσ hV))

theorem namedSet_eq_of_pointwise_iff {Γ : B} {U V : bSet B}
    (h : ∀ z, Γ ⊓ (z ∈ᴮ U) = Γ ⊓ (z ∈ᴮ V)) : Γ ≤ U =ᴮ V := by
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    exact le_iInf (fun z => deduction.mp ((h z).le.trans inf_le_right))
  · rw [bSet.subset_unfold']
    exact le_iInf (fun z => deduction.mp ((h z).ge.trans inf_le_right))

private def finiteNamedUnion : (n : ℕ) → (Fin n → bSet B) → bSet B
  | 0, _ => ∅
  | n+1, U => namedUnion₂ (U 0) (finiteNamedUnion n (U ∘ Fin.succ))

private theorem finiteNamedUnion_mem (n : ℕ) (U : Fin n → bSet B) (z : bSet B) :
    (z ∈ᴮ finiteNamedUnion n U) = ⨆ i, z ∈ᴮ U i := by
  induction n with
  | zero =>
    rw [finiteNamedUnion,iSup_of_empty]
    exact le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
  | succ n ih =>
    rw [finiteNamedUnion,namedUnion₂_mem,ih]
    exact le_antisymm
      (sup_le (le_iSup (fun i => z ∈ᴮ U i) 0)
        (iSup_le fun i : Fin n => le_iSup (fun k => z ∈ᴮ U k) i.succ))
      (iSup_le fun i => Fin.cases le_sup_left (fun j : Fin n => (le_iSup (fun k => z ∈ᴮ U k.succ) j).trans le_sup_right) i)

private theorem namedFiniteLaw_recursive {Γ : B} {X σ : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ X σ μ) (n : ℕ) (E : Fin n → bSet B)
    (hE : ∀ i, Γ ≤ E i ∈ᴮ σ) (hD : ∀ i j, i ≠ j → Γ ≤ namedDisjointValue (E i) (E j)) :
    (Γ ≤ finiteNamedUnion n E ∈ᴮ σ) ∧
      Γ ≤ μ (finiteNamedUnion n E) =ᴮ finiteCutSum n (fun i => μ (E i)) := by
  induction n with
  | zero => exact ⟨hμ.empty_mem,hμ.empty⟩
  | succ n ih =>
    let F (i : Fin n) := E i.succ
    obtain ⟨hs,he⟩ := ih F (fun i => hE i.succ)
      (fun i j hij => hD i.succ j.succ (fun he => hij (Fin.succ_injective _ he)))
    have hDisj : Γ ≤ namedDisjointValue (E 0) (finiteNamedUnion n F) := by
      apply le_iInf
      intro z
      rw [← deduction,finiteNamedUnion_mem,inf_iSup_eq',inf_iSup_eq']
      apply iSup_le
      intro i
      exact (le_inf (inf_le_left.trans ((hD 0 i.succ (Ne.symm (Fin.succ_ne_zero _))).trans (iInf_le _ z)))
        inf_le_right).trans bv_imp_elim
    have hadd := (le_inf (le_inf le_rfl (le_inf (hE 0) hs)) hDisj).trans (hμ.disjointAdd _ _)
    exact ⟨namedUnion₂_sigma hμ.sigma (hE 0) hs, bSet.bv_trans (bSet.bv_symm hadd) (addCut_congr bSet.bv_refl he)⟩

private theorem scaleCut_one_eq {Γ : B} {M : bSet B} (hM : Γ ≤ M ∈ᴮ roundedCutCarrier B) :
    Γ ≤ scaleCut 1 M =ᴮ M := by
  have hm : Γ ≤ M ⊆ᴮ modelRationalNameCarrier B :=
    (hM.trans_eq (roundedCutCarrier_mem M)).trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  have hs : Γ ≤ scaleCut 1 M ⊆ᴮ modelRationalNameCarrier B := by
    rw [scaleCut,if_pos (by norm_num : (0:ℚ) < 1)]
    exact le_top.trans (cutName_subset _)
  apply bSet.subset_ext (cutSubset_of_checked hs (fun q => ?_)) (cutSubset_of_checked hm (fun q => ?_))
  · rw [scaleCut_mem (by norm_num : (0:ℚ) < 1),div_one]
    exact inf_le_right
  · rw [scaleCut_mem (by norm_num : (0:ℚ) < 1),div_one]
    exact inf_le_right

/-- The mass of the union of selected disjoint pieces equals the finite
weighted sum with its actual zero/one selector coefficients. -/
theorem namedFiniteCutLaw_union_mask {Γ : B} {X σ : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ X σ μ) {F : Type} [Fintype F] (E : F → bSet B) (mask : F → Bool)
    (hE : ∀ i, Γ ≤ E i ∈ᴮ σ) (hD : ∀ i j, i ≠ j → Γ ≤ namedDisjointValue (E i) (E j)) :
    Γ ≤ μ (namedIndexedUnion (fun i => if mask i then E i else ∅)) =ᴮ
      finiteWeightedCut (fun i => if mask i then 1 else 0) (fun i => μ (E i)) := by
  let e := (Fintype.equivFin F).symm
  let sel (i : F) := if mask i then E i else ∅
  let sel' (i : Fin (Fintype.card F)) := sel (e i)
  have hs (i : Fin (Fintype.card F)) : Γ ≤ sel' i ∈ᴮ σ := by
    unfold sel' sel
    by_cases hi : mask (e i) = true
    · rw [if_pos hi]; exact hE _
    · rw [if_neg hi]; exact hμ.empty_mem
  have hd (i j : Fin (Fintype.card F)) (hij : i ≠ j) : Γ ≤ namedDisjointValue (sel' i) (sel' j) := by
    unfold sel' sel
    by_cases hi : mask (e i) = true <;> by_cases hj : mask (e j) = true
    · rw [if_pos hi,if_pos hj]
      exact hD _ _ (e.injective.ne hij)
    · rw [if_pos hi,if_neg hj]
      exact le_iInf (fun z => deduction.mp (bSet.bot_of_mem_empty (inf_le_right.trans inf_le_right)))
    · rw [if_neg hi,if_pos hj]
      exact le_iInf (fun z => deduction.mp (bSet.bot_of_mem_empty (inf_le_right.trans inf_le_left)))
    · rw [if_neg hi,if_neg hj]
      exact le_iInf (fun z => deduction.mp (bSet.bot_of_mem_empty (inf_le_right.trans inf_le_right)))
  have hEq : Γ ≤ namedIndexedUnion sel =ᴮ finiteNamedUnion (Fintype.card F) sel' := by
    apply namedSet_eq_of_pointwise_iff
    intro z
    rw [namedIndexedUnion_mem,finiteNamedUnion_mem]
    exact congrArg (fun a : B => Γ ⊓ a) (e.iSup_comp (g := fun i => z ∈ᴮ sel i)).symm
  have hScale (i : Fin (Fintype.card F)) : Γ ≤ μ (sel' i) =ᴮ
      scaleCut (if mask (e i) then 1 else 0) (μ (E (e i))) := by
    unfold sel' sel
    by_cases hi : mask (e i) = true
    · rw [if_pos hi,if_pos hi]
      exact bSet.bv_symm (scaleCut_one_eq ((le_inf le_rfl (hE _)).trans (hμ.typed _)))
    · rw [if_neg hi,if_neg hi]
      exact hμ.empty
  exact bSet.bv_trans ((le_inf le_rfl hEq).trans (hμ.congr _ _))
    (bSet.bv_trans (namedFiniteLaw_recursive hμ _ sel' hs hd).2 (finiteCutSum_congr _ _ _ hScale))

#print axioms namedRelativeInter_mem
#print axioms namedFiniteCutLaw_union_mask

end A4CH
