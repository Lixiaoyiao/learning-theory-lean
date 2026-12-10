import A4CHBayesPrefixRiskUpper

/-! The Bayes high-score cover survives the actual split into atomic
training fibres and the diffuse prefix predictor. -/

open A4Borel A4SectionRisk Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedMissSubset_of_local_eq {Γ : B} {H G A C F : bSet B}
    (hHG : Γ ≤ H ⊆ᴮ G) (hEq : Γ ≤ A =ᴮ C)
    (hF : Γ ≤ namedRelativeComplement G C ⊆ᴮ F) :
    Γ ≤ namedRelativeComplement H A ⊆ᴮ F := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro x
  rw [← deduction,namedRelativeComplement_mem]
  let Δ := Γ ⊓ ((x ∈ᴮ H) ⊓ (x ∈ᴮ A)ᶜ)
  have hG : Δ ≤ x ∈ᴮ G := bSet.mem_of_mem_subset (inf_le_left.trans hHG) (inf_le_right.trans inf_le_left)
  have hC : Δ ≤ (x ∈ᴮ C)ᶜ := (le_inf (inf_le_left.trans hEq) (inf_le_right.trans inf_le_right)).trans
    (bSet.B_ext_neg (h := bSet.B_ext_mem_right) A C)
  have h : Γ ⊓ ((x ∈ᴮ H) ⊓ (x ∈ᴮ A)ᶜ) ≤ x ∈ᴮ namedRelativeComplement G C := by
    rw [namedRelativeComplement_mem]
    exact le_inf hG hC
  exact bSet.mem_of_mem_subset (inf_le_left.trans hF) h

theorem namedBayesMixed_goodHigh_miss {Γ : B} {d : ModelRiskCutNames B}
    {σ graph nulls testNull : bSet B} {a : ℚ} {targets : OmegaScoreIndex B → bSet B}
    {L : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing) σ graph nulls}
    (P : NamedBayesScorePackage L d.obsGraph d.labelGraph targets a)
    (At atomic : bSet B) (fallback : bSet B → bSet B)
    (hf : ∀ x y, (x =ᴮ y) ≤ fallback x =ᴮ fallback y)
    (targets_mem : ∀ i, Γ ≤ targets i ∈ᴮ d.targets)
    (hObs : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (he : Γ ≤ (∅ : bSet B) ∈ᴮ testNull) (he' : Γ ≤ (∅ : bSet B) ∈ᴮ d.testComplete)
    (i : OmegaScoreIndex B) (s : bSet B)
    (hAtomic : (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ At) ≤
      ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ ((F ∈ᴮ d.testComplete) ⊓
        (namedRelativeComplement (namedRelationSection d.testing (P.score.layers i).support s)
          (namedModelSuccessSection d atomic (targets i) s) ⊆ᴮ F))) :
    let rule := modelMixedRule d At atomic (namedBayesPrefixRule P fallback)
    Γ ⊓ (s ∈ᴮ d.training) ≤ ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ ((F ∈ᴮ d.testComplete) ⊓
      (namedRelativeComplement (namedRelationSection d.testing (namedBayesPrefixGoodHigh P i) s)
        (namedModelSuccessSection d rule (targets i) s) ⊆ᴮ F)) := by
  let diffuse := namedBayesPrefixRule P fallback
  let rule := modelMixedRule d At atomic diffuse
  let D := Γ ⊓ (s ∈ᴮ d.training)
  let e := s ∈ᴮ At
  let H := namedRelationSection d.testing (namedBayesPrefixGoodHigh P i) s
  let G := namedRelationSection d.testing (P.score.layers i).support s
  let W := namedModelSuccessSection d rule (targets i) s
  have hHG : (⊤ : B) ≤ H ⊆ᴮ G := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedRelationSection_mem,namedRelationSection_mem, namedBayesPrefixGoodHigh,namedRelativeComplement_mem]
    exact le_inf (inf_le_right.trans inf_le_left) (inf_le_right.trans (inf_le_right.trans inf_le_left))
  change D ≤ ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ ((F ∈ᴮ d.testComplete) ⊓ (namedRelativeComplement H W ⊆ᴮ F))
  have hSplit : D = (D ⊓ e) ⊔ (D ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [hSplit]
  apply sup_le
  · let C := namedModelSuccessSection d atomic (targets i) s
    have heq : D ⊓ e ≤ W =ᴮ C := namedModelSuccessSection_mixed_eq d At atomic diffuse (targets i) s true
      (inf_le_left.trans inf_le_right) inf_le_right
    refine (le_inf le_rfl hAtomic).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro F
    apply le_iSup_of_le F
    exact le_inf (inf_le_right.trans inf_le_left) (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
      (namedMissSubset_of_local_eq (le_top.trans hHG) (inf_le_left.trans heq)
        (inf_le_right.trans (inf_le_right.trans inf_le_right))))
  · let C := namedModelSuccessSection d diffuse (targets i) s
    have heq : D ⊓ eᶜ ≤ W =ᴮ C := namedModelSuccessSection_mixed_eq d At atomic diffuse (targets i) s false
      (inf_le_left.trans inf_le_right) inf_le_right
    have hHC : D ⊓ eᶜ ≤ H ⊆ᴮ C :=
      inf_le_left.trans (namedBayesPrefixGoodHigh_section_subset P fallback hf targets_mem hObs hLab i s)
    have hEmpty : D ⊓ eᶜ ≤ namedRelativeComplement H C ⊆ᴮ (∅ : bSet B) := by
      rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,namedRelativeComplement_mem]
      have hx : ((D ⊓ eᶜ) ⊓ ((x ∈ᴮ H) ⊓ (x ∈ᴮ C)ᶜ)) ≤ x ∈ᴮ C :=
        bSet.mem_of_mem_subset (inf_le_left.trans hHC) (inf_le_right.trans inf_le_left)
      exact ((le_inf hx (inf_le_right.trans inf_le_right)).trans_eq inf_compl_eq_bot).trans bot_le
    exact le_iSup_of_le ∅ (le_inf (inf_le_left.trans (inf_le_left.trans he)) (le_inf
      (inf_le_left.trans (inf_le_left.trans he'))
      (namedMissSubset_of_local_eq bSet.subset_self heq hEmpty)))

#print axioms namedBayesMixed_goodHigh_miss

end A4CH
