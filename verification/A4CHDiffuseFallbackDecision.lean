import A4CHDiffuseFallbackRule

/-! The fallback for the exact section-risk decision key reads only
the training tuple, through an actual named projection. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def decisionProjection (q s : bSet B) : B :=
  ⨆ x : bSet B, ⨆ a : bSet B, q =ᴮ bSet.pair (bSet.pair s x) a

private theorem decisionProjection_key_ext (s : bSet B) : bSet.B_ext (fun q => decisionProjection q s) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_bv_eq_left))

private theorem decisionProjection_train_ext (q : bSet B) : bSet.B_ext (decisionProjection q) :=
  bSet.B_ext_iSup (h := fun x => bSet.B_ext_iSup (h := fun a => bSet.B_ext_term
    (fun p => q =ᴮ p) (fun s => bSet.pair (bSet.pair s x) a) bSet.B_ext_bv_eq_right
    (fun h => bSet.pair_congr (bSet.pair_congr h bSet.bv_refl) bSet.bv_refl)))

private theorem decisionProjection_unique {Γ : B} {q s t : bSet B}
    (hs : Γ ≤ decisionProjection q s) (ht : Γ ≤ decisionProjection q t) : Γ ≤ s =ᴮ t := by
  refine (le_inf hs ht).trans ?_
  unfold decisionProjection
  simp only [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro u
  apply iSup_le
  intro b
  apply iSup_le
  intro x
  apply iSup_le
  intro a
  exact (bSet.bv_trans (bSet.bv_symm inf_le_left) inf_le_right).trans
    (bSet.eq_of_eq_pair_left.trans bSet.eq_of_eq_pair_left)

private theorem exists_decisionTrainingProjection {Γ : B} (S X A : bSet B) :
    ∃ f : bSet B → bSet B, (∀ q r, (q =ᴮ r) ≤ f q =ᴮ f r) ∧
      (∀ q, Γ ⊓ (q ∈ᴮ bSet.prod (bSet.prod S X) A) ≤ f q ∈ᴮ S) ∧
      ∀ s x a, Γ ⊓ ((s ∈ᴮ S) ⊓ (x ∈ᴮ X) ⊓ (a ∈ᴮ A)) ≤
        f (bSet.pair (bSet.pair s x) a) =ᴮ s := by
  let D := bSet.prod (bSet.prod S X) A
  let G := namedPairRelation D S decisionProjection
  have hM (q s : bSet B) : (bSet.pair q s ∈ᴮ G) = ((q ∈ᴮ D) ⊓ (s ∈ᴮ S)) ⊓ decisionProjection q s :=
    namedPairRelation_mem D S _ decisionProjection_key_ext decisionProjection_train_ext q s
  have hF : Γ ≤ bSet.is_func' D S G := by
    apply le_inf
    · apply le_iInf
      intro q
      apply le_iInf
      intro r
      apply le_iInf
      intro s
      apply le_iInf
      intro t
      rw [← deduction,← deduction,hM,hM]
      apply decisionProjection_unique (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
      exact (le_inf (bSet.bv_symm inf_le_right) (inf_le_left.trans (inf_le_right.trans
        (inf_le_right.trans inf_le_right)))).trans (decisionProjection_key_ext t r q)
    · apply le_iInf
      intro q
      rw [← deduction]
      let Δ := Γ ⊓ (q ∈ᴮ D)
      obtain ⟨p,hp,a,_,hEq⟩ := bSet.mem_prod_iff₂.mp (show Δ ≤ q ∈ᴮ D from inf_le_right)
      obtain ⟨s,hs,x,_,hPair⟩ := bSet.mem_prod_iff₂.mp hp
      apply le_iSup_of_le s
      rw [hM]
      exact le_inf hs (le_inf (le_inf inf_le_right hs)
        (le_iSup_of_le x (le_iSup_of_le a (bSet.bv_trans hEq (bSet.pair_congr hPair bSet.bv_refl)))))
  obtain ⟨f,hCong,hf⟩ := exists_guardedLookup (default := ∅) hF
  refine ⟨f,hCong,fun q => (hf q).trans inf_le_left,fun s x a => ?_⟩
  let q := bSet.pair (bSet.pair s x) a
  have hD : Γ ⊓ ((s ∈ᴮ S) ⊓ (x ∈ᴮ X) ⊓ (a ∈ᴮ A)) ≤ q ∈ᴮ D :=
    bSet.prod_mem (bSet.prod_mem (inf_le_right.trans (inf_le_left.trans inf_le_left))
      (inf_le_right.trans (inf_le_left.trans inf_le_right))) (inf_le_right.trans inf_le_right)
  have hP := (le_inf inf_le_left hD).trans ((hf q).trans inf_le_right)
  rw [hM] at hP
  exact decisionProjection_unique (hP.trans inf_le_right) (le_iSup_of_le x (le_iSup_of_le a bSet.bv_refl))

theorem exists_namedDiffuseDecisionFallback {Γ : B} (S X A Y atoms embed default : bSet B) (n : ℕ)
    (hTrain : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ S) ⟹ bSet.is_func s)
    (hEmbed : Γ ≤ bSet.is_func' X Y embed) (hD : Γ ≤ default ∈ᴮ Y) :
    ∃ f : bSet B → bSet B, (∀ q r, (q =ᴮ r) ≤ f q =ᴮ f r) ∧
      (Γ ≤ ⨅ q : bSet B, (q ∈ᴮ bSet.prod (bSet.prod S X) A) ⟹ (f q ∈ᴮ Y)) ∧
      ∀ s x a, Γ ⊓ ((s ∈ᴮ S) ⊓ (x ∈ᴮ X) ⊓ (a ∈ᴮ A)) ≤
        diffuseFallbackValue X atoms embed default s (f (bSet.pair (bSet.pair s x) a)) n := by
  obtain ⟨g,hG,hDom,hProj⟩ := exists_decisionTrainingProjection (Γ := Γ) S X A
  obtain ⟨h,hh,hEval⟩ := exists_namedDiffuseFallback S X Y atoms embed default n hTrain hEmbed hD
  refine ⟨fun q => h (g q),fun q r => (hG q r).trans (hh _ _),?_,fun s x a => ?_⟩
  · apply le_iInf
    intro q
    rw [← deduction]
    exact ((le_inf inf_le_left (hDom q)).trans (hEval (g q))).trans inf_le_left
  · let Δ := Γ ⊓ ((s ∈ᴮ S) ⊓ (x ∈ᴮ X) ⊓ (a ∈ᴮ A))
    let q := bSet.pair (bSet.pair s x) a
    have hDomQ : Δ ≤ q ∈ᴮ bSet.prod (bSet.prod S X) A :=
      bSet.prod_mem (bSet.prod_mem (inf_le_right.trans (inf_le_left.trans inf_le_left))
        (inf_le_right.trans (inf_le_left.trans inf_le_right))) (inf_le_right.trans inf_le_right)
    have hv : Δ ≤ diffuseFallbackValue X atoms embed default (g q) (h (g q)) n :=
      (le_inf inf_le_left ((le_inf inf_le_left hDomQ).trans (hDom q))).trans ((hEval (g q)).trans inf_le_right)
    exact (le_inf (hProj s x a) hv).trans
      (diffuseFallbackValue_ext_training X atoms embed default (h (g q)) n (g q) s)

#print axioms exists_namedDiffuseDecisionFallback

end A4CH
