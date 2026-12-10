import A4CHNamedScorePairFailure
import A4CHNamedOmegaPrefixNull
import A4CHPrefixMajorityConull

/-! Pointwise identification of an incompatible record for the prefix
rule with the actual measurable pair exception on the common base space. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem cond_inf {G a b c d : B} (h₁ : G ⊓ a = G ⊓ c) (h₂ : G ⊓ b = G ⊓ d) :
    G ⊓ (a ⊓ b) = G ⊓ (c ⊓ d) := by
  calc
    _ = (G ⊓ a) ⊓ (G ⊓ b) := by ac_rfl
    _ = (G ⊓ c) ⊓ (G ⊓ d) := by rw [h₁,h₂]
    _ = _ := by ac_rfl

private theorem cond_sup {G a b c d : B} (h₁ : G ⊓ a = G ⊓ c) (h₂ : G ⊓ b = G ⊓ d) :
    G ⊓ (a ⊔ b) = G ⊓ (c ⊔ d) := by
  simp only [inf_sup_left,h₁,h₂]

private theorem cond_compl {G a b : B} (h : G ⊓ a = G ⊓ b) :
    G ⊓ aᶜ = G ⊓ bᶜ := by
  have he (x : B) : G ⊓ (G ⊓ x)ᶜ = G ⊓ xᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← he a,← he b,h]

/-- The two lookup cells and the two score lookups determine exactly
whether an observation/label record is in the named pair exception. -/
theorem prefixIncompatibility_eq_namedScorePairFailure_on {G : B}
    (E H L i j q y z Ceq Cne H₁ H₂ : bSet B)
    (hEq : G ⊓ ((bSet.pair j q ∈ᴮ E) ⊓ (bSet.pair (bSet.pair j q) y ∈ᴮ L)) =
      G ⊓ (z ∈ᴮ Ceq))
    (hNe : G ⊓ ((bSet.pair j q ∈ᴮ E) ⊓ (bSet.pair (bSet.pair j q) y ∈ᴮ L)ᶜ) =
      G ⊓ (z ∈ᴮ Cne))
    (h₁ : G ⊓ (bSet.pair i q ∈ᴮ H) = G ⊓ (z ∈ᴮ H₁))
    (h₂ : G ⊓ (bSet.pair j q ∈ᴮ H) = G ⊓ (z ∈ᴮ H₂)) :
    G ⊓ (prefixScorePairCompatible E H L i j q y)ᶜ =
      G ⊓ (z ∈ᴮ namedScorePairFailure Ceq Cne H₁ H₂) := by
  let e := bSet.pair j q ∈ᴮ E
  let l := bSet.pair (bSet.pair j q) y ∈ᴮ L
  let a := bSet.pair i q ∈ᴮ H
  let b := bSet.pair j q ∈ᴮ H
  have he : (prefixScorePairCompatible E H L i j q y)ᶜ =
      (((e ⊓ l) ⊓ (a ⊓ bᶜ)) ⊔ ((e ⊓ l) ⊓ (b ⊓ aᶜ))) ⊔
        ((e ⊓ lᶜ) ⊓ (a ⊓ b)) := by
    change (((e ⊓ l) ⟹ biimp a b) ⊓ ((e ⊓ a ⊓ b) ⟹ l))ᶜ = _
    simp only [biimp,_root_.imp,compl_inf,compl_sup,compl_compl]
    rw [inf_sup_left]
    ac_rfl
  rw [he,namedScorePairFailure_mem]
  exact cond_sup
    (cond_sup (cond_inf hEq (cond_inf h₁ (cond_compl h₂))) (cond_inf hEq (cond_inf h₂ (cond_compl h₁))))
    (cond_inf hNe (cond_inf h₁ h₂))

/-- Absence from the actual common-space prefix exception prevents
incompatibility for the specified predecessor's observed record. -/
theorem prefixCompatible_of_not_namedOmegaScoreTable_exception {G : B} {X i j q y z E H L : bSet B}
    (bad : (omegaOne : bSet B).type → bSet B) (k : (omegaOne : bSet B).type)
    (hj : G ≤ j ∈ᴮ i) (hk : G ≤ j =ᴮ (omegaOne : bSet B).func k)
    (hz : G ≤ z ∈ᴮ X)
    (hGood : G ≤ (z ∈ᴮ namedBadUnion X i (namedOmegaScoreTable bad))ᶜ)
    (hPair : G ⊓ (prefixScorePairCompatible E H L i j q y)ᶜ = G ⊓ (z ∈ᴮ bad k)) :
    G ≤ prefixScorePairCompatible E H L i j q y := by
  rw [← compl_compl (prefixScorePairCompatible E H L i j q y),le_compl_iff_disjoint_right,
    disjoint_iff_inf_le,hPair]
  have hLook := namedOmegaScoreTable_lookup_on bad j k z hk
  have hAt : G ⊓ (z ∈ᴮ bad k) ≤ z ∈ᴮ namedBadUnion X i (namedOmegaScoreTable bad) :=
    namedOmegaScoreTable_prefix_contains bad (inf_le_left.trans hz) (inf_le_left.trans hj)
      (hLook.symm.le.trans inf_le_right)
  exact (le_inf hAt (inf_le_left.trans hGood)).trans inf_compl_eq_bot.le

private theorem prefixScorePairCompatible_label_ext (E H L i j q : bSet B) :
    bSet.B_ext (fun y => prefixScorePairCompatible E H L i j q y) := by
  unfold prefixScorePairCompatible
  exact bSet.B_ext_inf
    (bSet.B_ext_imp (h₁ := bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)
      (h₂ := bSet.B_ext_const))
    (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_pair_mem_right))

/-- Knowing compatibility at the actual label suffices to discharge the
prefix predictor's complete exceptional-set premise. -/
theorem not_namedPrefixIncompatibilityUnion_of_compatible {G : B} {U D Y E H L i q y : bSet B}
    (hLabel : G ≤ bSet.is_func L) (hy : G ≤ bSet.pair (bSet.pair i q) y ∈ᴮ L)
    (hCompat : ∀ j : bSet B, G ⊓ (j ∈ᴮ i) ≤ prefixScorePairCompatible E H L i j q y) :
    G ≤ (q ∈ᴮ namedBadUnion D i (namedPrefixIncompatibility U D Y E H L i))ᶜ := by
  have hAt (j : bSet B) : ((G ⊓ (j ∈ᴮ i)) ⊓ (bSet.pair j q ∈ᴮ namedPrefixIncompatibility U D Y E H L i)) ≤ ⊥ := by
    rw [namedPrefixIncompatibility_pair,inf_iSup_eq',inf_iSup_eq']
    apply iSup_le
    intro v
    let A : B := (G ⊓ (j ∈ᴮ i)) ⊓ (((j ∈ᴮ U) ⊓ (q ∈ᴮ D)) ⊓
      (((v ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair i q) v ∈ᴮ L)) ⊓ (prefixScorePairCompatible E H L i j q v)ᶜ))
    change A ≤ ⊥
    have hG : A ≤ G := inf_le_left.trans inf_le_left
    have hEq : A ≤ y =ᴮ v := bSet.eq_of_is_func_of_eq (hG.trans hLabel) bSet.bv_refl (hG.trans hy)
      (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
    have hOK := (le_inf hEq (inf_le_left.trans (hCompat j))).trans
      (prefixScorePairCompatible_label_ext E H L i j q y v)
    exact (le_inf hOK (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le,namedBadUnion_mem,inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro j
  exact (le_inf (le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans inf_le_left)))
    (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans (hAt j)

#print axioms prefixIncompatibility_eq_namedScorePairFailure_on
#print axioms prefixCompatible_of_not_namedOmegaScoreTable_exception
#print axioms not_namedPrefixIncompatibilityUnion_of_compatible
end A4CH

