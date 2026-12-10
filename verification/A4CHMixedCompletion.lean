import A4CHNamedCompletion

/-! Completing a mixed training event uses countability on the atomic
branch and the measured proxy plus null modifications on the diffuse branch. -/

open Lattice A4Borel A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem ctx_trim {Γ p q : B} (h : Γ ≤ p) : Γ ⊓ (p ⊓ q) = Γ ⊓ q := by
  rw [← inf_assoc,inf_eq_left.mpr h]

private theorem ctx_erase {Γ p q : B} (h : Γ ≤ pᶜ) : Γ ⊓ (p ⊓ q) = ⊥ := by
  rw [← inf_assoc]
  have hz : Γ ⊓ p = ⊥ := bot_unique ((le_inf inf_le_right (inf_le_left.trans h)).trans_eq inf_compl_eq_bot)
  rw [hz,bot_inf_eq]

private theorem ctx_biimp_eq {Γ p q : B} : Γ ≤ biimp p q ↔ Γ ⊓ p = Γ ⊓ q := by
  constructor
  · intro h
    exact le_antisymm (le_inf inf_le_left (deduction.mpr (h.trans biimp_mp)))
      (le_inf inf_le_left (deduction.mpr (h.trans biimp_mpr)))
  · intro h
    exact le_inf (deduction.mp (h.le.trans inf_le_right)) (deduction.mp (h.ge.trans inf_le_right))

private theorem ctx_smaller {Γ Δ p q : B} (h : Δ ≤ Γ) (he : Γ ⊓ p = Γ ⊓ q) :
    Δ ⊓ p = Δ ⊓ q := by
  have h' (a : B) : Δ ⊓ (Γ ⊓ a) = Δ ⊓ a := ctx_trim h
  rw [← h' p,← h' q,he]

private theorem ctx_split {Γ p c d : B}
    (h₁ : (Γ ⊓ p) ⊓ c = (Γ ⊓ p) ⊓ d)
    (h₂ : (Γ ⊓ pᶜ) ⊓ c = (Γ ⊓ pᶜ) ⊓ d) : Γ ⊓ c = Γ ⊓ d := by
  have hs : Γ = (Γ ⊓ p) ⊔ (Γ ⊓ pᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  conv_lhs => rw [hs,inf_sup_right,h₁,h₂]
  rw [← inf_sup_right,← hs]

private theorem subset_relativeMeet {Γ : B} (X P Q : bSet B) :
    Γ ≤ namedRelativeMeet X P Q ⊆ᴮ Q := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro x
  rw [← deduction,namedRelativeMeet_mem]
  exact inf_le_right.trans (inf_le_right.trans inf_le_right)

private theorem typed_relativeMeet {Γ : B} (X P Q : bSet B) :
    Γ ≤ namedRelativeMeet X P Q ⊆ᴮ X := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro x
  rw [← deduction,namedRelativeMeet_mem]
  exact inf_le_right.trans inf_le_left

/-- The unknown atomic part of an actual event is measurable by internal
countability. The diffuse portion is replaced by a completed named
proxy on the good records, then both branches use one null correction. -/
theorem namedCompletedFamily_mix_countable {Γ : B} {X S N At P V E : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S) (hN : Γ ≤ sigmaIdealClosureValue N)
    (hAt : Γ ≤ At ⊆ᴮ X) (hCount : Γ ≤ bSet.injects_into At bSet.omega)
    (hSingle : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ X) ⟹ (({s} : bSet B) ∈ᴮ S))
    (hP : Γ ≤ P ⊆ᴮ X) (hV : Γ ≤ V ∈ᴮ namedCompletedFamily X S N)
    (hE : Γ ≤ E ∈ᴮ N)
    (hAgree : Γ ≤ ⨅ s : bSet B, (((s ∈ᴮ X) ⊓ (s ∈ᴮ At)ᶜ) ⊓ (s ∈ᴮ E)ᶜ) ⟹
      biimp (s ∈ᴮ P) (s ∈ᴮ V)) :
    Γ ≤ P ∈ᴮ namedCompletedFamily X S N := by
  let A := namedRelativeMeet X P At
  have hAC : Γ ≤ bSet.injects_into A bSet.omega :=
    bSet.injects_into_trans (bSet.injects_into_of_subset (subset_relativeMeet X P At)) hCount
  have hAM := countableNamedSubset_sigma hS (typed_relativeMeet X P At) hAC hSingle
  have hAtM := countableNamedSubset_sigma hS hAt hCount hSingle
  rw [namedCompletedFamily_mem] at hV ⊢
  have h2 (P F : bSet B) : bSet.B_ext (fun Q => namedAgreesOff P Q F) :=
    bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
      (h₂ := bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right))
        (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))))
  obtain ⟨Q,hQ⟩ := bSet.exists_convert (hV.trans inf_le_right)
    (bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iSup (h := fun F =>
      bSet.B_ext_inf bSet.B_ext_const (h2 V F))))
  obtain ⟨F,hF⟩ := bSet.exists_convert (hQ.trans inf_le_right)
    (bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_neg (h := bSet.B_ext_mem_right)) (h₂ := bSet.B_ext_const))))
  let C := namedRelativeMeet X Q (namedRelativeComplement X At)
  let W := namedUnion₂ A C
  have hCM := namedRelativeMeet_sigma hS (hQ.trans inf_le_left) (namedRelativeComplement_sigma hS hAtM)
  have hWM := namedUnion₂_sigma hS hAM hCM
  refine le_inf (bSet.bv_powerset_spec.mp hP)
    (le_iSup_of_le W (le_inf hWM (le_iSup_of_le (namedUnion₂ E F)
      (le_inf (namedUnion₂_null hN hE (hF.trans inf_le_left)) ?_))))
  apply le_iInf
  intro s
  rw [← deduction,namedUnion₂_mem,compl_sup,ctx_biimp_eq,namedUnion₂_mem,namedRelativeMeet_mem,namedRelativeMeet_mem,
    namedRelativeComplement_mem]
  let Δ := Γ ⊓ ((s ∈ᴮ E)ᶜ ⊓ (s ∈ᴮ F)ᶜ)
  let x := s ∈ᴮ X
  let a := s ∈ᴮ At
  let p := s ∈ᴮ P
  let q := s ∈ᴮ Q
  let v := s ∈ᴮ V
  change Δ ⊓ p = Δ ⊓ ((x ⊓ (p ⊓ a)) ⊔ (x ⊓ (q ⊓ (x ⊓ aᶜ))))
  apply ctx_split (p := x)
  · apply ctx_split (p := a)
    · let Θ := (Δ ⊓ x) ⊓ a
      have hx : Θ ≤ x := inf_le_left.trans inf_le_right
      have ha : Θ ≤ a := inf_le_right
      have hn : Θ ≤ (x ⊓ aᶜ)ᶜ := ha.trans (by
        rw [compl_inf,compl_compl]
        exact le_sup_right)
      change Θ ⊓ p = _
      rw [inf_sup_left,ctx_trim hx,inf_comm p a,ctx_trim ha,ctx_trim hx,
        inf_comm q (x ⊓ aᶜ),ctx_erase hn,sup_bot_eq]
    · let Θ := (Δ ⊓ x) ⊓ aᶜ
      have hx : Θ ≤ x := inf_le_left.trans inf_le_right
      have ha : Θ ≤ aᶜ := inf_le_right
      have hΓ : Θ ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
      have hE' : Θ ≤ (s ∈ᴮ E)ᶜ := inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_left))
      have hF' : Θ ≤ (s ∈ᴮ F)ᶜ := inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_right))
      have hpv : Θ ⊓ p = Θ ⊓ v := ctx_biimp_eq.mp
        ((le_inf (hΓ.trans (hAgree.trans (iInf_le _ s))) (le_inf (le_inf hx ha) hE')).trans bv_imp_elim)
      have hvq : Θ ⊓ v = Θ ⊓ q := ctx_biimp_eq.mp
        ((le_inf (hΓ.trans ((hF.trans inf_le_right).trans (iInf_le _ s))) hF').trans bv_imp_elim)
      change Θ ⊓ p = _
      rw [inf_sup_left,ctx_trim hx,inf_comm p a,ctx_erase ha,bot_sup_eq,ctx_trim hx,
        inf_comm q (x ⊓ aᶜ),ctx_trim (le_inf hx ha)]
      exact hpv.trans hvq
  · let Θ := Δ ⊓ xᶜ
    have hpx : Θ ⊓ p ≤ x := bSet.mem_of_mem_subset
      (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hP))) inf_le_right
    have hpn : Θ ⊓ p ≤ xᶜ := inf_le_left.trans inf_le_right
    change Θ ⊓ p = _
    rw [bot_unique ((le_inf hpx hpn).trans_eq inf_compl_eq_bot),inf_sup_left,ctx_erase (show Θ ≤ xᶜ from inf_le_right),
      ctx_erase (show Θ ≤ xᶜ from inf_le_right),sup_bot_eq]

#print axioms namedCompletedFamily_mix_countable

end A4CH
