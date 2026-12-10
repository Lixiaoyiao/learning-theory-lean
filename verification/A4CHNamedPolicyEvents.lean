import A4CHNamedBayesPatterns

/-! Measurable success events of a finite policy on its entire target
class. At each path the policy can put mass only on labels supplied by
its finite training support, and all agreeing targets share that mass. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedSet_eq_of_mem {Γ : B} {A D : bSet B}
    (h : ∀ z : bSet B, Γ ⊓ (z ∈ᴮ A) = Γ ⊓ (z ∈ᴮ D)) :
    Γ ≤ A =ᴮ D := by
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    exact le_iInf fun z => deduction.mp ((h z).le.trans inf_le_right)
  · rw [bSet.subset_unfold']
    exact le_iInf fun z => deduction.mp ((h z).ge.trans inf_le_right)

theorem namedFiniteUnion_sigma {T : Type} [Fintype T] {Γ : B} {X S : bSet B}
    (f : T → bSet B) (hS : Γ ≤ sigmaFamilyValue X S) (hf : ∀ t, Γ ≤ f t ∈ᴮ S) :
    Γ ≤ namedIndexedUnion f ∈ᴮ S := by
  let e := Fintype.equivFin T
  let g (n : ℕ) := if h : n < Fintype.card T then f (e.symm ⟨n,h⟩) else ∅
  have hg (n : ℕ) : Γ ≤ g n ∈ᴮ S := by
    by_cases hn : n < Fintype.card T
    · simpa only [g,dif_pos hn] using hf (e.symm ⟨n,hn⟩)
    · simpa only [g,dif_neg hn] using hS.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have he : Γ ≤ namedIndexedUnion g =ᴮ namedIndexedUnion f := by
    apply namedSet_eq_of_mem
    intro z
    simp only [namedIndexedUnion_mem]
    apply congrArg (Γ ⊓ ·)
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hn : n < Fintype.card T
      · unfold g
        rw [dif_pos hn]
        exact le_iSup (fun t : T => (z ∈ᴮ f t)) (e.symm ⟨n,hn⟩)
      · unfold g
        rw [dif_neg hn]
        exact (bSet.bot_of_mem_empty le_rfl).trans bot_le
    · apply iSup_le
      intro t
      apply le_iSup_of_le (e t).val
      unfold g
      rw [dif_pos (e t).isLt]
      change (z ∈ᴮ f t) ≤ (z ∈ᴮ f (e.symm (e t)))
      rw [Equiv.symm_apply_apply]
  exact bSet.mem_congr he bSet.bv_refl (namedIndexedUnion_sigma g hS hg)

def namedIntersect (Z A D : bSet B) : bSet B :=
  namedRelativeComplement Z (namedUnion₂ (namedRelativeComplement Z A) (namedRelativeComplement Z D))

theorem namedIntersect_mem (Z A D z : bSet B) :
    (z ∈ᴮ namedIntersect Z A D) = (z ∈ᴮ Z) ⊓ (z ∈ᴮ A) ⊓ (z ∈ᴮ D) := by
  simp only [namedIntersect,namedRelativeComplement_mem,namedUnion₂_mem,compl_sup,compl_inf,compl_compl]
  let s := (z ∈ᴮ Z)
  have absorb (t : B) : s ⊓ (sᶜ ⊔ t) = s ⊓ t := by
    rw [inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  change s ⊓ ((sᶜ ⊔ (z ∈ᴮ A)) ⊓ (sᶜ ⊔ (z ∈ᴮ D))) = _
  rw [← inf_assoc,absorb,inf_right_comm s,absorb,inf_right_comm s]

theorem namedIntersect_sigma {Γ : B} {Z S A D : bSet B} (hS : Γ ≤ sigmaFamilyValue Z S)
    (hA : Γ ≤ A ∈ᴮ S) (hD : Γ ≤ D ∈ᴮ S) : Γ ≤ namedIntersect Z A D ∈ᴮ S :=
  namedRelativeComplement_sigma hS
    (namedUnion₂_sigma hS (namedRelativeComplement_sigma hS hA) (namedRelativeComplement_sigma hS hD))

theorem graphAgreementValue_symm (g a b z : bSet B) :
    graphAgreementValue g a b z = graphAgreementValue g b a z := by
  unfold graphAgreementValue
  exact iSup_congr (fun _ => inf_comm ..)

theorem graphAgreementValue_trans {Γ : B} (g a b c z : bSet B) (hFun : Γ ≤ bSet.is_func g)
    (h₁ : Γ ≤ graphAgreementValue g a b z) (h₂ : Γ ≤ graphAgreementValue g b c z) :
    Γ ≤ graphAgreementValue g a c z := by
  refine (le_inf le_rfl (le_inf h₁ h₂)).trans ?_
  unfold graphAgreementValue
  rw [iSup_inf_eq']
  simp only [inf_iSup_eq']
  apply iSup_le
  intro u
  apply iSup_le
  intro v
  let S (t y : bSet B) := (bSet.pair (bSet.pair t z) y ∈ᴮ g)
  let Δ := Γ ⊓ ((S a u ⊓ S b u) ⊓ (S b v ⊓ S c v))
  have hEq : Δ ≤ u =ᴮ v :=
    bSet.eq_of_is_func_of_eq (inf_le_left.trans hFun) bSet.bv_refl
      (inf_le_right.trans (inf_le_left.trans inf_le_right))
      (inf_le_right.trans (inf_le_right.trans inf_le_left))
  refine le_iSup_of_le u (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left)) ?_)
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm hEq)) bSet.bv_refl
    (inf_le_right.trans (inf_le_right.trans inf_le_right))

abbrev PatternPolicy (T : Type) := BayesPattern T → (T → Bool) → T

def namedPolicySuccess {T : Type} (Z obs lab : bSet B) (target : T → bSet B)
    (policy : PatternPolicy T) (h : bSet B) : bSet B :=
  namedIndexedUnion (fun q : BayesPattern T × T =>
    namedIntersect Z (namedBayesPattern Z obs lab target q.1)
      (namedIntersect Z (graphAgreementEvent Z obs h (target q.2))
        (graphAgreementEvent Z lab h (target (policy q.1 (q.1.1 q.2))))))

theorem namedPolicySuccess_sigma {T : Type} [Fintype T] {Γ : B} {Z S obs lab : bSet B}
    (target : T → bSet B) (policy : PatternPolicy T) (h : bSet B)
    (hS : Γ ≤ sigmaFamilyValue Z S)
    (hObs : ∀ i j, Γ ≤ graphAgreementEvent Z obs (target i) (target j) ∈ᴮ S)
    (hLab : ∀ i j, Γ ≤ graphAgreementEvent Z lab (target i) (target j) ∈ᴮ S)
    (hhObs : ∀ i, Γ ≤ graphAgreementEvent Z obs h (target i) ∈ᴮ S)
    (hhLab : ∀ i, Γ ≤ graphAgreementEvent Z lab h (target i) ∈ᴮ S) :
    Γ ≤ namedPolicySuccess Z obs lab target policy h ∈ᴮ S := by
  apply namedFiniteUnion_sigma _ hS
  intro q
  exact namedIntersect_sigma hS (namedBayesPattern_sigma target q.1 hS hObs hLab)
    (namedIntersect_sigma hS (hhObs q.2) (hhLab (policy q.1 (q.1.1 q.2))))

theorem namedPolicySuccess_mem {T : Type} (Z obs lab : bSet B) (target : T → bSet B)
    (policy : PatternPolicy T) (h z : bSet B) :
    (z ∈ᴮ namedPolicySuccess Z obs lab target policy h) =
      ⨆ q : BayesPattern T × T, (z ∈ᴮ namedBayesPattern Z obs lab target q.1) ⊓
        (graphAgreementValue obs h (target q.2) z ⊓ graphAgreementValue lab h (target (policy q.1 (q.1.1 q.2))) z) := by
  rw [namedPolicySuccess,namedIndexedUnion_mem]
  apply iSup_congr
  intro q
  rw [namedIntersect_mem,namedIntersect_mem,graphAgreementEvent_mem,graphAgreementEvent_mem]
  let u := (z ∈ᴮ Z)
  let v := (z ∈ᴮ namedBayesPattern Z obs lab target q.1)
  have hv : v ≤ u := (namedFiniteBooleanCell_mem Z _ _ z).le.trans inf_le_left
  exact le_antisymm
    (le_inf ((inf_le_left.trans inf_le_right)) (le_inf
      (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))
      (inf_le_right.trans (inf_le_right.trans inf_le_right))))
    (le_inf (le_inf (inf_le_left.trans hv) inf_le_left)
      (le_inf (le_inf (inf_le_left.trans hv) (le_inf (inf_le_left.trans hv) (inf_le_right.trans inf_le_left)))
        (le_inf (inf_le_left.trans hv) (inf_le_right.trans inf_le_right))))

theorem namedPolicySuccess_on_agreement {T : Type} {Γ : B} (Z obs lab : bSet B)
    (target : T → bSet B) (policy : PatternPolicy T) (a b z : bSet B)
    (hObs : Γ ≤ bSet.is_func obs) (hLab : Γ ≤ bSet.is_func lab)
    (ha : Γ ≤ graphAgreementValue obs a b z) (hb : Γ ≤ graphAgreementValue lab a b z) :
    Γ ⊓ (z ∈ᴮ namedPolicySuccess Z obs lab target policy a) =
      Γ ⊓ (z ∈ᴮ namedPolicySuccess Z obs lab target policy b) := by
  let e (a : bSet B) := namedPolicySuccess Z obs lab target policy a
  have step (a b : bSet B) (ha : Γ ≤ graphAgreementValue obs b a z)
      (hb : Γ ≤ graphAgreementValue lab b a z) : Γ ⊓ (z ∈ᴮ e a) ≤ z ∈ᴮ e b := by
    dsimp only [e]
    rw [namedPolicySuccess_mem,namedPolicySuccess_mem,inf_iSup_eq']
    apply iSup_le
    intro q
    apply le_iSup_of_le q
    exact le_inf (inf_le_right.trans inf_le_left) (le_inf
      (graphAgreementValue_trans obs b a (target q.2) z (inf_le_left.trans hObs)
        (inf_le_left.trans ha) (inf_le_right.trans (inf_le_right.trans inf_le_left)))
      (graphAgreementValue_trans lab b a (target (policy q.1 (q.1.1 q.2))) z (inf_le_left.trans hLab)
        (inf_le_left.trans hb) (inf_le_right.trans (inf_le_right.trans inf_le_right))))
  exact le_antisymm
    (le_inf inf_le_left (step a b (ha.trans_eq (graphAgreementValue_symm ..)) (hb.trans_eq (graphAgreementValue_symm ..))))
    (le_inf inf_le_left (step b a ha hb))

#print axioms namedPolicySuccess_sigma
#print axioms namedPolicySuccess_on_agreement

end A4CH
