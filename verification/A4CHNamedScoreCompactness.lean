import A4CHScoreBitCompactness
import Flypitch4.ForcingCH
import Mathlib.Data.Finset.Union

/-! Materialize a simultaneous solution to finite Boolean membership
constraints as one actual internal set. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

private theorem ctxInf {B : Type*} [BooleanAlgebra B] {Γ a b c d : B}
    (h₁ : Γ ⊓ a = Γ ⊓ c) (h₂ : Γ ⊓ b = Γ ⊓ d) :
    Γ ⊓ (a ⊓ b) = Γ ⊓ (c ⊓ d) := by
  calc
    Γ ⊓ (a ⊓ b) = (Γ ⊓ a) ⊓ b := (inf_assoc _ _ _).symm
    _ = (Γ ⊓ c) ⊓ b := congrArg (· ⊓ b) h₁
    _ = (Γ ⊓ b) ⊓ c := inf_right_comm _ _ _
    _ = (Γ ⊓ d) ⊓ c := congrArg (· ⊓ c) h₂
    _ = _ := by rw [inf_assoc,inf_comm d c]

private theorem ctxSup {B : Type*} [BooleanAlgebra B] {Γ a b c d : B}
    (h₁ : Γ ⊓ a = Γ ⊓ c) (h₂ : Γ ⊓ b = Γ ⊓ d) :
    Γ ⊓ (a ⊔ b) = Γ ⊓ (c ⊔ d) := by
  simp only [inf_sup_left,h₁,h₂]

private theorem ctxNot {B : Type*} [BooleanAlgebra B] {Γ a b : B} (h : Γ ⊓ a = Γ ⊓ b) :
    Γ ⊓ aᶜ = Γ ⊓ bᶜ := by
  have hh (d : B) : Γ ⊓ (Γ ⊓ d)ᶜ = Γ ⊓ dᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← hh a,← hh b,h]

universe u v
variable {B V : Type u} {K : Type v} [NontrivialCompleteBooleanAlgebra B]

private def nameEqualityTest (key : V → bSet B) (v w : V) : FinitaryBooleanConstraint V B where
  support := {v,w}
  value := fun a => (key v =ᴮ key w) ⇨ bihimp (a v) (a w)
  congr_on := by
    intro Γ a b h
    have hv := h v (by simp)
    have hw := h w (by simp)
    simp only [himp_eq,bihimp_eq']
    exact ctxSup (ctxSup (ctxInf hv hw) (ctxInf (ctxNot hv) (ctxNot hw))) rfl

private theorem membership_satisfies_nameEqualityTest (key : V → bSet B) (v w : V) (S : bSet B) :
    (⊤ : B) ≤ (nameEqualityTest key v w).value (fun z => key z ∈ᴮ S) := by
  change (⊤ : B) ≤ (key v =ᴮ key w) ⇨ bihimp (key v ∈ᴮ S) (key w ∈ᴮ S)
  rw [le_himp_iff,top_inf_eq,le_bihimp_iff]
  exact ⟨bSet.mem_congr inf_le_left bSet.bv_refl inf_le_right,
    bSet.mem_congr (bSet.bv_symm inf_le_left) bSet.bv_refl inf_le_right⟩

/-- Finite compatibility of local membership tests yields one actual
internal set realizing all of them. Coequal keys on a forcing condition
are assigned the same membership there. -/
theorem exists_named_set_of_finite_boolean_constraints (key : V → bSet B)
    (tests : K → FinitaryBooleanConstraint V B) (Γ : B)
    (hFin : ∀ F : Finset K, ∃ S : bSet B, ∀ i ∈ F,
      Γ ≤ (tests i).value (fun z => key z ∈ᴮ S)) :
    ∃ S : bSet B, ∀ i, Γ ≤ (tests i).value (fun z => key z ∈ᴮ S) := by
  let allTests := Sum.elim tests (fun v : V × V => nameEqualityTest key v.1 v.2)
  have hAll (F : Finset (K ⊕ (V × V))) : Γ ≤ ⨆ w : V → B, ⨅ i : F, (allTests i.val).value w := by
    let indices := F.biUnion (Sum.elim (fun i : K => {i}) (fun _ : V × V => ∅))
    obtain ⟨S,hS⟩ := hFin indices
    refine le_iSup_of_le (fun v => key v ∈ᴮ S) (le_iInf fun c => ?_)
    obtain ⟨c,hc⟩ := c
    cases c with
    | inl i =>
      apply hS i
      exact Finset.mem_biUnion.mpr ⟨Sum.inl i,hc,Finset.mem_singleton_self _⟩
    | inr p => exact le_top.trans (membership_satisfies_nameEqualityTest key p.1 p.2 S)
  obtain ⟨w,hw⟩ := exists_boolean_assignment_of_finite allTests Γ hAll
  let S := bSet.mk V key w
  have hName (v : V) : Γ ⊓ (key v ∈ᴮ S) = Γ ⊓ w v := by
    rw [bSet.mem_unfold]
    change Γ ⊓ (⨆ z : V, w z ⊓ (key v =ᴮ key z)) = _
    apply le_antisymm
    · apply le_inf inf_le_left
      rw [inf_iSup_eq']
      apply iSup_le
      intro z
      have h := hw (Sum.inr (v,z))
      change Γ ≤ (key v =ᴮ key z) ⇨ bihimp (w v) (w z) at h
      have hz := (le_bihimp_iff.mp (le_himp_iff.mp h)).2
      exact (le_of_eq (by ac_rfl)).trans hz
    · exact le_inf inf_le_left (le_iSup_of_le v (le_inf inf_le_right bSet.bv_refl))
  refine ⟨S,fun i => ?_⟩
  have he := (tests i).congr_on Γ w (fun v => key v ∈ᴮ S) (fun v _ => (hName v).symm)
  exact (le_inf le_rfl (hw (Sum.inl i))).trans_eq he |>.trans inf_le_right

open collapse_algebra in
/-- The finite-constraint witness is an internal set in the actual
collapse model used for the CH direction. -/
theorem collapse_exists_named_set_of_finite_boolean_constraints
    (key : V → bSet 𝔹_collapse.{u}) (tests : K → FinitaryBooleanConstraint V 𝔹_collapse.{u}) (Γ : 𝔹_collapse.{u})
    (hFin : ∀ F : Finset K, ∃ S : bSet 𝔹_collapse.{u}, ∀ i ∈ F,
      Γ ≤ (tests i).value (fun z => key z ∈ᴮ S)) :
    ∃ S : bSet 𝔹_collapse.{u}, ∀ i, Γ ≤ (tests i).value (fun z => key z ∈ᴮ S) :=
  exists_named_set_of_finite_boolean_constraints key tests Γ hFin

#print axioms exists_named_set_of_finite_boolean_constraints
#print axioms collapse_exists_named_set_of_finite_boolean_constraints

end A4CH
