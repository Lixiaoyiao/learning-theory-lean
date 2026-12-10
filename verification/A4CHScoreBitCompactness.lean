import Mathlib.Order.Zorn
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.SymmDiff
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image

/-! Finite constraint compactness directly in a complete Boolean algebra.
The witnesses are Boolean-valued assignments, just as for bits of names
in the collapse model. -/

open Set
open scoped Classical

noncomputable section

namespace A4CH

variable {V K B : Type*} [CompleteBooleanAlgebra B]

/-- A Boolean-valued test whose truth on every condition depends on
only finitely many Boolean coordinates. -/
structure FinitaryBooleanConstraint (V B : Type*) [BooleanAlgebra B] where
  support : Finset V
  value : (V → B) → B
  congr_on : ∀ (Γ : B) (a b : V → B),
    (∀ v ∈ support, Γ ⊓ a v = Γ ⊓ b v) → Γ ⊓ value a = Γ ⊓ value b

private def BooleanRequirements (tests : K → FinitaryBooleanConstraint V B)
    (P : Finset (V × B)) (F : Finset K) (w : V → B) : B :=
  (⨅ p : P, bihimp (w p.val.1) p.val.2) ⊓ (⨅ i : F, (tests i.val).value w)

private theorem BooleanRequirements_antitone (tests : K → FinitaryBooleanConstraint V B)
    {P P' : Finset (V × B)} {F F' : Finset K} (hP : P ⊆ P') (hF : F ⊆ F') (w : V → B) :
    BooleanRequirements tests P' F' w ≤ BooleanRequirements tests P F w := by
  unfold BooleanRequirements
  exact inf_le_inf
    (le_iInf fun p : P => iInf_le (fun q : P' => bihimp (w q.val.1) q.val.2) ⟨p.val,hP p.property⟩)
    (le_iInf fun i : F => iInf_le (fun j : F' => (tests j.val).value w) ⟨i.val,hF i.property⟩)

private def BooleanPartialFeasible (tests : K → FinitaryBooleanConstraint V B) (Γ : B)
    (S : Set (V × B)) : Prop :=
  ∀ P : Finset (V × B), (↑P : Set (V × B)) ⊆ S →
    ∀ F : Finset K, Γ ≤ ⨆ w : V → B, BooleanRequirements tests P F w

private theorem BooleanPartialFeasible_insert (tests : K → FinitaryBooleanConstraint V B)
    {Γ : B} {S : Set (V × B)} (h : BooleanPartialFeasible tests Γ S) (v : V) :
    ∃ x : B, BooleanPartialFeasible tests Γ (insert (v,x) S) := by
  let D := {P : Finset (V × B) // (↑P : Set (V × B)) ⊆ S} × Finset K
  let test (d : D) := BooleanRequirements tests d.1.val d.2
  let high (d : D) := ⨆ w : V → B, test d w ⊓ w v
  let low (d : D) := ⨆ w : V → B, test d w ⊓ (w v)ᶜ
  have hCover (d : D) : Γ ≤ high d ⊔ low d := by
    refine (h d.1.val d.1.property d.2).trans (iSup_le fun w => ?_)
    change test d w ≤ _
    refine (le_of_eq ?_).trans (sup_le_sup (le_iSup _ w) (le_iSup _ w))
    rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  let x := ⨆ d : D, (low d)ᶜ
  have hHigh (d : D) : Γ ⊓ x ≤ high d := by
    unfold x
    rw [inf_iSup_eq]
    refine iSup_le fun e => ?_
    let f : D := (⟨d.1.val ∪ e.1.val,by simpa using union_subset d.1.property e.1.property⟩,d.2 ∪ e.2)
    have hUp : high f ≤ high d := iSup_mono fun w =>
      inf_le_inf_right _ (BooleanRequirements_antitone tests Finset.subset_union_left Finset.subset_union_left w)
    have hLow : low f ≤ low e := iSup_mono fun w =>
      inf_le_inf_right _ (BooleanRequirements_antitone tests Finset.subset_union_right Finset.subset_union_right w)
    have hs : Γ ≤ high d ⊔ low e := (hCover f).trans (sup_le_sup hUp hLow)
    refine (le_inf inf_le_right (inf_le_left.trans hs)).trans ?_
    rw [inf_sup_left,compl_inf_eq_bot,sup_bot_eq]
    exact inf_le_right
  have hLow (d : D) : Γ ⊓ xᶜ ≤ low d :=
    inf_le_right.trans (by simpa only [compl_compl] using compl_le_compl (le_iSup (fun e : D => (low e)ᶜ) d))
  refine ⟨x,fun P hP F => ?_⟩
  let R := P.erase (v,x)
  have hR : (↑R : Set (V × B)) ⊆ S := by
    intro p hp
    have he := Finset.mem_erase.mp hp
    exact (Set.mem_insert_iff.mp (hP he.2)).resolve_left he.1
  let d : D := (⟨R,hR⟩,F)
  have hInsert (w : V → B) :
      test d w ⊓ bihimp (w v) x ≤ BooleanRequirements tests P F w := by
    apply le_inf _ (inf_le_left.trans inf_le_right)
    apply le_iInf
    rintro ⟨p,hp⟩
    by_cases hp' : p = (v,x)
    · subst p
      exact inf_le_right
    · exact inf_le_left.trans (inf_le_left.trans
        (iInf_le (fun q : R => bihimp (w q.val.1) q.val.2) ⟨p,Finset.mem_erase.mpr ⟨hp',hp⟩⟩))
  have hCases : Γ ≤ (x ⊓ high d) ⊔ (xᶜ ⊓ low d) := by
    have he : Γ = (Γ ⊓ x) ⊔ (Γ ⊓ xᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
    exact he.le.trans (sup_le_sup (le_inf inf_le_right (hHigh d)) (le_inf inf_le_right (hLow d)))
  apply hCases.trans
  apply sup_le
  · unfold high
    rw [inf_iSup_eq]
    exact iSup_le fun w => le_iSup_of_le w ((le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_right.trans inf_le_right) inf_le_left).trans
        (show w v ⊓ x ≤ bihimp (w v) x by rw [bihimp_eq']; exact le_sup_left))).trans (hInsert w))
  · unfold low
    rw [inf_iSup_eq]
    exact iSup_le fun w => le_iSup_of_le w ((le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_right.trans inf_le_right) inf_le_left).trans
        (show (w v)ᶜ ⊓ xᶜ ≤ bihimp (w v) x by rw [bihimp_eq']; exact le_sup_right))).trans (hInsert w))

private def Functional (S : Set (V × B)) : Prop :=
  ∀ v a b, (v,a) ∈ S → (v,b) ∈ S → a = b

private theorem finite_subset_chain_union {α : Type*} {C : Set (Set α)}
    (hC : IsChain (· ⊆ ·) C) (hN : C.Nonempty)
    (F : Finset α) (hF : (↑F : Set α) ⊆ ⋃₀ C) :
    ∃ s ∈ C, (↑F : Set α) ⊆ s := by
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨s,hs⟩ := hN
    exact ⟨s,hs,by simp⟩
  | insert x F h ih =>
    have hx : x ∈ ⋃₀ C := hF (Finset.mem_insert_self x F)
    obtain ⟨s,hs,hx⟩ := mem_sUnion.mp hx
    obtain ⟨t,ht,hSub⟩ := ih (fun p hp => hF (Finset.mem_insert_of_mem hp))
    rcases hC.total hs ht with hst | hts
    · refine ⟨t,ht,fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with (rfl | hp')
      · exact hst hx
      · exact hSub hp'
    · refine ⟨s,hs,fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with (rfl | hp')
      · exact hx
      · exact hts (hSub hp')

/-- Finite satisfiability on a forcing condition gives one simultaneous
Boolean-valued solution. The extension uses completeness of the algebra
and never chooses a classical point of its forcing space. -/
theorem exists_boolean_assignment_of_finite (tests : K → FinitaryBooleanConstraint V B) (Γ : B)
    (hFin : ∀ F : Finset K, Γ ≤ ⨆ w : V → B, ⨅ i : F, (tests i.val).value w) :
    ∃ w : V → B, ∀ i, Γ ≤ (tests i).value w := by
  let candidates : Set (Set (V × B)) := {S | Functional S ∧ BooleanPartialFeasible tests Γ S}
  have hEmpty : (∅ : Set (V × B)) ∈ candidates := by
    refine ⟨by simp [Functional],fun P hP F => ?_⟩
    have hP' : P = ∅ := by simpa using hP
    simpa [BooleanRequirements,hP'] using hFin F
  have hBound : ∀ C ⊆ candidates, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ U ∈ candidates, ∀ s ∈ C, s ⊆ U := by
    intro C hC hchain hNE
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun s hs => subset_sUnion_of_mem hs⟩
    · intro v a b ha hb
      obtain ⟨s,hs,ha⟩ := mem_sUnion.mp ha
      obtain ⟨t,ht,hb⟩ := mem_sUnion.mp hb
      rcases hchain.total hs ht with hst | hts
      · exact (hC ht).1 v a b (hst ha) hb
      · exact (hC hs).1 v a b ha (hts hb)
    · intro P hP F
      obtain ⟨s,hs,hsub⟩ := finite_subset_chain_union hchain hNE P hP
      exact (hC hs).2 P hsub F
  obtain ⟨S,_,hMax⟩ := zorn_subset_nonempty candidates hBound ∅ hEmpty
  have hTotal (v : V) : ∃ x : B, (v,x) ∈ S := by
    by_contra! hn
    obtain ⟨x,hFeas⟩ := BooleanPartialFeasible_insert tests hMax.1.2 v
    have hFunc : Functional (insert (v,x) S) := by
      intro u a b ha hb
      rcases Set.mem_insert_iff.mp ha with ha | ha <;> rcases Set.mem_insert_iff.mp hb with hb | hb
      · exact congrArg Prod.snd (ha.trans hb.symm)
      · have h : u = v := congrArg Prod.fst ha
        exact (hn b (by rw [← h]; exact hb)).elim
      · have h : u = v := congrArg Prod.fst hb
        exact (hn a (by rw [← h]; exact ha)).elim
      · exact hMax.1.1 u a b ha hb
    have he := hMax.eq_of_subset (show insert (v,x) S ∈ candidates from ⟨hFunc,hFeas⟩) (subset_insert _ _)
    exact hn x (by rw [he]; exact mem_insert _ _)
  choose w hw using hTotal
  refine ⟨w,fun i => ?_⟩
  let P := (tests i).support.image (fun v => (v,w v))
  have hP : (↑P : Set (V × B)) ⊆ S := by
    intro q hq
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hq
    exact hw v
  refine (hMax.1.2 P hP {i}).trans (iSup_le fun u => ?_)
  let Δ := BooleanRequirements tests P {i} u
  change Δ ≤ (tests i).value w
  have hu : Δ ≤ (tests i).value u := inf_le_right.trans
    (iInf_le (fun j : ({i} : Finset K) => (tests j.val).value u) ⟨i,Finset.mem_singleton_self i⟩)
  have he (v : V) (hv : v ∈ (tests i).support) : Δ ⊓ u v = Δ ⊓ w v := by
    have hp : (v,w v) ∈ P := Finset.mem_image_of_mem _ hv
    have hI : Δ ≤ bihimp (u v) (w v) :=
      inf_le_left.trans (iInf_le (fun q : P => bihimp (u q.val.1) q.val.2) ⟨(v,w v),hp⟩)
    have hh := le_bihimp_iff.mp hI
    exact le_antisymm (le_inf inf_le_left hh.1) (le_inf inf_le_left hh.2)
  exact (le_inf le_rfl hu).trans_eq ((tests i).congr_on Δ u w he) |>.trans inf_le_right

#print axioms exists_boolean_assignment_of_finite

end A4CH
