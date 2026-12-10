import A4CHNamedChargeCountableAdditivity
import A4CHNamedApproxHahn

/-! Countable composition of named lower-cut comparisons with summable
rational slack. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedChargePrefix_mem (E : ℕ → bSet B) (n : ℕ) (z : bSet B) :
    (z ∈ᴮ namedChargePrefix E n) = ⨆ i : Fin n, z ∈ᴮ E i.val := namedIndexedUnion_mem _ _

theorem namedChargePrefix_zero (E : ℕ → bSet B) :
    (⊤ : B) ≤ namedChargePrefix E 0 =ᴮ (∅ : bSet B) := by
  apply namedEvent_eq_of_mem
  intro z
  rw [namedChargePrefix_mem,top_inf_eq,top_inf_eq]
  exact le_antisymm (iSup_le fun i => Fin.elim0 i) ((bSet.bot_of_mem_empty le_rfl).trans bot_le)

theorem namedChargePrefix_succ (E : ℕ → bSet B) (n : ℕ) :
    (⊤ : B) ≤ namedUnion₂ (namedChargePrefix E n) (E n) =ᴮ namedChargePrefix E (n+1) := by
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedUnion₂_mem,namedChargePrefix_mem,top_inf_eq]
  apply le_antisymm
  · exact sup_le (iSup_le fun i => le_iSup (fun j : Fin (n+1) => z ∈ᴮ E j.val) i.castSucc)
      (le_iSup (fun j : Fin (n+1) => z ∈ᴮ E j.val) (Fin.last n))
  · apply iSup_le
    intro i
    exact Fin.lastCases le_sup_right (fun j => (le_iSup (fun j : Fin n => z ∈ᴮ E j.val) j).trans le_sup_left) i

theorem namedChargePrefix_sigma {G : B} {X σ : bSet B} (E : ℕ → bSet B) (n : ℕ)
    (hS : G ≤ sigmaFamilyValue X σ) (hE : ∀ n, G ≤ E n ∈ᴮ σ) :
    G ≤ namedChargePrefix E n ∈ᴮ σ := by
  induction n with
  | zero =>
    exact bSet.mem_congr (bSet.bv_symm (le_top.trans (namedChargePrefix_zero E))) bSet.bv_refl
      (hS.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  | succ n ih =>
    exact bSet.mem_congr (le_top.trans (namedChargePrefix_succ E n)) bSet.bv_refl (namedUnion₂_sigma hS ih (hE n))

theorem namedChargePrefix_disjoint {G : B} (E : ℕ → bSet B) (n : ℕ)
    (hDisj : ∀ i j, i ≠ j → G ≤ namedDisjointValue (E i) (E j)) :
    G ≤ namedDisjointValue (namedChargePrefix E n) (E n) := by
  unfold namedDisjointValue
  apply le_iInf
  intro z
  rw [← deduction,namedChargePrefix_mem,iSup_inf_eq,inf_iSup_eq']
  apply iSup_le
  intro i
  have h := (hDisj i.val n i.isLt.ne).trans (iInf_le _ z)
  exact (le_inf (inf_le_left.trans h) inf_le_right).trans bv_imp_elim

theorem namedChargePrefix_subset (G : B) (E : ℕ → bSet B) (n : ℕ) :
    G ≤ namedChargePrefix E n ⊆ᴮ namedIndexedUnion E := by
  apply namedEvent_subset_of_mem
  intro z
  rw [namedChargePrefix_mem,namedIndexedUnion_mem]
  exact inf_le_right.trans (iSup_le fun i => le_iSup (fun i : ℕ => z ∈ᴮ E i) i.val)

/-- Countable additivity of a bounded named charge, expressed using exact
named lower cuts for partial sums. -/
structure NamedCountablyAdditiveCutCharge (G : B) (σ : bSet B) (charge : bSet B → bSet B) : Prop
    extends NamedBoundedCutCharge G σ charge where
  zero : G ≤ charge (∅ : bSet B) =ᴮ checkedCut 0
  monotone : ∀ U V : bSet B, G ⊓ ((U ∈ᴮ σ) ⊓ (V ∈ᴮ σ)) ⊓ (U ⊆ᴮ V) ≤ charge U ⊆ᴮ charge V
  addCountable : ∀ (D : B) (E : ℕ → bSet B), D ≤ G → (∀ n, D ≤ E n ∈ᴮ σ) →
    (∀ i j, i ≠ j → D ≤ namedDisjointValue (E i) (E j)) →
    D ≤ charge (namedIndexedUnion E) =ᴮ countableCutSup (fun n => charge (namedChargePrefix E n))

namespace NamedCountablyAdditiveCutCharge

theorem mono_of_subset {G D : B} {σ U V : bSet B} {charge : bSet B → bSet B}
    (h : NamedCountablyAdditiveCutCharge G σ charge) (hDG : D ≤ G)
    (hU : D ≤ U ∈ᴮ σ) (hV : D ≤ V ∈ᴮ σ) (hSub : D ≤ U ⊆ᴮ V) :
    D ≤ charge U ⊆ᴮ charge V := (le_inf (le_inf hDG (le_inf hU hV)) hSub).trans (h.monotone U V)

end NamedCountablyAdditiveCutCharge

/-- A bound on the partial sums of the rational slack gives a comparison
on the full union of actual disjoint named events. -/
theorem namedCutSlackLE_countable_events {G D : B} {X σ : bSet B}
    (C L : bSet B → bSet B) (E : ℕ → bSet B) (eps : ℕ → ℚ) (δ : ℚ)
    (hDG : D ≤ G) (hS : G ≤ sigmaFamilyValue X σ)
    (hC : NamedCountablyAdditiveCutCharge G σ C) (hL : NamedCountablyAdditiveCutCharge G σ L)
    (hE : ∀ n, D ≤ E n ∈ᴮ σ)
    (hDisj : ∀ i j, i ≠ j → D ≤ namedDisjointValue (E i) (E j))
    (hPiece : ∀ n, NamedCutSlackLE D (C (E n)) (L (E n)) (eps n))
    (hSum : ∀ n : ℕ, ∑ i ∈ Finset.range n, eps i ≤ δ) :
    NamedCutSlackLE D (C (namedIndexedUnion E)) (L (namedIndexedUnion E)) δ := by
  let S n := ∑ i ∈ Finset.range n, eps i
  let P := namedChargePrefix E
  let A := namedIndexedUnion E
  have hA : D ≤ A ∈ᴮ σ := namedIndexedUnion_sigma E (hDG.trans hS) hE
  have hP (n : ℕ) : D ≤ P n ∈ᴮ σ := namedChargePrefix_sigma E n (hDG.trans hS) hE
  have hPrefix (n : ℕ) : NamedCutSlackLE D (C (P n)) (L (P n)) (S n) := by
    induction n with
    | zero =>
      have hz : D ≤ P 0 =ᴮ (∅ : bSet B) := le_top.trans (namedChargePrefix_zero E)
      have hzC := bSet.bv_trans ((le_inf hDG hz).trans (hC.ext _ _)) (hDG.trans hC.zero)
      have hzL := bSet.bv_trans ((le_inf hDG hz).trans (hL.ext _ _)) (hDG.trans hL.zero)
      have h0 : NamedCutSlackLE D (checkedCut 0) (checkedCut 0) 0 := by
        intro q
        simpa only [sub_zero] using (inf_le_right : D ⊓ (rationalTag q ∈ᴮ checkedCut 0) ≤ _)
      simpa only [S,Finset.range_zero,Finset.sum_empty] using
        namedCutSlackLE_eq (bSet.bv_symm hzC) (bSet.bv_symm hzL) h0
    | succ n ih =>
      have hDis := namedChargePrefix_disjoint E n hDisj
      have hUnion : D ≤ namedUnion₂ (P n) (E n) =ᴮ P (n+1) := le_top.trans (namedChargePrefix_succ E n)
      have hhC := hC.toNamedBoundedCutCharge.add_of_union hDG (hP n) (hE n) hDis hUnion
      have hhL := hL.toNamedBoundedCutCharge.add_of_union hDG (hP n) (hE n) hDis hUnion
      simpa only [S,Finset.sum_range_succ] using namedCutSlackLE_eq hhC hhL
        (namedCutSlackLE_add ih (hPiece n))
  have hLimit := hC.addCountable D E hDG hE hDisj
  have hTypedA : D ≤ L A ∈ᴮ roundedCutCarrier B := (le_inf hDG hA).trans (hL.typed A)
  have hComparison (n : ℕ) : NamedCutSlackLE D (C (P n)) (L A) (S n) := by
    intro q
    exact bSet.mem_of_mem_subset
      (inf_le_left.trans (hL.mono_of_subset hDG (hP n) hA (namedChargePrefix_subset D E n))) (hPrefix n q)
  apply namedCutSlackLE_eq (bSet.bv_symm hLimit) bSet.bv_refl
  intro q
  rw [countableCutSup_mem,inf_iSup_eq']
  exact iSup_le fun n => namedCutSlackLE_mono hTypedA (hSum n) (hComparison n) q

#print axioms namedCutSlackLE_countable_events

end A4CH

