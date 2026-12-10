import LeanPapers.DirectSums.DSSixSliceCharges
import LeanPapers.DirectSums.DSSixDegreeTwoBudget
import LeanPapers.DirectSums.DSMixedTagBudget

/-! An eight-coordinate trace with a binary first tag cannot have five moves
at every row. This uses the full degree-two charge in D.4. -/

namespace LeanPapers.DirectSums.DS

open scoped BigOperators

set_option maxHeartbeats 400000 in
theorem twoTagTrace_low_activity_of_left_binary {A B : Type*}
    (V : Finset ((A × B) × (Fin 6 → Bool))) (hNE : V.Nonempty)
    (hDS : AtMost (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 3)
    (hLeft : (letI := Classical.decEq A; (V.image fun p => p.1.1).card ≤ 2)) :
    ∃ p w, (p,w) ∈ V ∧ (activeDirections (twoTagWordTrace V) (twoTagRow (p,w))).card ≤ 4 := by
  classical
  let E := V.image Prod.fst
  let L := E.image Prod.fst
  let R := E.image Prod.snd
  let weight (p : A × B) := (shatteredBinaryTriples (twoTagSlice V p)).card
  have hL : L.card ≤ 2 := by unfold L E; rw [Finset.image_image]; exact hLeft
  have hTotal : (∑ p ∈ E, weight p) ≤ 20 := by
    let E' := @Finset.image _ _ (Classical.decEq (A × B)) Prod.fst V
    have he : E' = E := by
      ext p
      simp only [E', E, Finset.mem_image]
    have ht := twoTagSlice_total_triples_le V hDS
    change (∑ p ∈ E', weight p) ≤ 20 at ht
    exact he ▸ ht
  by_contra! hFail
  have hAct (p w) (hw : (p,w) ∈ V) :
      5 ≤ (activeDirections (twoTagWordTrace V) (twoTagRow (p,w))).card := by
    have he := hFail p w hw
    omega
  have hm (p : A × B) (w : Fin 6 → Bool) (hw : w ∈ twoTagSlice V p) :
      3 ≤ (activeDirections (twoTagSlice V p) w).card := twoTagSlice_three_binary_moves V hw (hAct p w (mem_twoTagSlice.mp hw))
  have hAdj (p : A × B) (hp : p ∈ E) : (twoTagSlice V p).Nonempty := by
    obtain ⟨⟨q,w⟩,hw,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨w,mem_twoTagSlice.mpr hw⟩
  have hOther (p : A × B) (w : Fin 6 → Bool) (hw : w ∈ sixBoundary (twoTagSlice V p)) :
      ∃ a, a ≠ p.1 ∧ w ∈ twoTagSlice V (a,p.2) := by
    obtain ⟨ha,hb⟩ := mem_sixBoundary.mp hw
    exact (twoTagSlice_boundary_coverage V ha hb (hAct p w (mem_twoTagSlice.mp ha))).1
  have hEof (p : A × B) (w : Fin 6 → Bool) (hw : w ∈ twoTagSlice V p) : p ∈ E :=
    Finset.mem_image_of_mem Prod.fst (mem_twoTagSlice.mp hw)
  have hCharge (b : B) (hb : b ∈ R) : 7 ≤ ∑ p ∈ E with p.2 = b, weight p := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
    let W := twoTagSlice V p
    have hW := hAdj p hp
    obtain ⟨⟨w,hw,h₃⟩,_⟩ := twoTagSlice_tight_and_owns_triple V p hW hDS hAct
    obtain ⟨a,ha,haW⟩ := hOther p w (mem_sixBoundary.mpr ⟨hw,h₃⟩)
    let q := (a,p.2)
    let Z := twoTagSlice V q
    have hq : q ∈ E := hEof q w haW
    have hLabels : L = {p.1,a} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hq⟩
      · simpa [Ne.symm ha] using hL
    have hPair : p ≠ q := fun he => ha (congrArg Prod.fst he).symm
    have hCovW : sixBoundary W ⊆ Z := by
      intro x hx
      obtain ⟨a',ha',hx'⟩ := hOther p x hx
      have he : a' ∈ L := Finset.mem_image_of_mem Prod.fst (hEof (a',p.2) x hx')
      rw [hLabels,Finset.mem_insert,Finset.mem_singleton] at he
      have hh := he.resolve_left ha'
      rw [hh] at hx'
      exact hx'
    have hCovZ : sixBoundary Z ⊆ W := by
      intro x hx
      obtain ⟨a',ha',hx'⟩ := hOther q x hx
      have he : a' ∈ L := Finset.mem_image_of_mem Prod.fst (hEof (a',p.2) x hx')
      rw [hLabels,Finset.mem_insert,Finset.mem_singleton] at he
      have hh := he.resolve_right ha'
      rw [hh] at hx'
      exact hx'
    have hQ : sixNoFullQuartet (W ∪ Z) := by
      intro e
      apply sixProjectionNotFull_of_twoTag V hDS (W ∪ Z) _ e
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact ⟨p,mem_twoTagSlice.mp h⟩
      · exact ⟨q,mem_twoTagSlice.mp h⟩
    have hDis := disjoint_shatteredBinaryTriples_twoTagSlice V hDS hPair
    have hc := six_degree_two_vertex_budget W Z hW (hAdj q hq) (hm p) (hm q) hQ hCovW hCovZ hDis
    have hS : ({p,q} : Finset (A × B)) ⊆ E.filter (fun i => i.2 = p.2) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_filter]
      exact ⟨⟨hp,trivial⟩,⟨hq,by simp [q]⟩⟩
    have he : ∑ u ∈ ({p,q} : Finset (A × B)), weight u = weight p+weight q := by
      simp [hPair]
    exact hc.trans (he ▸ Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _))
  have hR : R.card ≤ 2 := by
    have hr := (card_image_le_of_fiber_charge E Prod.snd weight 7 hCharge).trans hTotal
    change R.card*7 ≤ 20 at hr
    omega
  obtain ⟨p,w,hw,hLow⟩ := twoTagTrace_low_activity_of_two_tags_each V hNE hDS hL hR
  exact (not_lt_of_ge (hAct p w hw)) (by omega)

end LeanPapers.DirectSums.DS
