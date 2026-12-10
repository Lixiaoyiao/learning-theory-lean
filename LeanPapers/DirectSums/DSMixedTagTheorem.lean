import LeanPapers.DirectSums.DSDegreeFourBudget
import LeanPapers.DirectSums.DSMixedTagBudget
import LeanPapers.DirectSums.DSSixSliceCharges
import LeanPapers.DirectSums.DSSixDegreeThreeBudget

/-! Convert the degenerate local cases and label-neighbor conditions into
the budget bound ruling out a trace with six binary coordinates. -/

namespace LeanPapers.DirectSums.DS

open scoped BigOperators

/-- The degree-three local budget in the indexed form used by the tag graph. -/
def SixDegreeThreeBudget : Prop :=
  ∀ (W : Fin 3 → Finset (Fin 6 → Bool)),
    (∀ i, (W i).Nonempty) →
    (∀ i, ∀ w ∈ W i, 3 ≤ (activeDirections (W i) w).card) →
    sixNoFullQuartet (W 0 ∪ W 1 ∪ W 2) →
    (∀ i w, w ∈ sixBoundary (W i) → ∃ j, j ≠ i ∧ w ∈ W j) →
    Pairwise (fun i j => Disjoint (shatteredBinaryTriples (W i)) (shatteredBinaryTriples (W j))) →
    7 ≤ ∑ i, (shatteredBinaryTriples (W i)).card

private theorem localCharge_of_slices {d : ℕ} (hd : 2 ≤ d) (W : Fin d → Finset (Fin 6 → Bool))
    (All : Finset (Fin 6 → Bool)) (hSub : ∀ i, W i ⊆ All)
    (hNE : ∀ i, (W i).Nonempty)
    (hm : ∀ i, ∀ w ∈ W i, 3 ≤ (activeDirections (W i) w).card)
    (hQ : sixNoFullQuartet All)
    (hCover : ∀ i w, w ∈ sixBoundary (W i) → ∃ j, j ≠ i ∧ w ∈ W j)
    (hSep : Pairwise (fun i j => Disjoint (shatteredBinaryTriples (W i)) (shatteredBinaryTriples (W j))))
    (hD₃ : SixDegreeThreeBudget) : localTripleCharge d ≤ ∑ i, (shatteredBinaryTriples (W i)).card := by
  classical
  by_cases h₅ : 5 ≤ d
  · rw [localTripleCharge,if_pos h₅]
    refine h₅.trans ?_
    calc
      d = ∑ _ : Fin d, 1 := by simp
      _ ≤ ∑ i, (shatteredBinaryTriples (W i)).card := Finset.sum_le_sum (fun i _ =>
        Finset.one_le_card.mpr (sixTrace_has_shattered_triple _ (hNE i) (hm i)
          (fun q => hQ.mono (hSub i) ⟨_,sixQuartetCoords_injective q⟩)))
  by_cases h₂ : d = 2
  · subst d
    have twoCover (i : Fin 2) (w : Fin 6 → Bool) (hw : w ∈ sixBoundary (W i))
        (j : Fin 2) (hij : i ≠ j) : w ∈ W j := by
      obtain ⟨k,hki,hkw⟩ := hCover i w hw
      have hk : k = j := (show ∀ (i j k : Fin 2), i ≠ j → k ≠ i → k = j by decide) i j k hij hki
      exact hk ▸ hkw
    simpa only [localTripleCharge,show ¬ 5 ≤ (2 : ℕ) by decide,if_neg,show (2 : ℕ) ≠ 4 by decide,
      Fin.sum_univ_two] using six_degree_two_vertex_budget (W 0) (W 1) (hNE 0) (hNE 1)
        (hm 0) (hm 1) (hQ.mono (Finset.union_subset (hSub 0) (hSub 1)))
        (fun w hw => twoCover 0 w hw 1 (by decide))
        (fun w hw => twoCover 1 w hw 0 (by decide))
        (hSep (show (0:Fin 2) ≠ 1 by decide))
  by_cases h₃ : d = 3
  · subst d
    have h := hD₃ W hNE hm (hQ.mono (Finset.union_subset
      (Finset.union_subset (hSub 0) (hSub 1)) (hSub 2))) hCover hSep
    simpa only [localTripleCharge,show ¬ 5 ≤ (3 : ℕ) by decide,if_neg,show (3 : ℕ) ≠ 4 by decide] using h
  have h₄ : d = 4 := by omega
  subst d
  simpa only [localTripleCharge,show ¬ 5 ≤ (4 : ℕ) by decide,if_neg,if_pos] using
    six_degree_four_vertex_budget W hNE hm (fun i => hQ.mono (hSub i)) hCover hSep

private theorem localCharge_of_tag_fiber {A B J : Type*} [DecidableEq (A × B)] [DecidableEq J]
    (V : Finset ((A × B) × (Fin 6 → Bool)))
    (hDS : AtMost (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 3)
    (hAct : ∀ p w, (p,w) ∈ V → 5 ≤ (activeDirections (twoTagWordTrace V) (twoTagRow (p,w))).card)
    (hD₃ : SixDegreeThreeBudget) (key : A × B → J)
    (hOther : ∀ p w, w ∈ sixBoundary (twoTagSlice V p) →
      ∃ q, q ≠ p ∧ key q = key p ∧ w ∈ twoTagSlice V q) :
    let E := V.image Prod.fst
    ∀ j ∈ E.image key, localTripleCharge (E.filter (fun p => key p = j)).card ≤
      ∑ p ∈ E with key p = j, (shatteredBinaryTriples (twoTagSlice V p)).card := by
  classical
  intro E j hj
  let F := E.filter (fun p => key p = j)
  have belongs (p : A × B) (w : Fin 6 → Bool) (hw : w ∈ twoTagSlice V p) : p ∈ E :=
    Finset.mem_image_of_mem Prod.fst (mem_twoTagSlice.mp hw)
  have occupied {p : A × B} (hp : p ∈ E) : (twoTagSlice V p).Nonempty := by
    obtain ⟨⟨q,w⟩,h,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨w,mem_twoTagSlice.mpr h⟩
  have hFCover {p : A × B} (hp : p ∈ F) {w : Fin 6 → Bool} (hw : w ∈ sixBoundary (twoTagSlice V p)) :
      ∃ q ∈ F, q ≠ p ∧ w ∈ twoTagSlice V q := by
    obtain ⟨q,hqp,hKey,hqw⟩ := hOther p w hw
    exact ⟨q,Finset.mem_filter.mpr ⟨belongs q w hqw,hKey.trans (Finset.mem_filter.mp hp).2⟩,hqp,hqw⟩
  have hd : 2 ≤ F.card := by
    obtain ⟨p,hp,hkey⟩ := Finset.mem_image.mp hj
    have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hp,hkey⟩
    obtain ⟨⟨w,hw,ht⟩,_⟩ := twoTagSlice_tight_and_owns_triple V p (occupied hp) hDS hAct
    obtain ⟨q,hq,hqp,_⟩ := hFCover hpF (mem_sixBoundary.mpr ⟨hw,ht⟩)
    have sub : ({q,p} : Finset (A × B)) ⊆ F := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hq,hpF⟩
    simpa [hqp] using Finset.card_le_card sub
  let e : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let W (i : Fin F.card) := twoTagSlice V (e i).val
  let All := V.image Prod.snd
  have hSub (i : Fin F.card) : W i ⊆ All := fun w hw =>
    Finset.mem_image_of_mem Prod.snd (mem_twoTagSlice.mp hw)
  have hNE (i : Fin F.card) : (W i).Nonempty := occupied (Finset.mem_filter.mp (e i).property).1
  have hm (i : Fin F.card) (w : Fin 6 → Bool) (hw : w ∈ W i) :
      3 ≤ (activeDirections (W i) w).card :=
    twoTagSlice_three_binary_moves V hw (hAct _ w (mem_twoTagSlice.mp hw))
  have hQ : sixNoFullQuartet All := by
    intro coords
    apply sixProjectionNotFull_of_twoTag V hDS All _ coords
    intro w hw
    obtain ⟨⟨p,u⟩,hu,h⟩ := Finset.mem_image.mp hw
    exact ⟨p,h ▸ hu⟩
  have hCover (i : Fin F.card) (w : Fin 6 → Bool) (hw : w ∈ sixBoundary (W i)) :
      ∃ j, j ≠ i ∧ w ∈ W j := by
    obtain ⟨q,hq,hqp,hqw⟩ := hFCover (e i).property hw
    obtain ⟨k,hk⟩ := e.surjective ⟨q,hq⟩
    have hVal := congrArg Subtype.val hk
    refine ⟨k,fun he => hqp ?_,?_⟩
    · exact hVal.symm.trans (congrArg (fun l => (e l).val) he)
    · change w ∈ twoTagSlice V (e k).val
      rwa [hVal]
  have hSep : Pairwise (fun i j => Disjoint (shatteredBinaryTriples (W i)) (shatteredBinaryTriples (W j))) :=
    fun _ _ hij => disjoint_shatteredBinaryTriples_twoTagSlice V hDS
      (fun he => hij (e.injective (Subtype.ext he)))
  have hLocal := localCharge_of_slices hd W All hSub hNE hm hQ hCover hSep hD₃
  have sumEquiv : (∑ i, (shatteredBinaryTriples (W i)).card) =
      ∑ p ∈ F, (shatteredBinaryTriples (twoTagSlice V p)).card :=
    (e.sum_comp (fun p : ↥F => (shatteredBinaryTriples (twoTagSlice V p.val)).card)).trans
      (Finset.sum_coe_sort F (fun p => (shatteredBinaryTriples (twoTagSlice V p)).card))
  exact hLocal.trans_eq sumEquiv

/-- A two-tag trace of ordinary DS dimension at most three cannot have
five moves at every row once the degree-three local budget holds. -/
theorem twoTagTrace_low_activity_of_degree_three_budget {A B : Type*}
    (V : Finset ((A × B) × (Fin 6 → Bool))) (hNE : V.Nonempty)
    (hDS : AtMost (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 3)
    (hD₃ : SixDegreeThreeBudget) :
    ∃ p w, (p,w) ∈ V ∧
      (activeDirections (twoTagWordTrace V) (twoTagRow (p,w))).card ≤ 4 := by
  classical
  letI : DecidableEq (A × B) := Classical.decEq _
  by_contra! hFail
  have hAct (p w) (hw : (p,w) ∈ V) : 5 ≤
      (activeDirections (twoTagWordTrace V) (twoTagRow (p,w))).card := by
    have h := hFail p w hw
    omega
  have hBoth (p : A × B) (w : Fin 6 → Bool) (hw : w ∈ sixBoundary (twoTagSlice V p)) :
      (∃ a, a ≠ p.1 ∧ w ∈ twoTagSlice V (a,p.2)) ∧
      (∃ b, b ≠ p.2 ∧ w ∈ twoTagSlice V (p.1,b)) :=
    twoTagSlice_boundary_coverage V (mem_sixBoundary.mp hw).1 (mem_sixBoundary.mp hw).2
      (hAct p w (mem_twoTagSlice.mp (mem_sixBoundary.mp hw).1))
  have hC₁ := localCharge_of_tag_fiber V hDS hAct hD₃ Prod.fst (fun p w hw => by
    obtain ⟨b,hb,hbW⟩ := (hBoth p w hw).2
    exact ⟨(p.1,b),fun h => hb (congrArg Prod.snd h),rfl,hbW⟩)
  have hC₂ := localCharge_of_tag_fiber V hDS hAct hD₃ Prod.snd (fun p w hw => by
    obtain ⟨a,ha,haW⟩ := (hBoth p w hw).1
    exact ⟨(a,p.2),fun h => ha (congrArg Prod.fst h),rfl,haW⟩)
  obtain ⟨p,w,hw,hLow⟩ := twoTagTrace_low_activity_of_local_bounds V hNE hDS hC₁ hC₂
  exact (not_lt_of_ge (hAct p w hw)) (by omega)

/-- In an eight-coordinate trace with six binary coordinates and ordinary
DS dimension at most three, some row has at most four active directions. -/
theorem twoTagTrace_low_activity {A B : Type*}
    (V : Finset ((A × B) × (Fin 6 → Bool))) (hNE : V.Nonempty)
    (hDS : AtMost (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 3) :
    ∃ p w, (p,w) ∈ V ∧
      (activeDirections (twoTagWordTrace V) (twoTagRow (p,w))).card ≤ 4 :=
  twoTagTrace_low_activity_of_degree_three_budget V hNE hDS six_degree_three_vertex_budget

end LeanPapers.DirectSums.DS

