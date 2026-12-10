import LeanPapers.LowRankCuts.DNFConflictTuran
import LeanPapers.LowRankCuts.ClusterAdmissible

/-! The degeneracy condition for the term-compatibility graph in Appendix E. -/

namespace LeanPapers.LowRankCuts

open scoped Classical BigOperators

noncomputable section

/-- Every nonempty induced subgraph contains a vertex of degree at most `d`. -/
def DegeneracyAtMost {A : Type*} (G : SimpleGraph A) (d : ℕ) : Prop :=
  ∀ U : Finset A, U.Nonempty → ∃ i ∈ U, (U.filter (G.Adj i)).card ≤ d

def nonemptyCliques {A : Type*} (G : SimpleGraph A) (U : Finset A) : Finset (Finset A) :=
  U.powerset.filter (fun T => T.Nonempty ∧ G.IsClique (T : Set A))

theorem mem_nonemptyCliques {A : Type*} {G : SimpleGraph A} {U T : Finset A} :
    T ∈ nonemptyCliques G U ↔ T ⊆ U ∧ T.Nonempty ∧ G.IsClique (T : Set A) := by
  simp only [nonemptyCliques, Finset.mem_filter, Finset.mem_powerset]

/-- Charge a nonempty clique to the first vertex removed by degeneracy
peeling, bounding choices of its other vertices by a powerset. -/
theorem nonemptyCliques_card_le {A : Type*} {G : SimpleGraph A} {d : ℕ}
    (hD : DegeneracyAtMost G d) (U : Finset A) :
    (nonemptyCliques G U).card ≤ U.card * 2^d := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases hU : U.Nonempty
    · obtain ⟨i,hi,hdeg⟩ := hD U hU
      let C := nonemptyCliques G U
      let R := U.filter (G.Adj i)
      have hYes : (C.filter (fun T => i ∈ T)).card ≤ 2^d := by
        calc
          _ = ((C.filter (fun T => i ∈ T)).image (fun T => T.erase i)).card := by
            symm
            apply Finset.card_image_of_injOn
            intro T hT W hW he
            have ht := (Finset.mem_filter.mp hT).2
            have hw := (Finset.mem_filter.mp hW).2
            change T.erase i = W.erase i at he
            rw [← Finset.insert_erase ht, ← Finset.insert_erase hw, he]
          _ ≤ R.powerset.card := by
            apply Finset.card_le_card
            rintro _ hT
            obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hT
            obtain ⟨hTC,hit⟩ := Finset.mem_filter.mp ht
            obtain ⟨hSub,_,hCl⟩ := mem_nonemptyCliques.mp hTC
            apply Finset.mem_powerset.mpr
            intro j hj
            obtain ⟨hne,hjT⟩ := Finset.mem_erase.mp hj
            exact Finset.mem_filter.mpr ⟨hSub hjT,hCl hit hjT hne.symm⟩
          _ = 2^R.card := Finset.card_powerset R
          _ ≤ _ := Nat.pow_le_pow_right (by decide) hdeg
      have hNo : (C.filter (fun T => i ∉ T)).card ≤ (U.erase i).card*2^d := by
        refine (Finset.card_le_card ?_).trans (ih (U.erase i) (Finset.erase_ssubset hi))
        intro T hT
        obtain ⟨hTC,hNot⟩ := Finset.mem_filter.mp hT
        obtain ⟨hSub,hTne,hCl⟩ := mem_nonemptyCliques.mp hTC
        exact mem_nonemptyCliques.mpr ⟨fun j hj => Finset.mem_erase.mpr
          ⟨fun he => hNot (he ▸ hj),hSub hj⟩,hTne,hCl⟩
      have hCard : (U.erase i).card+1 = U.card := Finset.card_erase_add_one hi
      change C.card ≤ _
      rw [← Finset.card_filter_add_card_filter_not (s := C) (fun T => i ∈ T), ← hCard, add_mul, one_mul]
      exact (add_le_add hYes hNo).trans_eq (add_comm _ _)
    · have hEmpty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      subst U
      have he : nonemptyCliques G (∅ : Finset A) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro T hT
        obtain ⟨hSub,hne,_⟩ := mem_nonemptyCliques.mp hT
        obtain ⟨i,hi⟩ := hne
        exact Finset.notMem_empty _ (hSub hi)
      simp [he]

theorem compatibilityGraph_isClique_iff {I A : Type*} (terms : A → Conjunction I) (U : Finset A) :
    (compatibilityGraph terms).IsClique (U : Set A) ↔ ∃ z, jointHolds terms U z := by
  constructor
  · intro hC
    let z (x : I) := if h : ∃ i ∈ U, x ∈ (terms i).support then (terms h.choose).value x else false
    refine ⟨z,fun i hi x hx => ?_⟩
    have hFind : ∃ j ∈ U, x ∈ (terms j).support := ⟨i,hi,hx⟩
    dsimp [z]
    rw [dif_pos hFind]
    by_cases hEq : hFind.choose = i
    · rw [hEq]
    · exact (Conjunction.compatible_iff_values_agree _ _).mp
        (hC hFind.choose_spec.1 hi hEq).2 x hFind.choose_spec.2 hx
  · rintro ⟨z,hz⟩ i hi j hj hij
    exact ⟨hij,z,hz i hi,hz j hj⟩

/-- Incompatible intersections vanish from signed inclusion–exclusion. -/
theorem dnfSign_clique_expansion {I A : Type*} (terms : A → Conjunction I) (U : Finset A)
    (x : Cube I) :
    dnfSign U (fun i => (terms i).holds) x =
      2*(∑ T ∈ nonemptyCliques (compatibilityGraph terms) U,
        -((-1:ℝ)^T.card)*indicator (jointHolds terms T) x)-1 := by
  have hSign : dnfSign U (fun i => (terms i).holds) x = 2*clusterOr terms U x-1 := by
    unfold dnfSign clusterOr indicator
    split_ifs <;> norm_num
  rw [hSign, clusterOr_expansion]
  congr 2
  have hC : (U.powerset.erase ∅).filter (fun T : Finset A => (compatibilityGraph terms).IsClique (T : Set A)) =
      nonemptyCliques (compatibilityGraph terms) U := by
    ext T
    simp only [mem_nonemptyCliques,Finset.mem_filter,Finset.mem_erase,Finset.mem_powerset,Finset.nonempty_iff_ne_empty]
    tauto
  rw [← hC, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hc : (compatibilityGraph terms).IsClique (T : Set A)
  · rw [if_pos hc]
  · have hNo : ¬ jointHolds terms T x := fun hh => hc ((compatibilityGraph_isClique_iff terms T).mpr ⟨x,hh⟩)
    rw [if_neg hc, indicator, if_neg hNo, mul_zero]

/-- Even disjoint-variable terms can have a complete compatibility graph. -/
theorem nativeTribes_degeneracy_lower {m d w : ℕ} (hm : 0 < m)
    (hd : DegeneracyAtMost (compatibilityGraph (nativeTribesTerm m w)) d) : m-1 ≤ d := by
  let G := compatibilityGraph (nativeTribesTerm m w)
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨i,_,hi⟩ := hd (Finset.univ : Finset (Fin m)) Finset.univ_nonempty
  have hEq : Finset.univ.filter (G.Adj i) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    constructor
    · exact fun h => h.1.symm
    · intro h
      refine ⟨h.symm,fun _ => true,?_,?_⟩ <;>
        exact (nativeTribesTerm_holds _ _).2 rfl
  change (Finset.univ.filter (G.Adj i)).card ≤ d at hi
  simpa only [hEq,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin] using hi

end

end LeanPapers.LowRankCuts
