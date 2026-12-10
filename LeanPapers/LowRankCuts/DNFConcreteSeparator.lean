import LeanPapers.LowRankCuts.DNFBlockerInclusion
import LeanPapers.LowRankCuts.PositionCut

/-! E.1 supplies exact low-rank cuts of the actual signed DNF. -/

namespace LeanPapers.LowRankCuts

open scoped Classical

noncomputable section

/-- The signed DNF has at most one suffix row per separator assignment,
plus the all-true row for a satisfied left-only term. -/
theorem dnf_prefixSeparator_rank {n m b : ℕ} (terms : Fin m → Conjunction (Fin n))
    (h : PrefixSeparatorBudget terms b) (cut : ℕ) :
    let L := prefixIndices (fun x : Fin n => x.val) cut
    cutRank (fun (x : Cube ↥L) (y : Cube ↥(Lᶜ)) =>
      dnfSign Finset.univ (fun i => (terms i).holds) (joinCutSides L x y)) ≤ 1+2^b := by
  classical
  let L := prefixIndices (fun x : Fin n => x.val) cut
  let S := separatorVariables terms cut
  let row (x : Cube ↥L) (y : Cube ↥(Lᶜ)) :=
    dnfSign Finset.univ (fun i => (terms i).holds) (joinCutSides L x y)
  have hMemL (v : Fin n) : v ∈ L ↔ v.val < cut := by simp [L,prefixIndices]
  have hSL : S ⊆ L := by
    intro v hv
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
    exact (hMemL v).mpr (Finset.mem_filter.mp hi).2
  let read (x : Cube ↥L) (j : ↥S) := x ⟨j.val,hSL j.property⟩
  let left (x : Cube ↥L) : Prop := ∃ i, (terms i).support ⊆ L ∧
    (terms i).holds (joinCutSides L x (fun _ => false))
  have hLeft (x : Cube ↥L) (hx : left x) (y : Cube ↥(Lᶜ)) : row x y = 1 := by
    obtain ⟨i,hi,hSat⟩ := hx
    have hDn : ∃ i ∈ (Finset.univ : Finset (Fin m)), (terms i).holds (joinCutSides L x y) := by
      refine ⟨i,Finset.mem_univ _,fun j hj => ?_⟩
      simpa only [joinCutSides,dif_pos (hi hj)] using hSat j hj
    exact if_pos hDn
  have transfer (x x' : Cube ↥L) (hn : ¬left x) (he : read x = read x') (y : Cube ↥(Lᶜ))
      (ha : ∃ i ∈ (Finset.univ : Finset (Fin m)), (terms i).holds (joinCutSides L x y)) :
      ∃ i ∈ (Finset.univ : Finset (Fin m)), (terms i).holds (joinCutSides L x' y) := by
    obtain ⟨i,hi,hSat⟩ := ha
    have hRight : ∃ u ∈ (terms i).support, u ∉ L := by
      by_contra! hNo
      apply hn
      exact ⟨i,hNo,fun u hu => by simpa only [joinCutSides,dif_pos (hNo u hu)] using hSat u hu⟩
    obtain ⟨u,hu,huR⟩ := hRight
    refine ⟨i,hi,fun j hj => ?_⟩
    by_cases hjL : j ∈ L
    · have hjS : j ∈ S :=
        Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,
          ⟨⟨j,hj,(hMemL j).mp hjL⟩,⟨u,hu,Nat.le_of_not_gt (fun hl => huR ((hMemL u).mpr hl))⟩⟩⟩,
          Finset.mem_filter.mpr ⟨hj,(hMemL j).mp hjL⟩⟩
      have heq : x ⟨j,hjL⟩ = x' ⟨j,hjL⟩ := congrFun he ⟨j,hjS⟩
      have hh := hSat j hj
      rw [joinCutSides,dif_pos hjL,← heq]
      simpa only [joinCutSides,dif_pos hjL] using hh
    · simpa only [joinCutSides,dif_neg hjL] using hSat j hj
  have hRows (x x' : Cube ↥L) (hx : ¬left x) (hx' : ¬left x') (he : read x = read x')
      (y : Cube ↥(Lᶜ)) : row x y = row x' y := by
    unfold row dnfSign
    by_cases ha : ∃ i ∈ (Finset.univ : Finset (Fin m)), (terms i).holds (joinCutSides L x y)
    · rw [if_pos ha,if_pos (transfer x x' hx he y ha)]
    · have hb : ¬ ∃ i ∈ (Finset.univ : Finset (Fin m)), (terms i).holds (joinCutSides L x' y) :=
        fun hy => ha (transfer x' x hx' he.symm y hy)
      rw [if_neg ha,if_neg hb]
  let key (x : Cube ↥L) : Option (Cube ↥S) := if left x then none else some (read x)
  let reps : Matrix (Option (Cube ↥S)) (Cube ↥(Lᶜ)) ℝ := fun k y =>
    match k with
    | none => 1
    | some u => if hu : ∃ x, ¬left x ∧ read x = u then row hu.choose y else 0
  have hForm : row = fun x y => reps (key x) y := by
    funext x y
    by_cases hx : left x
    · simpa only [reps,key,if_pos hx] using hLeft x hx y
    · have hU : ∃ x', ¬left x' ∧ read x' = read x := ⟨x,hx,rfl⟩
      simp only [reps,key,if_neg hx,dif_pos hU]
      exact hRows x hU.choose hx hU.choose_spec.1 hU.choose_spec.2.symm y
  change cutRank row ≤ _
  rw [hForm]
  have hRank : cutRank (fun x y => reps (key x) y) ≤ 1+2^S.card := by
    simpa [Fintype.card_option,Fintype.card_fun,add_comm] using cutRank_lookup key reps
  exact hRank.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (h cut)) _)

/-- The exact cut-rank promise of Theorem 2.2 holds for every E.1 term list. -/
theorem dnf_prefixSeparator_hasLowRankCuts {n m b : ℕ} (terms : Fin m → Conjunction (Fin n))
    (h : PrefixSeparatorBudget terms b) :
    HasLowRankCuts (Equiv.refl (Fin n))
      (dnfSign Finset.univ (fun i => (terms i).holds)) (1+2^b) 0 := by
  let v := dnfSign Finset.univ (fun i => (terms i).holds)
  apply positionCut_to_lowRank (Equiv.refl (Fin n)) v 0
  intro cut _ _
  let L := prefixIndices (fun x : Fin n => x.val) cut
  refine ⟨(fun x y => v (joinCutSides L x y)),dnf_prefixSeparator_rank terms h cut,?_⟩
  change l2Norm (fun z => v z - v (joinCutSides L (restrictCutSides L z).1
    (restrictCutSides L z).2)) ≤ 0
  simp [l2Norm,l2Sq,average]

end

end LeanPapers.LowRankCuts

