import LeanPapers.LowRankCuts.EnergyCertificate

/-! Bounding the directed native-pair graph before sampling energies. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The union of the complete graphs of the fixed long-cluster supports. -/
def nativePairs (S : J → Finset I) : Finset (I × I) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ∃ j, p.1 ∈ S j ∧ p.2 ∈ S j)

theorem mem_nativePairs (S : J → Finset I) (u v : I) :
    (u,v) ∈ nativePairs S ↔ u ≠ v ∧ ∃ j, u ∈ S j ∧ v ∈ S j := by
  simp [nativePairs]

theorem nativePairs_symmetric (S : J → Finset I) (u v : I)
    (h : (u,v) ∈ nativePairs S) : (v,u) ∈ nativePairs S := by
  obtain ⟨hne,j,hu,hv⟩ := (mem_nativePairs S u v).mp h
  exact (mem_nativePairs S v u).mpr ⟨hne.symm,j,hv,hu⟩

/-- Read incidence times maximum cluster width bounds each directed row
and each directed column of the native pairs. -/
theorem nativePairs_degree_le (S : J → Finset I) (r w : ℕ)
    (hread : ∀ v, (Finset.univ.filter (fun j => v ∈ S j)).card ≤ r)
    (hwidth : ∀ j, (S j).card ≤ w) (v : I) :
    ((nativePairs S).filter (fun p => p.1 = v)).card ≤ r*w ∧
      ((nativePairs S).filter (fun p => p.2 = v)).card ≤ r*w := by
  let Q := Finset.univ.filter (fun j => v ∈ S j)
  let T := Q.biUnion S
  have hT : T.card ≤ r*w := calc
    _ ≤ ∑ j ∈ Q, (S j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Q, w := Finset.sum_le_sum (fun j _ => hwidth j)
    _ = Q.card*w := by simp
    _ ≤ r*w := Nat.mul_le_mul_right _ (hread v)
  have hrow : ((nativePairs S).filter (fun p => p.1 = v)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun p : I × I => p.2)
    · intro p hp
      obtain ⟨h,he⟩ := Finset.mem_filter.mp hp
      obtain ⟨_,j,hv,hy⟩ := (mem_nativePairs S p.1 p.2).mp h
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hv⟩,hy⟩
    · intro p hp q hq hs
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hs
  have hcol : ((nativePairs S).filter (fun p => p.2 = v)).card ≤ ((nativePairs S).filter (fun p => p.1 = v)).card := by
    apply Finset.card_le_card_of_injOn (Prod.swap : I × I → I × I)
    · intro p hp
      obtain ⟨h,he⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨nativePairs_symmetric S p.1 p.2 h,he⟩
    · exact Prod.swap_injective.injOn
  exact ⟨hrow.trans hT, hcol.trans (hrow.trans hT)⟩

/-- A surviving fiber cluster contained in a static cluster has all of its
unobserved coordinate pairs in the missed-pair set of the same graph. -/
theorem mem_missedNativePairs (S : J → Finset I) (observed : I → I → Prop)
    (B : Finset I) (hB : ∃ j, B ⊆ S j) (u v : I) (hu : u ∈ B) (hv : v ∈ B)
    (hne : u ≠ v) (hmiss : ¬observed u v) :
    (u,v) ∈ (nativePairs S).filter (fun p => ¬observed p.1 p.2) := by
  obtain ⟨j,hs⟩ := hB
  exact Finset.mem_filter.mpr ⟨(mem_nativePairs S _ _).mpr ⟨hne,j,hs hu,hs hv⟩,hmiss⟩

end
end LeanPapers.LowRankCuts
