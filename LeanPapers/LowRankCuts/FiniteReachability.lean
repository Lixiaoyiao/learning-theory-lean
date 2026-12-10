import LeanPapers.LowRankCuts.ReadClusters

/-! Executable reachability by iterated expansion of a finite vertex set. -/

namespace LeanPapers.LowRankCuts

variable {I : Type*} [Fintype I] [DecidableEq I]

def expandReachable (edge : I → I → Bool) (S : Finset I) : Finset I :=
  S ∪ Finset.univ.filter (fun v => (S.filter (fun u => edge u v = true)).Nonempty)

theorem mem_expandReachable (edge : I → I → Bool) (S : Finset I) (v : I) :
    v ∈ expandReachable edge S ↔ v ∈ S ∨ ∃ u ∈ S, edge u v = true := by
  simp [expandReachable, Finset.Nonempty, Finset.mem_filter]

private theorem expandReachable_inflationary (edge : I → I → Bool) (S : Finset I) :
    S ⊆ expandReachable edge S := fun v hv => (mem_expandReachable edge S v).mpr (Or.inl hv)

def reachablePrefix (edge : I → I → Bool) (start : I) : ℕ → Finset I
  | 0 => {start}
  | k+1 => expandReachable edge (reachablePrefix edge start k)

def finiteReachable (edge : I → I → Bool) (start : I) : Finset I :=
  reachablePrefix edge start (Fintype.card I)

private theorem reachablePrefix_fixed_after (edge : I → I → Bool) (start : I) {k : ℕ}
    (h : reachablePrefix edge start (k+1) = reachablePrefix edge start k) (m : ℕ) :
    reachablePrefix edge start (k+m+1) = reachablePrefix edge start (k+m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    change expandReachable edge (reachablePrefix edge start (k+m+1)) =
      expandReachable edge (reachablePrefix edge start (k+m))
    rw [ih]

/-- One pass per vertex suffices. A later change would force strict growth
at every earlier pass, exceeding the cardinality of the entire universe. -/
theorem finiteReachable_closed (edge : I → I → Bool) (start : I) :
    expandReachable edge (finiteReachable edge start) = finiteReachable edge start := by
  let q := Fintype.card I
  change reachablePrefix edge start (q+1) = reachablePrefix edge start q
  by_contra h
  have hstrict (k : ℕ) (hk : k < q) : reachablePrefix edge start k ⊂ reachablePrefix edge start (k+1) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨expandReachable_inflationary edge _, ?_⟩
    intro he
    have hf := reachablePrefix_fixed_after edge start he.symm (q-k)
    rw [Nat.add_sub_of_le hk.le] at hf
    exact h hf
  have hcard (k : ℕ) (hk : k ≤ q) : k+1 ≤ (reachablePrefix edge start k).card := by
    induction k with
    | zero => simp [reachablePrefix]
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans_lt (Finset.card_lt_card (hstrict k hk))
  exact (Nat.not_succ_le_self q) ((hcard q le_rfl).trans (Finset.card_le_univ _))

theorem mem_finiteReachable (edge : I → I → Bool) (start finish : I) :
    finish ∈ finiteReachable edge start ↔ Relation.ReflTransGen (fun u v => edge u v = true) start finish := by
  constructor
  · have h (k : ℕ) : ∀ v ∈ reachablePrefix edge start k,
        Relation.ReflTransGen (fun u w => edge u w = true) start v := by
      induction k with
      | zero =>
        intro v hv
        have he : v = start := Finset.mem_singleton.mp hv
        subst v
        exact .refl
      | succ k ih =>
        intro v hv
        rcases (mem_expandReachable edge _ v).mp hv with hv | ⟨u,hu,he⟩
        · exact ih v hv
        · exact (ih u hu).tail he
    exact h _ finish
  · have hs (k : ℕ) : start ∈ reachablePrefix edge start k := by
      induction k with
      | zero => exact Finset.mem_singleton_self _
      | succ k ih => exact expandReachable_inflationary edge _ ih
    intro h
    induction h with
    | refl => exact hs _
    | @tail u v _ huv ih =>
      rw [← finiteReachable_closed edge start]
      exact (mem_expandReachable edge _ _).mpr (Or.inr ⟨u,ih,huv⟩)

end LeanPapers.LowRankCuts
