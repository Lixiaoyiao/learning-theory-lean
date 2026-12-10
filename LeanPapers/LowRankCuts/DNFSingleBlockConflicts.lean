import LeanPapers.LowRankCuts.DNFConflictTuran

/-! Conflict charging for accepting single-block switches in Appendix C. -/

namespace LeanPapers.LowRankCuts

open scoped Classical BigOperators Sym2

noncomputable section

private def touchedOtherBlocks {I A : Type*} (owner : I → A)
    (terms : A → Conjunction I) (i : A) : Finset A :=
  ((terms i).support.image owner).erase i

private theorem own_block_touched {I A : Type*} (owner : I → A)
    (terms : A → Conjunction I) (z : Cube I) (shift : A → Cube I)
    (hOff : ∀ i x, owner x ≠ i → shift i x = z x)
    (hBase : ∀ i, ¬(terms i).holds z) (hSwitch : ∀ i, (terms i).holds (shift i)) (i : A) :
    i ∈ (terms i).support.image owner := by
  classical
  by_contra hn
  apply hBase i
  intro x hx
  have hx' : owner x ≠ i := fun h => hn (Finset.mem_image.mpr ⟨x,hx,h⟩)
  exact (hOff i x hx').symm.trans (hSwitch i x hx)

private theorem conflict_mentions_other_block {I A : Type*} (owner : I → A)
    (terms : A → Conjunction I) (z : Cube I) (shift : A → Cube I)
    (hOff : ∀ i x, owner x ≠ i → shift i x = z x)
    (hSwitch : ∀ i, (terms i).holds (shift i)) {i j : A}
    (h : (compatibilityGraph terms)ᶜ.Adj i j) :
    j ∈ touchedOtherBlocks owner terms i ∨ i ∈ touchedOtherBlocks owner terms j := by
  classical
  obtain ⟨hne,hn⟩ := (SimpleGraph.compl_adj _ _ _).mp h
  have hConflict : ¬ ∀ x ∈ (terms i).support, x ∈ (terms j).support →
      (terms i).value x = (terms j).value x := fun he =>
        hn ⟨hne,(Conjunction.compatible_iff_values_agree _ _).mpr he⟩
  push Not at hConflict
  obtain ⟨x,hi,hj,hx⟩ := hConflict
  by_cases hxi : owner x = i
  · exact Or.inr (Finset.mem_erase.mpr ⟨hne,Finset.mem_image.mpr ⟨x,hj,hxi⟩⟩)
  by_cases hxj : owner x = j
  · exact Or.inl (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_image.mpr ⟨x,hi,hxj⟩⟩)
  exact (hx (((hSwitch i x hi).symm.trans (hOff i x hxi)).trans
    ((hOff j x hxj).symm.trans (hSwitch j x hj)))).elim

/-- Each conflicting pair can be charged to a selected term mentioning
the other block. The term has already spent a literal on its own block. -/
theorem conflicts_upper_of_accepting_block_switches {I A : Type*} [Fintype A]
    (owner : I → A) (terms : A → Conjunction I) (z : Cube I) (shift : A → Cube I) {W : ℕ}
    (hOff : ∀ i x, owner x ≠ i → shift i x = z x)
    (hBase : ∀ i, ¬(terms i).holds z) (hSwitch : ∀ i, (terms i).holds (shift i))
    (hWidth : ∀ i, (terms i).support.card ≤ W) :
    (compatibilityGraph terms)ᶜ.edgeFinset.card ≤ Fintype.card A*(W-1) := by
  classical
  let charges : Finset (Σ _ : A, A) := Finset.univ.sigma (touchedOtherBlocks owner terms)
  let chargeEdge (p : Σ _ : A, A) : Sym2 A := s(p.1,p.2)
  have hSub : (compatibilityGraph terms)ᶜ.edgeFinset ⊆ charges.image chargeEdge := by
    intro edge
    refine Sym2.inductionOn edge (fun i j hEdge => ?_)
    have hAdj : (compatibilityGraph terms)ᶜ.Adj i j := SimpleGraph.mem_edgeFinset.mp hEdge
    rcases conflict_mentions_other_block owner terms z shift hOff hSwitch hAdj with h | h
    · exact Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨⟨j,i⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,h⟩,Sym2.eq_swap⟩
  refine ((Finset.card_le_card hSub).trans Finset.card_image_le).trans ?_
  have hOwn := own_block_touched owner terms z shift hOff hBase hSwitch
  have hCount (i) : (touchedOtherBlocks owner terms i).card ≤ W-1 := by
    unfold touchedOtherBlocks
    rw [Finset.card_erase_of_mem (hOwn i)]
    exact Nat.sub_le_sub_right (Finset.card_image_le.trans (hWidth i)) _
  unfold charges
  rw [Finset.card_sigma]
  exact (Finset.sum_le_sum (fun i _ => hCount i)).trans_eq (by simp)

/-- With M nonempty accepting switches, the width needed by a selected
term family of pointwise ambiguity t satisfies M ≤ t(2W−1). -/
theorem width_bound_of_accepting_block_switches {I A : Type*} [Fintype A] [Nonempty A]
    (owner : I → A) (terms : A → Conjunction I) (z : Cube I) (shift : A → Cube I) {W t : ℕ}
    (ht : 0 < t) (hOff : ∀ i x, owner x ≠ i → shift i x = z x)
    (hBase : ∀ i, ¬(terms i).holds z) (hSwitch : ∀ i, (terms i).holds (shift i))
    (hWidth : ∀ i, (terms i).support.card ≤ W) (hAmb : ∀ u, ambiguityCount terms u ≤ t) :
    Fintype.card A ≤ t*(2*W-1) := by
  let M := Fintype.card A
  have hmp : (0:ℝ) < M := by exact_mod_cast Fintype.card_pos
  have htp : (0:ℝ) < t := by exact_mod_cast ht
  obtain ⟨i⟩ := (inferInstance : Nonempty A)
  have hi := own_block_touched owner terms z shift hOff hBase hSwitch i
  obtain ⟨x,hx,_⟩ := Finset.mem_image.mp hi
  have hw : 1 ≤ W := (Finset.one_le_card.mpr ⟨x,hx⟩).trans (hWidth i)
  have hu := conflicts_upper_of_accepting_block_switches owner terms z shift hOff hBase hSwitch hWidth
  have hU : ((compatibilityGraph terms)ᶜ.edgeFinset.card:ℝ) ≤ (M:ℝ)*((W:ℝ)-1) := by
    have huc : ((compatibilityGraph terms)ᶜ.edgeFinset.card:ℝ) ≤ (M:ℝ)*((W-1:ℕ):ℝ) := by
      exact_mod_cast hu
    simpa only [Nat.cast_sub hw,Nat.cast_one] using huc
  have hl := (conflicts_turan_lower terms ht hAmb).trans hU
  rw [sub_le_iff_le_add, div_le_iff₀ (show 0 < 2*(t:ℝ) by positivity)] at hl
  have hmul : (M:ℝ)*(M:ℝ) ≤ (M:ℝ)*((t:ℝ)*(2*(W:ℝ)-1)) := by
    change (M:ℝ)^2 ≤ ((M:ℝ)*((W:ℝ)-1)+(M:ℝ)/2)*(2*(t:ℝ)) at hl
    convert hl using 1 <;> ring
  have hf := (mul_le_mul_iff_of_pos_left hmp).mp hmul
  have hp : 1 ≤ 2*W := by omega
  have hCast : (M:ℝ) ≤ (t:ℝ)*((2*W-1:ℕ):ℝ) := by
    simpa only [Nat.cast_sub hp,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hf
  exact_mod_cast hCast

/-- The chosen witnesses for different accepting switches are distinct.
A term true at two disjoint switches would already accept the baseline. -/
theorem selecting_single_block_witnesses_injective {I A B : Type*}
    (owner : I → A) (terms : B → Conjunction I) (selected : A → B) (z : Cube I)
    (shift : A → Cube I) (hOff : ∀ i x, owner x ≠ i → shift i x = z x)
    (hBase : ∀ j, ¬(terms j).holds z) (hSwitch : ∀ i, (terms (selected i)).holds (shift i)) :
    Function.Injective selected := by
  intro i j he
  by_contra hne
  apply hBase (selected i)
  intro x hx
  by_cases hOwn : owner x = i
  · have hOther : owner x ≠ j := fun h => hne (hOwn.symm.trans h)
    rw [he] at hx ⊢
    exact (hOff j x hOther).symm.trans (hSwitch j x hx)
  · exact (hOff i x hOwn).symm.trans (hSwitch i x hx)

/-- The finite switch configuration of Appendix C implies both the
linear term-count lower bound and its sharp width/ambiguity constraint. -/
theorem dnf_accepting_block_switch_bounds {I A B : Type*}
    [Fintype A] [Nonempty A] [Fintype B] (owner : I → A)
    (terms : B → Conjunction I) (selected : A → B) (z : Cube I) (shift : A → Cube I)
    {W t : ℕ} (ht : 0 < t) (hOff : ∀ i x, owner x ≠ i → shift i x = z x)
    (hBase : ∀ j, ¬(terms j).holds z) (hSwitch : ∀ i, (terms (selected i)).holds (shift i))
    (hWidth : ∀ i, (terms (selected i)).support.card ≤ W) (hAmb : ∀ u, ambiguityCount terms u ≤ t) :
    Fintype.card A ≤ Fintype.card B ∧ Fintype.card A ≤ t*(2*W-1) := by
  have hinj := selecting_single_block_witnesses_injective owner terms selected z shift hOff hBase hSwitch
  refine ⟨Fintype.card_le_of_injective _ hinj, width_bound_of_accepting_block_switches owner
    (terms ∘ selected) z shift ht hOff (fun i => hBase (selected i)) hSwitch hWidth ?_⟩
  intro u
  refine (Finset.card_le_card_of_injOn selected ?_ hinj.injOn).trans (hAmb u)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

end

end LeanPapers.LowRankCuts

