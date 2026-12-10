import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Lean.Elab.Tactic.Omega

/-! The ordinary finite set Ramsey theorem for arbitrary uniformity. -/

namespace LeanPapers.DirectSums

open scoped BigOperators

private def FinSetRamsey (k r : ℕ) (target : Fin (r+1) → ℕ) (N : ℕ) : Prop :=
  ∀ (U : Type) [DecidableEq U] (S : Finset U), N ≤ S.card →
    ∀ c : Finset U → Fin (r+1), ∃ (i : Fin (r+1)) (T : Finset U), T ⊆ S ∧ target i ≤ T.card ∧
      ∀ A ⊆ T, A.card = k → c A = i

private theorem exists_finSetRamsey (k r : ℕ) (target : Fin (r+1) → ℕ) :
    ∃ N, FinSetRamsey k r target N := by
  classical
  induction k generalizing target with
  | zero =>
    refine ⟨Finset.univ.sup target,?_⟩
    intro U _ S hS c
    refine ⟨c ∅,S,Finset.Subset.refl _,(Finset.le_sup (Finset.mem_univ _)).trans hS,?_⟩
    intro A _ hA
    rw [Finset.card_eq_zero.mp hA]
  | succ k ih =>
    induction hm : (∑ i, target i) using Nat.strong_induction_on generalizing target with
    | h m him =>
      by_cases hzero : ∃ i, target i = 0
      · obtain ⟨i,hi⟩ := hzero
        refine ⟨0,?_⟩
        intro U _ S _ c
        refine ⟨i,∅,Finset.empty_subset _,by simp [hi],?_⟩
        intro A hA hcard
        have he : A = ∅ := Finset.subset_empty.mp hA
        simp [he] at hcard
      have hpos (i : Fin (r+1)) : 0 < target i := by
        exact Nat.pos_of_ne_zero (fun h => hzero ⟨i,h⟩)
      let smaller (i j : Fin (r+1)) := if j = i then target j - 1 else target j
      have hlt (i : Fin (r+1)) : ∑ j, smaller i j < m := by
        rw [← hm]
        apply Finset.sum_lt_sum
        · intro j _
          by_cases h : j = i <;> simp [smaller,h]
        · exact ⟨i,Finset.mem_univ _,by simpa [smaller] using (Nat.pred_lt (Nat.ne_of_gt (hpos i)))⟩
      have hN (i : Fin (r+1)) : ∃ N, FinSetRamsey (k+1) r (smaller i) N :=
        him _ (hlt i) (smaller i) rfl
      choose req hreq using hN
      let M := Finset.univ.sup req
      obtain ⟨N,hN⟩ := ih (fun _ => M)
      refine ⟨N+1,?_⟩
      intro U _ S hS c
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hNext : N ≤ (S.erase x).card := by
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨i,E,hE,hM,hEcolor⟩ := hN U (S.erase x) hNext (fun A => c (insert x A))
      have hreqE : req i ≤ E.card := (Finset.le_sup (f := req) (Finset.mem_univ i)).trans hM
      obtain ⟨j,T,hT,hcard,hcol⟩ := hreq i U E hreqE c
      have hTS : T ⊆ S := hT.trans (hE.trans (Finset.erase_subset _ _))
      by_cases hij : j = i
      · subst j
        have hxT : x ∉ T := fun h => Finset.notMem_erase x S (hE (hT h))
        refine ⟨i,insert x T,Finset.insert_subset hx hTS,?_,?_⟩
        · rw [Finset.card_insert_of_notMem hxT]
          simp [smaller] at hcard
          omega
        · intro A hA hAcard
          by_cases hxA : x ∈ A
          · have hAE : A.erase x ⊆ E := by
              intro a ha
              obtain ⟨hax,haA⟩ := Finset.mem_erase.mp ha
              exact hT ((Finset.mem_insert.mp (hA haA)).resolve_left hax)
            have hc : (A.erase x).card = k := by rw [Finset.card_erase_of_mem hxA,hAcard]; omega
            simpa only [Finset.insert_erase hxA] using hEcolor _ hAE hc
          · have hAT : A ⊆ T := by
              intro a ha
              exact (Finset.mem_insert.mp (hA ha)).resolve_left (fun he => hxA (he ▸ ha))
            exact hcol _ hAT hAcard
      · exact ⟨j,T,hTS,by simpa [smaller,hij] using hcard,hcol⟩

/-- Some finite set has the Ramsey property for every coloring of its
`k`-element subsets into the given positive number of colors. -/
theorem finiteSubsetRamsey (k r m : ℕ) :
    ∃ N, ∀ c : Finset (Fin N) → Fin (r+1),
      ∃ (i : Fin (r+1)) (T : Finset (Fin N)), T.card = m ∧
        ∀ A ⊆ T, A.card = k → c A = i := by
  obtain ⟨N,hN⟩ := exists_finSetRamsey k r (fun _ => m)
  refine ⟨N,fun c => ?_⟩
  obtain ⟨i,T,_,hm,hT⟩ := hN (Fin N) Finset.univ (by simp) c
  obtain ⟨T',hsub,hcard⟩ := Finset.exists_subset_card_eq hm
  exact ⟨i,T',hcard,fun A hA => hT A (hA.trans hsub)⟩

end LeanPapers.DirectSums
