import LeanPapers.LowRankCuts.DNFSeparators
import LeanPapers.LowRankCuts.ReadDNF
import Mathlib.Data.Finset.Max

/-! Compare the hypotheses of Propositions E.1 and E.2 for actual DNF term lists. -/

namespace LeanPapers.LowRankCuts

open scoped Classical

noncomputable section

/-- Boolean conjunctions are compatible if one assignment satisfies both. -/
def Conjunction.Compatible {I : Type*} (a b : Conjunction I) : Prop :=
  ∃ z, a.holds z ∧ b.holds z

/-- Variables on the left of a prefix cut that appear in a crossing term. -/
def separatorVariables {n m : ℕ} (terms : Fin m → Conjunction (Fin n)) (cut : ℕ) :
    Finset (Fin n) :=
  (Finset.univ.filter (fun i => (∃ x ∈ (terms i).support, x.val < cut) ∧
    (∃ x ∈ (terms i).support, cut ≤ x.val))).biUnion
      (fun i => (terms i).support.filter (fun x => x.val < cut))

def PrefixSeparatorBudget {n m : ℕ} (terms : Fin m → Conjunction (Fin n)) (b : ℕ) : Prop :=
  ∀ cut, (separatorVariables terms cut).card ≤ b

/-- A surviving term is true and none of its assigned earlier blockers is true. -/
def blockerSurvives {n m : ℕ} (terms : Fin m → Conjunction (Fin n))
    (blockers : Fin m → Finset (Fin m)) (i : Fin m) (z : Cube (Fin n)) : Prop :=
  (terms i).holds z ∧ ∀ j ∈ blockers i, ¬(terms j).holds z

/-- The blocker's width is counted after fixing the blocked term.
The firing budget counts surviving terms at each input. -/
def LocalBlockerBudget {n m : ℕ} (terms : Fin m → Conjunction (Fin n)) (a b : ℕ) : Prop :=
  ∃ blockers : Fin m → Finset (Fin m),
    (∀ i j, j ∈ blockers i → j < i) ∧
    (∀ i j, j ∈ blockers i → (terms i).Compatible (terms j) →
      ((terms j).remaining (terms i).support).support.card ≤ b) ∧
    ∀ z, (Finset.univ.filter (fun i => blockerSurvives terms blockers i z)).card ≤ a

def prefixSeparatorClass (n s b : ℕ) : Set (Cube (Fin n) → ℝ) :=
  {c | ∃ m ≤ s, ∃ terms : Fin m → Conjunction (Fin n),
    PrefixSeparatorBudget terms b ∧ c = dnfSign Finset.univ (fun i => (terms i).holds)}

def localBlockerClass (n s a b : ℕ) : Set (Cube (Fin n) → ℝ) :=
  {c | ∃ m ≤ s, ∃ terms : Fin m → Conjunction (Fin n),
    LocalBlockerBudget terms a b ∧ c = dnfSign Finset.univ (fun i => (terms i).holds)}

/-- Cutting immediately before the last variable in a term bounds its width. -/
theorem term_width_le_separator_succ {n m b : ℕ} (terms : Fin m → Conjunction (Fin n))
    (h : PrefixSeparatorBudget terms b) (i : Fin m) : (terms i).support.card ≤ b+1 := by
  classical
  let S := (terms i).support
  by_cases hCard : S.card ≤ 1
  · exact hCard.trans (Nat.le_add_left 1 b)
  have hNE : S.Nonempty := Finset.card_pos.mp (by omega)
  let last := S.max' hNE
  have hLast : last ∈ S := S.max'_mem hNE
  have hErase : (S.erase last).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hLast]
    omega)
  have hLT (x : Fin n) (hx : x ∈ S.erase last) : x.val < last.val :=
    lt_of_le_of_ne (S.le_max' x (Finset.mem_of_mem_erase hx))
      (fun he => (Finset.ne_of_mem_erase hx) (Fin.ext he))
  obtain ⟨u,hu⟩ := hErase
  have hCross : i ∈ Finset.univ.filter (fun j => (∃ x ∈ (terms j).support, x.val < last.val) ∧
      ∃ x ∈ (terms j).support, last.val ≤ x.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨⟨u,Finset.mem_of_mem_erase hu,hLT u hu⟩,⟨last,hLast,le_rfl⟩⟩⟩
  have hs : S.erase last ⊆ separatorVariables terms last.val := by
    intro x hx
    apply Finset.mem_biUnion.mpr
    exact ⟨i,hCross,Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx,hLT x hx⟩⟩
  have hc := (Finset.card_le_card hs).trans (h last.val)
  rw [Finset.card_erase_of_mem hLast] at hc
  change S.card ≤ b+1
  omega

/-- Blocking each term by all earlier terms leaves at most one survivor. -/
theorem all_earlier_blockers_budget {n m w : ℕ} (terms : Fin m → Conjunction (Fin n))
    (hWidth : ∀ i, (terms i).support.card ≤ w) : LocalBlockerBudget terms 1 w := by
  classical
  let earlier (i : Fin m) := Finset.univ.filter (fun j => j < i)
  refine ⟨earlier,(fun _ _ h => (Finset.mem_filter.mp h).2),?_,?_⟩
  · intro i j _ _
    exact (Finset.card_le_card (Finset.sdiff_subset : (terms j).support \ (terms i).support ⊆
      (terms j).support)).trans (hWidth j)
  · intro z
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have ha := (Finset.mem_filter.mp hi).2
    have hb := (Finset.mem_filter.mp hj).2
    rcases lt_trichotomy i j with h | h | h
    · exact (hb.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) ha.1).elim
    · exact h
    · exact (ha.2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) hb.1).elim

/-- On the same term cap, the E.1 hypothesis implies the E.2 hypothesis
with one surviving term and residual blocker width at most b+1. -/
theorem prefixSeparatorClass_subset_localBlockerClass (n s b : ℕ) :
    prefixSeparatorClass n s b ⊆ localBlockerClass n s 1 (b+1) := by
  rintro c ⟨m,hm,terms,hb,hc⟩
  exact ⟨m,hm,terms,all_earlier_blockers_budget terms (term_width_le_separator_succ terms hb),hc⟩

/-- A single term has existential local blockers with width zero. -/
theorem one_term_localBlockerBudget {n : ℕ} (terms : Fin 1 → Conjunction (Fin n)) :
    LocalBlockerBudget terms 1 0 := by
  classical
  refine ⟨fun _ => ∅,fun _ _ h => (Finset.notMem_empty _ h).elim,
    fun _ _ h => (Finset.notMem_empty _ h).elim,fun z => ?_⟩
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Every presenting DNF for a full positive conjunction has a full-width term. -/
theorem full_conjunction_forces_wide_term {n m : ℕ} (terms : Fin m → Conjunction (Fin n))
    (h : dnfSign Finset.univ (fun i => (terms i).holds) =
      fun z => if (∀ j : Fin n, z j = true) then (1 : ℝ) else -1) :
    ∃ i, (terms i).support = Finset.univ := by
  classical
  let one : Cube (Fin n) := fun _ => true
  have hOne := congrFun h one
  simp only [one,dnfSign,Finset.mem_univ,true_and] at hOne
  split at hOne
  next hTake =>
    obtain ⟨i,hi⟩ := hTake
    refine ⟨i,Finset.eq_univ_of_forall (fun j => ?_)⟩
    by_contra hj
    let z := Function.update one j false
    have hz : (terms i).holds z := by
      intro x hx
      have hxj : x ≠ j := fun e => hj (e ▸ hx)
      simpa only [z,Function.update_of_ne hxj] using hi x hx
    have hPred : (∃ k ∈ (Finset.univ : Finset (Fin m)), (terms k).holds z) :=
      ⟨i,Finset.mem_univ _,hz⟩
    have hFalse : ¬ ∀ x : Fin n, z x = true := by
      intro hA
      simpa [z] using hA j
    have he := congrFun h z
    simp only [dnfSign,if_pos hPred,if_neg hFalse] at he
    norm_num at he
  next => norm_num at hOne

/-- E.2 genuinely includes presentations outside any fixed E.1 budget,
even allowing the latter to use a different presentation. -/
theorem localBlocker_not_prefixSeparatorClass (b s : ℕ) :
    ∃ c : Cube (Fin (b+2)) → ℝ,
      c ∈ localBlockerClass (b+2) 1 1 0 ∧ c ∉ prefixSeparatorClass (b+2) s b := by
  classical
  let A : Conjunction (Fin (b+2)) := ⟨Finset.univ,fun _ => true⟩
  let c (z : Cube (Fin (b+2))) : ℝ := if (∀ j, z j = true) then 1 else -1
  refine ⟨c,⟨1,le_rfl,(fun _ => A),one_term_localBlockerBudget _,?_⟩,?_⟩
  · funext z
    simp [c,dnfSign,A,Conjunction.holds]
  · rintro ⟨m,_,terms,hb,hc⟩
    obtain ⟨i,hi⟩ := full_conjunction_forces_wide_term terms hc.symm
    have hw := term_width_le_separator_succ terms hb i
    rw [hi,Finset.card_univ,Fintype.card_fin] at hw
    omega

end

end LeanPapers.LowRankCuts

