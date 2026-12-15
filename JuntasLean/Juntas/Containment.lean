import Juntas.Protocol
import Juntas.Probability

/-! The class inclusions used by Theorems 1 and 7 and Corollary 8. -/
open Finset
namespace Juntas

inductive DecisionTree (ι : Type) where
  | leaf (b : Bool)
  | branch (i : ι) (lo hi : DecisionTree ι)

namespace DecisionTree
variable {ι : Type}

def run (x : Cube ι) : DecisionTree ι → Bool
  | leaf b => b
  | branch i lo hi => if x i then run x hi else run x lo

def leaves : DecisionTree ι → ℕ
  | leaf _ => 1
  | branch _ lo hi => leaves lo + leaves hi

def reads [DecidableEq ι] : DecisionTree ι → Finset ι
  | leaf _ => ∅
  | branch i lo hi => insert i (reads lo ∪ reads hi)

theorem read_bound [DecidableEq ι] (T : DecisionTree ι) : (reads T).card + 1 ≤ leaves T := by
  induction T with
  | leaf b => simp [reads,leaves]
  | branch i l r hl hr =>
    rw [reads,leaves]
    have ht := card_insert_le i (reads l ∪ reads r)
    have hu := card_union_le (reads l) (reads r)
    omega

theorem dep [DecidableEq ι] (T : DecisionTree ι) : Depends (fun x => run x T) (reads T) := by
  induction T with
  | leaf b => exact fun _ _ _ => rfl
  | branch i l r hl hr =>
    intro x y h
    dsimp only
    rw [run,run,h i (by simp [reads])]
    split
    · exact hr x y fun j hj => h j (by simp [reads,hj])
    · exact hl x y fun j hj => h j (by simp [reads,hj])

theorem compile {f : Cube ι → Bool} {S : Finset ι} (h : Depends f S) :
    ∃ T : DecisionTree ι, leaves T = 2^S.card ∧ ∀ x, run x T = f x := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨leaf (f (fun _ => false)),by simp [leaves],fun x => h _ _ (by simp)⟩
  | insert i S hi ih =>
    let g (b : Bool) (x : Cube ι) := f (Function.update x i b)
    have hg (b) : Depends (g b) S := by
      intro x y hxy
      apply h
      intro j hj
      by_cases he : j = i
      · subst j; simp
      rw [Function.update_of_ne he,Function.update_of_ne he]
      exact hxy j ((mem_insert.mp hj).resolve_left he)
    obtain ⟨l,hl,he⟩ := ih (hg false)
    obtain ⟨r,hr,hf⟩ := ih (hg true)
    refine ⟨branch i l r,?_,?_⟩
    · rw [leaves,hl,hr,card_insert_of_notMem hi,pow_succ,mul_two]
    intro x
    rw [run,he,hf]
    have ht : g (x i) x = f x := by simp [g]
    cases hx : x i <;> simp [hx] at ht ⊢ <;> exact ht

end DecisionTree

structure Term (ι : Type) where
  vars : Finset ι
  pattern : Cube vars

noncomputable def Term.holds {ι : Type} (x : Cube ι) (T : Term ι) : Bool := by
  classical
  exact decide (∀ i : T.vars, x i = T.pattern i)

noncomputable def dnf {ι : Type} (T : Finset (Term ι)) (x : Cube ι) : Bool := by
  classical
  exact decide (∃ p ∈ T, Term.holds x p = true)

variable {ι : Type} {r : ℕ} {f : Cube ι → Bool}
theorem IsJunta.tree (h : IsJunta f r) :
    ∃ T : DecisionTree ι, T.leaves ≤ 2^r ∧ ∀ x, DecisionTree.run x T = f x := by
  obtain ⟨S,hS,he⟩ := h
  obtain ⟨T,hT,hh⟩ := DecisionTree.compile he
  exact ⟨T,hT.le.trans (Nat.pow_le_pow_right (by decide) hS),hh⟩

theorem IsJunta.dnf (h : IsJunta f r) :
    ∃ T : Finset (Term ι), T.card ≤ 2^r ∧ Juntas.dnf T = f := by
  classical
  obtain ⟨S,hS,he⟩ := h
  let A (z : Cube S) := ∃ x : Cube ι, f x = true ∧ ∀ i : S, x i = z i
  let B := univ.filter A
  let T := B.image (fun z => (⟨S,z⟩ : Term ι))
  have hc : T.card ≤ 2^r := by
    apply card_image_le.trans
    exact (card_le_univ B).trans ((cube_card S).le.trans (Nat.pow_le_pow_right (by decide) hS))
  refine ⟨T,hc,?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [Juntas.dnf,decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,hm⟩ := (mem_filter.mp hz).2
    rw [Term.holds,decide_eq_true_eq] at hx
    exact (he x y (fun i hi => (hx ⟨i,hi⟩).trans (hm ⟨i,hi⟩).symm)).trans hy
  intro hx
  let z : Cube S := fun i => x i
  refine ⟨⟨S,z⟩,mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,x,hx,fun _ => rfl⟩,rfl⟩,?_⟩
  rw [Term.holds,decide_eq_true_eq]
  exact fun _ => rfl

theorem log_junta_contained {n : ℕ} (hn : 0 < n) (h : IsJunta f (Nat.log 2 n)) :
    (∃ T : DecisionTree ι, T.leaves ≤ n ∧ ∀ x, DecisionTree.run x T = f x) ∧
    ∃ D : Finset (Term ι), D.card ≤ n ∧ dnf D = f := by
  have hp := Nat.pow_log_le_self 2 hn.ne'
  obtain ⟨T,ht,he⟩ := h.tree
  obtain ⟨D,hd,hf⟩ := h.dnf
  exact ⟨⟨_,ht.trans hp,he⟩,_,hd.trans hp,hf⟩

end Juntas
