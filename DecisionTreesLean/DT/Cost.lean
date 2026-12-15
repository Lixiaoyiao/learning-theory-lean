import DT.Path
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A leaf-count calculus for finite adaptive computations. A conjunction
costs one additional leaf per test, even if a successful path is long. -/
namespace DT
open Finset
open scoped Classical
variable {I A B J : Type} {m n : ℕ} {f : Cube I → A}

/-- The complete transcript computation must be realizable by a binary tree. -/
def Cost (n : ℕ) (f : Cube I → A) : Prop :=
  ∃ t : Tree I A, t.leaves ≤ n ∧ ∀ x, t.eval x = f x

namespace Cost

theorem pure (a : A) : Cost 1 (fun _ : Cube I => a) :=
  ⟨.leaf a, le_rfl, fun _ => rfl⟩

theorem weaken (h : Cost m f) (hm : m ≤ n) : Cost n f := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht.trans hm, he⟩

theorem congr {g : Cube I → A} (h : Cost m f) (eq : ∀ x, f x = g x) : Cost m g := by
  rwa [← funext eq]

theorem seq (h : Cost m f) (g : A → Cube I → B) (hg : ∀ a, Cost n (g a)) :
    Cost (m*n) (fun x => g (f x) x) := by
  obtain ⟨t,ht,he⟩ := h
  choose u hu using hg
  exact ⟨t.bind u,(t.leaves_bind u (b := n) fun a => (hu a).1).trans
    (Nat.mul_le_mul_right _ ht),fun x => by rw [Tree.eval_bind, he, (hu _).2]⟩

theorem map (h : Cost m f) (g : A → B) : Cost m (fun x => g (f x)) := by
  simpa only [mul_one] using h.seq (fun a _ => g a) fun a => pure _

theorem bit (i : I) : Cost 2 (fun x : Cube I => x i) :=
  ⟨.node i (.leaf false) (.leaf true), by simp [Tree.leaves],
   fun x => by cases h : x i <;> simp [Tree.eval, h]⟩

/-- Compute a family of outputs and return only the entries in s. -/
theorem tabulate [DecidableEq J] (s : Finset J) (a : A) (b : J → ℕ)
    (g : J → Cube I → A) (hg : ∀ j ∈ s, Cost (b j) (g j)) :
    Cost (∏ j ∈ s, b j) (fun x j => if j ∈ s then g j x else a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, notMem_empty, ↓reduceIte]
    exact pure _
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have ht := ih fun j hj => hg _ (mem_insert_of_mem hj)
    apply ((hg i (mem_insert_self ..)).seq
      (fun c x j => if j = i then c else if j ∈ s then g j x else a)
      (fun c => ht.map (fun r j => if j = i then c else r j))).congr
    intro x
    funext j
    by_cases h : j = i <;> simp [h]

theorem all [DecidableEq J] [Fintype J] (a : A) (b : J → ℕ)
    (g : J → Cube I → A) (hg : ∀ j, Cost (b j) (g j)) :
    Cost (∏ j, b j) (fun x j => g j x) := by
  simpa only [mem_univ, ↓reduceIte] using tabulate univ a b g (fun j _ => hg j)

theorem read [DecidableEq I] (s : Finset I) (f : Cube I → A)
    (hf : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) : Cost (2^s.card) f := by
  have h := tabulate s false (fun _ => 2) (fun i x => x i) (fun i _ => bit i)
  rw [prod_const] at h
  exact (h.map f).congr fun _ => hf _ _ fun _ hi => if_pos hi

/-- A literal may be absent, for example a vacuous self-comparison. -/
theorem conjunction (s : Finset J) (lit : J → Option (I × Bool)) :
    Cost (s.card + 1) (fun x : Cube I =>
      decide (∀ j ∈ s, ∀ i b, lit j = some (i,b) → x i = b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (pure (I := I) true)
  | @insert j s hj ih =>
    obtain ⟨t,ht,he⟩ := ih
    rw [card_insert_of_notMem hj]
    cases h : lit j with
    | none =>
      refine ⟨t, by omega, fun x => ?_⟩
      rw [he]
      simp [h]
    | some p =>
      obtain ⟨i,b⟩ := p
      cases b
      · refine ⟨.node i t (.leaf false), by simp only [Tree.leaves]; omega, fun x => ?_⟩
        cases hx : x i <;> simp [Tree.eval,he,h,hx]
      · refine ⟨.node i (.leaf false) t, by simp only [Tree.leaves]; omega, fun x => ?_⟩
        cases hx : x i <;> simp [Tree.eval,he,h,hx]

theorem checkTerm [DecidableEq I] (a : Term I) :
    Cost (a.dom.card+1) (fun x => decide (a.holds x)) := by
  apply (conjunction a.dom (fun i => some (i,a.val i))).congr
  intro x
  simp [Term.holds]

end Cost
end DT
