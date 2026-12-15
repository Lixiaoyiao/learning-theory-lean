import DT.Base

/-! Decision trees, reachable transcripts, and the exact cardinality of their cells.
Repeated tests are permitted. Depth below means the number of distinct queried bits. -/
namespace DT
open Finset
abbrev Cube (I : Type) := I → Bool

inductive Tree (I A : Type) where
  | leaf : A → Tree I A
  | node : I → Tree I A → Tree I A → Tree I A

variable {I A B : Type}

namespace Tree

def eval : Tree I A → Cube I → A
  | .leaf a, _ => a
  | .node i l r, x => if x i then r.eval x else l.eval x

def leaves : Tree I A → ℕ
  | .leaf _ => 1
  | .node _ l r => l.leaves + r.leaves

def bind : Tree I A → (A → Tree I B) → Tree I B
  | .leaf a, f => f a
  | .node i l r, f => .node i (l.bind f) (r.bind f)

@[simp] theorem eval_bind (t : Tree I A) (f : A → Tree I B) (x : Cube I) :
    (t.bind f).eval x = (f (t.eval x)).eval x := by
  induction t with
  | leaf => rfl
  | node i l r hl hr => cases h : x i <;> simp [eval, bind, h, hl, hr]

theorem leaves_bind (t : Tree I A) (f : A → Tree I B) {b : ℕ}
    (hf : ∀ a, (f a).leaves ≤ b) : (t.bind f).leaves ≤ t.leaves * b := by
  induction t with
  | leaf a => simpa [bind, leaves] using hf a
  | node i l r hl hr => simpa only [bind, leaves, add_mul] using Nat.add_le_add hl hr

def trace : Tree I A → Cube I → List Bool
  | .leaf _, _ => []
  | .node i l r, x => x i :: (if x i then r.trace x else l.trace x)

variable [DecidableEq I]

def path : Tree I A → Cube I → Finset I
  | .leaf _, _ => ∅
  | .node i l r, x => insert i (if x i then r.path x else l.path x)

theorem trace_iff (t : Tree I A) (x y : Cube I) :
    t.trace y = t.trace x ↔ ∀ i ∈ t.path x, y i = x i := by
  induction t with
  | leaf => simp [trace, path]
  | node i l r hl hr =>
    cases hx : x i <;> cases hy : y i <;> simp [trace, path, hx, hy, hl, hr]

theorem same (t : Tree I A) (x y : Cube I) (h : t.trace y = t.trace x) :
    t.eval y = t.eval x ∧ t.path y = t.path x := by
  induction t with
  | leaf => exact ⟨rfl, rfl⟩
  | node i l r hl hr =>
    cases hx : x i <;> cases hy : y i <;> simp [trace, hx, hy] at h
    · simp [eval, path, hx, hy, (hl h).1, (hl h).2]
    · simp [eval, path, hx, hy, (hr h).1, (hr h).2]

variable [Fintype I]

theorem trace_card (t : Tree I A) : (univ.image t.trace).card ≤ t.leaves := by
  induction t with
  | leaf =>
    apply le_trans (b := ( {([] : List Bool)} : Finset (List Bool)).card)
    · apply card_le_card
      simp [Finset.subset_iff, trace]
    · simp [leaves]
  | node i l r hl hr =>
    have hs : univ.image (node i l r).trace ⊆
        (univ.image l.trace).image (List.cons false) ∪
        (univ.image r.trace).image (List.cons true) := by
      intro a ha
      obtain ⟨x, _, rfl⟩ := mem_image.mp ha
      cases hx : x i
      · exact mem_union_left _ (mem_image.mpr ⟨l.trace x, mem_image_of_mem _ (mem_univ _),
          by simp [trace, hx]⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨r.trace x, mem_image_of_mem _ (mem_univ _),
          by simp [trace, hx]⟩)
    exact (card_le_card hs).trans ((card_union_le ..).trans
      (Nat.add_le_add (card_image_le.trans hl) (card_image_le.trans hr)))

end Tree

variable [DecidableEq I] [Fintype I]

def box (s : Finset I) (x : Cube I) : Finset (Cube I) :=
  univ.filter fun y => ∀ i ∈ s, y i = x i

@[simp] theorem mem_box {x y : Cube I} {s : Finset I} :
    y ∈ box s x ↔ ∀ i ∈ s, y i = x i := by simp [box]

theorem card_box (s : Finset I) (x : Cube I) :
    (box s x).card * 2 ^ s.card = Fintype.card (Cube I) := by
  let e : ↥(box s x) ≃ (↥(sᶜ) → Bool) := {
    toFun := fun y i => y.val i.val
    invFun := fun f => ⟨fun i => if h : i ∈ sᶜ then f ⟨i,h⟩ else x i, by
      apply mem_box.mpr
      intro i hi
      simp [hi]⟩
    left_inv := by
      intro y
      ext i
      by_cases hi : i ∈ s
      · simp [hi, mem_box.mp y.property i hi]
      · simp [hi]
    right_inv := by
      intro f
      funext i
      simp [i.property] }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h
  rw [h, ← pow_add, card_compl, Nat.sub_add_cancel (card_le_univ s),
    Fintype.card_fun, Fintype.card_bool]

def cell (t : Tree I A) (z : List Bool) : Finset (Cube I) :=
  univ.filter fun y => t.trace y = z

theorem cell_eq (t : Tree I A) (x : Cube I) : cell t (t.trace x) = box (t.path x) x := by
  ext y
  simp [cell, t.trace_iff]

theorem sum_cells (t : Tree I A) (f : Cube I → ℕ) :
    (∑ z ∈ univ.image t.trace, ∑ y ∈ cell t z, f y) = ∑ y, f y :=
  sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem t.trace h) f

end DT
