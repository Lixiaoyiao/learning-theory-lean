import DT.Tree

/-! Sensitive edges counted at one endpoint. The path stores distinct
positions, so the argument permits redundant tests in the supplied tree. -/
namespace DT
open Finset
variable {I : Type} [DecidableEq I]

def flip (i : I) (x : Cube I) : Cube I :=
  fun j => if j = i then !(x i) else x j

@[simp] theorem flip_twice (i : I) (x : Cube I) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

namespace Tree

omit [DecidableEq I] in
theorem leaves_pos {A : Type} (t : Tree I A) : 0 < t.leaves := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | node i l r hl hr => exact Nat.add_pos_left hl _

def pin {A : Type} (s : Finset I) (a : Cube I) : Tree I A → Tree I A
  | .leaf v => .leaf v
  | .node i l r => if i ∈ s then
      (if a i then pin s a r else pin s a l) else .node i (pin s a l) (pin s a r)

theorem pin_size {A : Type} (t : Tree I A) (s : Finset I) (a : Cube I) :
    (t.pin s a).leaves ≤ t.leaves := by
  induction t with
  | leaf => exact le_rfl
  | node i l r hl hr =>
    by_cases hi : i ∈ s <;> cases hx : a i <;> simp [pin,leaves,hi,hx] <;> omega

theorem pin_eval {A : Type} (t : Tree I A) (s : Finset I) (a x : Cube I) :
    (t.pin s a).eval x = t.eval (fun i => if i ∈ s then a i else x i) := by
  induction t with
  | leaf => rfl
  | node i l r hl hr =>
    by_cases hi : i ∈ s <;> cases hx : a i <;> simp [pin,eval,hl,hr,hx,hi]

end Tree

variable [Fintype I]

def boundary (f : Cube I → Bool) (i : I) := univ.filter fun x => f (flip i x) ≠ f x
def side (f : Cube I → Bool) (b : Bool) := univ.filter fun x => f x = b

theorem endpoint (f : Cube I → Bool) (b : Bool) (i : I) :
    (boundary f i).card = 2 * #((boundary f i).filter fun x => f x = b) := by
  let s := boundary f i
  have same : #(s.filter fun x => f x = b) = #(s.filter fun x => ¬ f x = b) := by
    apply card_bij' (fun x _ => flip i x) (fun x _ => flip i x)
    · intro x hx
      obtain ⟨h,e⟩ := mem_filter.mp hx
      have ne := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [flip_twice]; exact ne.symm⟩,
        e ▸ ne⟩
    · intro x hx
      obtain ⟨h,e⟩ := mem_filter.mp hx
      have ne : f (flip i x) ≠ f x := (mem_filter.mp h).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [flip_twice]; exact ne.symm⟩,?_⟩
      cases ha : f x <;> cases hb : f (flip i x) <;> cases b <;> simp_all
    · exact fun _ _ => flip_twice .. 
    · exact fun _ _ => flip_twice ..
  have h := card_filter_add_card_filter_not (s := s) (fun x => f x = b)
  rw [← same,← two_mul] at h
  exact h.symm

omit [Fintype I] in
/-- A sensitive position must have been queried on this input. -/
theorem sensitive (t : Tree I Bool) (x : Cube I) (i : I)
    (h : t.eval (flip i x) ≠ t.eval x) : i ∈ t.path x := by
  by_contra hi
  apply h
  apply (t.same x (flip i x) _).1
  apply (t.trace_iff ..).mpr
  intro j hj
  exact if_neg (show j ≠ i from fun e => hi (e ▸ hj))

theorem sensitivity_bound (t : Tree I Bool) (b : Bool) :
    (∑ i, (boundary t.eval i).card) ≤
      2 * ∑ x ∈ side t.eval b, (t.path x).card := by
  have swap (i : I) : (boundary t.eval i).filter (fun x => t.eval x = b) =
      (side t.eval b).filter (fun x => t.eval (flip i x) ≠ t.eval x) := by
    ext x
    simp [boundary,side,and_comm]
  simp_rw [endpoint t.eval b,swap]
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← card_filter]
  exact card_le_card fun i hi => sensitive t x i (mem_filter.mp hi).2

end DT
