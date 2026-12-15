import Juntas.Binary

/-! Binary linear elimination. One pass through a list of column indices.
The recursion performs at most one pivot per variable, retaining zero
rows so that the row index type stays fixed. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι R : Type} [Fintype ι] [DecidableEq ι]

def Solves (A : R → Cube ι) (b : Cube R) (x : Cube ι) := ∀ j, parity (A j) x = b j

def reduceRows (A : R → Cube ι) (i : ι) (p : R) : R → Cube ι :=
  fun j => if A j i then shift (A j) (A p) else A j

def reduceRhs (A : R → Cube ι) (b : Cube R) (i : ι) (p : R) : Cube R :=
  fun j => if A j i then (b j ^^ b p) else b j

def restore (A : R → Cube ι) (b : Cube R) (i : ι) (p : R) (x : Cube ι) :=
  if parity (A p) x = b p then x else flipBit i x

omit [DecidableEq ι] in
theorem parity_add (a b x : Cube ι) :
    parity (shift a b) x = (parity a x ^^ parity b x) := by
  rw [parity_symm _ x,parity_shift,parity_symm a,parity_symm b]

omit [DecidableEq ι] in
theorem parity_zero (x : Cube ι) : parity (zeros _) x = false := by
  apply signBit_injective
  rw [parity_sign]
  simp [chi,zeros,signBit]

theorem parity_no_flip {a : Cube ι} {i : ι} (h : a i ≠ true) (x : Cube ι) :
    parity a (flipBit i x) = parity a x := by
  apply signBit_injective
  rw [parity_sign,parity_sign,flipBit,chi_shift,chi_unitBit]
  simp [signBit,h]

variable {A : R → Cube ι} {b : Cube R} {x : Cube ι} {i : ι} {p : R}

omit [DecidableEq ι] in
theorem Solves.reduce (h : Solves A b x) (i : ι) (p : R) :
    Solves (reduceRows A i p) (reduceRhs A b i p) x := by
  intro j
  unfold reduceRows reduceRhs
  split
  · rw [parity_add,h,h]
  exact h j

theorem Solves.restore (h : Solves (reduceRows A i p) (reduceRhs A b i p) x)
    : Solves A b (Juntas.restore A b i p x) := by
  intro j
  have he := h j
  unfold reduceRows reduceRhs at he
  unfold Juntas.restore
  by_cases hj : A j i = true
  · rw [if_pos hj,if_pos hj,parity_add] at he
    split
    · rename_i he'
      rw [he'] at he
      exact Bool.xor_left_inj.mp he
    · rename_i he'
      rw [parity_flip hj]
      cases h₁ : parity (A p) x <;> cases h₂ : b p <;>
        cases h₃ : parity (A j) x <;> cases h₄ : b j <;> simp_all
  rw [if_neg hj,if_neg hj] at he
  split
  · exact he
  rw [parity_no_flip hj,he]

variable [Fintype R]

def eliminate : List ι → (R → Cube ι) → Cube R → Cube ι
  | [], _, _ => zeros _
  | i :: is, A, b =>
    if h : ∃ p, A p i = true then
      let p := h.choose
      restore A b i p (eliminate is (reduceRows A i p) (reduceRhs A b i p))
    else eliminate is A b

theorem eliminate_correct (is : List ι) (hs : ∀ j k, k ∉ is → A j k = false)
    (h : Solves A b x) : Solves A b (eliminate is A b) := by
  induction is generalizing A b with
  | nil =>
    intro j
    have he : A j = zeros _ := funext fun k => hs j k (by simp)
    rw [he,parity_zero,← h j,he,parity_zero]
  | cons i is ih =>
    rw [eliminate]
    split
    · rename_i hp
      apply Solves.restore
      apply ih _ (h.reduce _ _)
      intro j k hk
      unfold reduceRows
      by_cases he : k = i
      · subst k
        split
        · rename_i hj
          rw [shift,hj,hp.choose_spec]; rfl
        · rename_i hj
          simpa using hj
      have hk' : k ∉ i :: is := by simp [he,hk]
      split
      · rw [shift,hs _ _ hk',hs _ _ hk']; rfl
      exact hs _ _ hk'
    · rename_i hp
      refine ih ?_ h
      intro j k hk
      by_cases he : k = i
      · subst k
        exact Bool.eq_false_iff.mpr (fun hh => hp ⟨j,hh⟩)
      exact hs j k (by simp [he,hk])

def solveBinary (A : R → Cube ι) (b : Cube R) :=
  eliminate (univ : Finset ι).toList A b

theorem solveBinary_correct (h : Solves A b x) : Solves A b (solveBinary A b) :=
  eliminate_correct _ (fun _ _ hk => False.elim (hk (by simp))) h

end Juntas
