import DT.Bellman

/-! Small-set sparsity only has to be checked on sets of size at most
twice the erasure budget divided by 41, regardless of the erasure set. -/
namespace DT.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Network V E)

theorem hard_card : 41 * g.hard.card ≤ 2*g.erased.card := by
  have h (x) (hx : x ∈ g.hard) : 41 ≤ (g.into x univ).card := by
    have cnt := card_filter_add_card_filter_not (s := g.star x) (fun i => i ∈ g.erased)
    have eq : (g.star x).filter (fun i => i ∉ g.erased) = g.star x \ g.erased := by
      ext; simp
    simp only [into,mem_univ,and_true]
    have hlt := (mem_filter.mp hx).2
    have hf : ((g.star x).filter fun i => ¬i ∈ g.erased) = g.star x \ g.erased := eq
    rw [hf,g.star_card] at cnt
    omega
  have le : 41*g.hard.card ≤ g.arcs g.hard univ := by
    rw [mul_comm]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum h
  apply le.trans
  rw [g.arc_count, mul_comm, ← sum_const_nat (s := g.erased)
    (f := fun _ => (2:ℕ)) (fun _ _ => rfl)]
  apply sum_le_sum
  intro i _
  split <;> split <;> decide

def expansion (m : ℕ) := ∀ s : Finset V, 41*s.card ≤ 2*m →
    4 * #{e : E | g.left e ∈ s ∧ g.right e ∈ s} ≤ 5*s.card

theorem sparse_of_expansion {m} (exp : g.expansion m) (n : g.erased.card ≤ m) :
    g.Sparse := by
  intro s sub
  have hsize := (Nat.mul_le_mul_left 41 (card_le_card sub)).trans
    (g.hard_card.trans (Nat.mul_le_mul_left 2 n))
  apply le_trans _ (exp s hsize)
  exact Nat.mul_le_mul_left 4 (card_le_card (filter_subset_filter _ (subset_univ _)))

theorem erasure_guarantee {m} (exp : g.expansion m) (u : Finset E) (n : u.card ≤ m) :
    ({g with erased := u} : Network V E).Sparse :=
  sparse_of_expansion _ exp n

end DT.Network
