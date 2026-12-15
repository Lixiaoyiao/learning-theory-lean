import DT.Base

/-! The first graph. Distinct edge IDs allow multiple edges. The finite
small-set assumption is only required on subsets of the difficult vertices. -/
namespace DT
open Finset

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

structure Network (V E : Type) [DecidableEq V] [Fintype E] where
  left : E → V
  right : E → V
  sep : ∀ e, left e ≠ right e
  degree : ∀ v, #{e | left e = v ∨ right e = v} = 100
  erased : Finset E

namespace Network
variable (g : Network V E)

def star (x : V) := univ.filter fun e => g.left e = x ∨ g.right e = x
def other (x : V) (e : E) := if g.left e = x then g.right e else g.left e
def hard := univ.filter fun x => #((g.star x) \ g.erased) < 60
def inside (s : Finset V) := g.erased.filter fun e => g.left e ∈ s ∧ g.right e ∈ s
def Sparse : Prop := ∀ s ⊆ g.hard, 4 * (g.inside s).card ≤ 5 * s.card

def into (x : V) (s : Finset V) :=
  (g.star x).filter fun e => e ∈ g.erased ∧ g.other x e ∈ s

def arcs (a b : Finset V) := ∑ x ∈ a, (g.into x b).card

omit [Fintype V] [DecidableEq E] in
@[simp] theorem star_card (x : V) : (g.star x).card = 100 := g.degree _
omit [Fintype V] [DecidableEq E] in
@[simp] theorem star_left (e : E) : e ∈ g.star (g.left e) :=
  mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
omit [Fintype V] [DecidableEq E] in
theorem star_other (x : V) (e : E) : e ∈ g.star (g.other x e) := by
  apply mem_filter.mpr
  unfold other
  split
  · exact ⟨mem_univ _, Or.inr rfl⟩
  · exact ⟨mem_univ _, Or.inl rfl⟩

omit [Fintype V] in
/-- Count arcs with their multiplicities. -/
theorem arc_count (a b : Finset V) :
    g.arcs a b = ∑ e ∈ g.erased,
      ((if g.left e ∈ a ∧ g.right e ∈ b then 1 else 0) +
       (if g.right e ∈ a ∧ g.left e ∈ b then 1 else 0)) := by
  have swap (x : V) : (g.into x b).card =
      ∑ e ∈ g.erased, ((if g.left e = x then (if g.right e ∈ b then 1 else 0) else 0) +
        (if g.right e = x then (if g.left e ∈ b then 1 else 0) else 0)) := by
    have eq : g.into x b = g.erased.filter (fun e => (g.left e = x ∨ g.right e = x)
        ∧ g.other x e ∈ b) := by
      ext e
      simp only [into, star, mem_filter, mem_univ, true_and]
      tauto
    rw [eq, card_filter]
    apply sum_congr rfl
    intro e _
    by_cases hl : g.left e = x
    · have hr : g.right e ≠ x := by rw [← hl]; exact (g.sep e).symm
      simp [other, hl, hr]
    · simp [other, hl, ite_and]
  unfold arcs
  simp_rw [swap]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
  simp only [ite_and]

theorem mixed (sp : g.Sparse) {a b : Finset V} (ha : a ⊆ g.hard) (hb : b ⊆ g.hard) :
    4 * g.arcs a b ≤ 5 * (a.card + b.card) := by
  have hi : g.arcs a b ≤ (g.inside (a ∪ b)).card + (g.inside (a ∩ b)).card := by
    rw [arc_count, inside, inside, card_filter, card_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    simp only [mem_union, mem_inter]
    by_cases h1 : g.left e ∈ a <;> by_cases h2 : g.left e ∈ b <;>
      by_cases h3 : g.right e ∈ a <;> by_cases h4 : g.right e ∈ b <;> simp [h1,h2,h3,h4]
  have h1 := sp _ (union_subset ha hb)
  have h2 := sp (a ∩ b) (inter_subset_left.trans ha)
  have h3 := card_union_add_card_inter a b
  omega

include g in
omit [DecidableEq E] in
theorem total_size : 100 * Fintype.card V = 2 * Fintype.card E := by
  have aux : ∑ x, (g.star x).card = ∑ _e : E, (2:ℕ) := by
    unfold star
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    have eq (x : V) : (if g.left e = x ∨ g.right e = x then 1 else 0 : ℕ) =
        (if g.left e = x then 1 else 0) + (if g.right e = x then 1 else 0) := by
      by_cases h : g.left e = x
      · have : g.right e ≠ x := by rw [← h]; exact (g.sep e).symm
        simp [h,this]
      · simp [h]
    simp_rw [eq]
    rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
    simp
  simpa [sum_const, nsmul_eq_mul, mul_comm] using aux

end Network
end DT
