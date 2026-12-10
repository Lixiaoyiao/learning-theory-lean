import LeanPapers.DirectSums.Risk.Insertion
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Floor.Ring

/-! Deterministic realization of a discrete probability vector on a uniform finite set. -/

open scoped BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

open scoped Classical in
/-- Each label loses less than one slot when its desired count is rounded down.
Remaining slots may be assigned to any fixed label. -/
theorem exists_finiteDecoder {Y Ω : Type*} [Fintype Y] [Nonempty Y] [Fintype Ω] (q : Law Y) :
    ∃ decode : Ω → Y, ∀ y, (Fintype.card Ω : ℝ) * q.mass y - 1 ≤
      (Fintype.card {ω : Ω // decode ω = y} : ℝ) := by
  classical
  let N : ℝ := Fintype.card Ω
  let quota (y : Y) : ℕ := ⌊N * q.mass y⌋₊
  let Slots := Σ y : Y, Fin (quota y)
  have hquota (y : Y) : (quota y : ℝ) ≤ N * q.mass y :=
    Nat.floor_le (mul_nonneg (by positivity) (q.mass_nonneg y))
  have hs : (∑ y, (quota y : ℝ)) ≤ N := by
    have := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hquota y)
    rw [← Finset.mul_sum, q.sum_mass, mul_one] at this
    exact this
  have hs' : Fintype.card Slots ≤ Fintype.card Ω := by
    simp only [Slots, Fintype.card_sigma, Fintype.card_fin]
    dsimp [N] at hs
    exact_mod_cast hs
  let embed : Slots ↪ Ω := Classical.choice (Function.Embedding.nonempty_of_card_le hs')
  let decode (ω : Ω) := if h : ∃ z, embed z = ω then h.choose.1 else Classical.choice ‹Nonempty Y›
  have hd (z : Slots) : decode (embed z) = z.1 := by
    unfold decode
    split
    · rename_i h
      exact congrArg Sigma.fst (embed.injective h.choose_spec)
    · rename_i h
      exact (h ⟨z, rfl⟩).elim
  refine ⟨decode, ?_⟩
  intro y
  let assigned (i : Fin (quota y)) : {ω : Ω // decode ω = y} := ⟨embed ⟨y, i⟩, hd ⟨y, i⟩⟩
  have hinj : Function.Injective assigned := by
    intro i j h
    have he : (⟨y, i⟩ : Slots) = ⟨y, j⟩ := embed.injective (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj he).2
  have hle : quota y ≤ Fintype.card {ω : Ω // decode ω = y} := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective assigned hinj
  have hle' : (quota y : ℝ) ≤ Fintype.card {ω : Ω // decode ω = y} := by exact_mod_cast hle
  have hfloor := Nat.lt_floor_add_one (N * q.mass y)
  change N * q.mass y - 1 ≤ _
  change N * q.mass y < (quota y : ℝ) + 1 at hfloor
  linarith

end LeanPapers.DirectSums.Risk
