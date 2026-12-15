import Juntas.Tickets
import Juntas.BoundedDraw
import Juntas.BinaryPlace

/-! Explicit samplers with bounded fair-coin tapes for both sampling
methods used in the paper. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Sampling
variable {X : Type} [Fintype X] {μ : Law X} {D : ℕ}

def decodeBits (b : ℕ) : Cube (Fin b) ≃ Fin (2^b) :=
  (Arithmetic.binaryEquiv b).trans (ZMod.finEquiv _).symm.toEquiv

def fairTable (b : ℕ) (x : X) (n : X → ℕ) (z : Cube (Fin b)) :=
  lookup n x univ.toList (decodeBits b z).val

theorem exact_bits (h : Grid (2^D) μ) (x : X) :
    ∃ n : X → ℕ, (∀ i, n i ≤ 2^D) ∧
      (∀ k, comparisons n univ.toList k ≤ Fintype.card X) ∧
      (Law.uniform _).map (fairTable D x n) = μ := by
  obtain ⟨n,h₁,h₂,he⟩ := sampler x h
  refine ⟨n,h₁,h₂,?_⟩
  rw [← Law.map_equiv_uniform (decodeBits D),Law.map_comp] at he
  exact he

def precision (s d : ℕ) := d+Nat.clog 2 s+2

theorem fixed_draw (μ : Law X) (x : X) (d : ℕ) :
    let b := precision (Fintype.card X) d
    ∃ n : X → ℕ, (∀ i, n i ≤ 2^b) ∧
      (∀ k, comparisons n univ.toList k ≤ Fintype.card X) ∧
      Close (1/(2:ℝ)^d) ((Law.uniform _).map (fairTable b x n)) μ := by
  let b := precision (Fintype.card X) d
  obtain ⟨ν,hν,hh,_,_⟩ := grid_round μ x (by positivity : 0 < (2:ℕ)^b)
  obtain ⟨n,h₁,h₂,he⟩ := exact_bits hν x
  refine ⟨n,h₁,h₂,?_⟩
  change Close _ ((Law.uniform _).map (fairTable b x n)) _
  rw [he]
  apply hh.symm.weaken
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hs := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card X)
  have hx : Fintype.card X * 2^d ≤ 2^b := by
    apply le_trans (Nat.mul_le_mul_right _ hs)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold b precision; omega)
  exact_mod_cast hx

def rejectTable (D : ℕ) [NeZero D] (t : ℕ) (x : X) (n : X → ℕ)
    (z : Fin t → Cube (Fin (Nat.clog 2 D))) :=
  lookup n x univ.toList (bounded D t (decodeBits _ ∘ z)).val

theorem capped_draw [NeZero D] (h : Grid D μ) (x : X) (t : ℕ) :
    ∃ n : X → ℕ, (∀ i, n i ≤ D) ∧
      (∀ k, comparisons n univ.toList k ≤ Fintype.card X) ∧
      Close (1/(2:ℝ)^t) ((Law.uniform _).map (rejectTable D t x n)) μ := by
  obtain ⟨n,h₁,h₂,he⟩ := sampler x h
  refine ⟨n,h₁,h₂,?_⟩
  let E := Equiv.piCongrRight (fun _ : Fin t => decodeBits (Nat.clog 2 D))
  have ht := (bounded_uniform (bits_enough D).1 (bits_enough D).2 t).map
    (fun i => lookup n x univ.toList i.val)
  rw [he,Law.mass_iid_uniform,← Law.map_equiv_uniform E,Law.map_comp,Law.map_comp] at ht
  exact ht

end Juntas.Sampling
