import Juntas.Binary

/-! A uniformly random binary matrix maps each nonzero vector uniformly.
No independence between events for different vectors is assumed. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

theorem parity_balanced (v : Cube ι) (h : v ≠ zeros ι) (b : Bool) :
    mass (fun x => parity x v = b) = 1/2 := by
  obtain ⟨i,hi⟩ : ∃ i, v i = true := by
    by_contra! hn
    exact h (funext fun i => by simp [zeros,hn i])
  let P := fun x => parity x v = b
  have hp : mass P = mass (fun x => ¬P x) := by
    let e : Equiv.Perm (Cube ι) := (shift_involutive (unitBit i)).toPerm
    apply avg_equiv e
    intro x
    have he : parity (flipBit i x) v = !(parity x v) := by
      rw [parity_symm,parity_flip hi,parity_symm]
    have heq : (¬ P (flipBit i x)) ↔ P x := by
      unfold P
      rw [he]
      cases parity x v <;> cases b <;> decide
    have hx : (¬ P (e x)) ↔ P x := heq
    by_cases h' : P x <;> simp [hx,h']
  rw [mass_not] at hp
  change mass P = _
  linarith

theorem mat_uniform (v : Cube ι) (h : v ≠ zeros ι) (z : Cube τ) :
    mass (fun A : τ → Cube ι => mat A v = z) = 1 / 2^(Fintype.card τ) := by
  let g := fun (j : τ) (x : Cube ι) => if parity x v = z j then (1:ℝ) else 0
  have hg (j : τ) : avg (g j) = 1/2 := by
    rw [← parity_balanced v h (z j)]
    unfold mass
    apply congrArg avg
    funext x
    by_cases hx : parity x v = z j <;> simp [g,hx]
  calc
    _ = avg (fun A : τ → Cube ι => ∏ j, g j (A j)) := by
      unfold mass
      apply congrArg avg
      funext A
      unfold g
      rw [Fintype.prod_ite_zero]
      simp [mat,funext_iff]
    _ = _ := by rw [avg_pi]; simp [hg]

theorem mass_true {α : Type} [Fintype α] [Nonempty α] {P : α → Prop} (h : ∀ x, P x) :
    mass P = 1 := by
  unfold mass
  simp [h,avg_const]

theorem mass_lt_one_exists {α : Type} [Fintype α] [Nonempty α] {P : α → Prop}
    (h : mass P < 1) : ∃ x, ¬P x := by
  by_contra! hn
  rw [mass_true hn] at h
  exact (lt_irrefl _) h

theorem avoids_matrix (S : Finset (Cube ι)) (T : Finset (Cube τ))
    (h : S.card * T.card < 2 ^ Fintype.card τ) :
    ∃ A : τ → Cube ι, ∀ v ∈ S, v ≠ zeros ι → mat A v ∉ T := by
  let P := fun (A : τ → Cube ι) (p : S × T) =>
    (p.1.val ≠ zeros ι ∧ mat A p.1.val = p.2.val)
  have hb (p : S × T) :
      mass (fun A => P A p) ≤ 1 / (2:ℝ)^Fintype.card τ := by
    by_cases hs : p.1.val ≠ zeros ι
    · exact (mass_mono (fun _ hp => hp.2)).trans_eq (mat_uniform _ hs _)
    have he : mass (fun A => P A p) = 0 := by simp [mass,P,hs,avg_const]
    rw [he]
    positivity
  have he : mass (fun A => ∃ p, P A p) < 1 := by
    apply lt_of_le_of_lt (mass_exists_le P)
    apply lt_of_le_of_lt (sum_le_sum (fun p _ => hb p))
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,
      nsmul_eq_mul,← mul_div_assoc,mul_one,div_lt_one (by positivity)]
    exact_mod_cast h
  obtain ⟨A, hA⟩ := mass_lt_one_exists he
  refine ⟨A,fun v hv hn ht => hA ?_⟩
  exact ⟨(⟨v,hv⟩,⟨mat A v,ht⟩),hn,rfl⟩

end Juntas
