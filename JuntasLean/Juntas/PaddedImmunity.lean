import Juntas.Immunity
import Juntas.DecodeTarget

/-! The opposite level set and the pullback of annihilators to a
nonzero syndrome slice. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

def Immune {α : Type} [DecidableEq α] (f : BoolFn α) (d : ℕ) :=
  ∀ P : BoolFn α, Degree d P → (∃ x, P x = true) →
    ∀ b : Bool, ∃ x, f x = b ∧ P x = true

variable {K I L : Type} [AddCommGroup K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (c : Codec K) {G : (I → K) →+ (L → K)}

theorem image_count : (univ.filter (fun x => imageMember c G x = true)).card ≤
    dimPoly 512 11 ^ Fintype.card I := by
  rw [← c.box_size]
  refine le_trans (b := (syndromes c G).card) ?_ card_image_le
  apply card_le_card_of_injOn (vecBits c L).symm
  · intro x hx
    simpa only [imageMember,member,decide_eq_true_eq] using (mem_filter.mp hx).2
  exact (vecBits c L).symm.injective.injOn

theorem mass_true {α : Type} [Fintype α] (f : α → Bool) :
    mass (fun x => f x = true) = (univ.filter (fun x => f x = true)).card / (Fintype.card α:ℝ) := by
  rw [mass,avg]
  congr 1
  refine Eq.trans ?_ (sum_boole (R := ℝ) (fun x => f x = true) univ)
  exact sum_congr rfl fun x _ => by cases f x <;> simp

theorem sparse_image {d : ℕ}
    (hs : 77*Fintype.card I+d < 512*Fintype.card L) :
    mass (fun x => imageMember c G x = true) < 1/(2:ℝ)^d := by
  have h₁ : dimPoly 512 11 ≤ 2^77 := by rw [size11]; decide
  have h₂ : dimPoly 512 11 ^ Fintype.card I ≤ 2^(77*Fintype.card I) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h₁ _
  have hx := (image_count c (G := G)).trans h₂
  rw [mass_true,show Fintype.card (Cube (L × Bits)) = 2^(512*Fintype.card L) by
    simp only [Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,mul_comm],
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  have hl := (Nat.mul_le_mul_right (2^d) hx).trans_lt
    (show 2^(77*Fintype.card I)*2^d < 2^(512*Fintype.card L) by
      rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) hs)
  exact_mod_cast hl

theorem image_immune {d : ℕ} (h : Robust G)
    (hd : 4*d ≤ 11*Fintype.card I)
    (hs : 77*Fintype.card I+d < 512*Fintype.card L) :
    Immune (imageMember c G) d := by
  intro P hP hp b
  by_contra! hn
  cases b
  · have he : mass (fun x => P x = true) ≤ mass (fun x => imageMember c G x = true) := by
      apply mass_mono
      intro x hx
      cases hf : imageMember c G x
      · have := hn x hf
        simp [hx] at this
      rfl
    exact (sparse_image c (G := G) hs).not_ge ((hP.minimum hp).trans he)
  exact no_low_vanishing c G h hd hP (by intro x hx; simpa using hn x hx) hp

end Juntas.Decoding

namespace Juntas.Decoding
variable {K I L N α κ : Type} [Field K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [Fintype N]
    [DecidableEq α] [Fintype α] (c : Codec K) (w : Wire N L κ α)
    (Z : N → L → K) {G : (I → K) →+ (L → K)}

def slice (x : N → K) (u : Cube κ) (t : Cube (L × Bits)) :=
  pack c w ((x,(vecBits c L).symm t + applyRows Z x),u)

omit [Fintype α] [DecidableEq K] [Fintype L] in
theorem slice_flip (x : N → K) (u : Cube κ) (j : L × Bits) (t : Cube (L × Bits)) :
    slice c w Z x u (flipBit j t) =
    flipBit (w (.inl (.inr j.1,j.2))) (slice c w Z x u t) := by
  funext i
  obtain ⟨a,rfl⟩ := w.surjective i
  rcases a with ⟨p,b⟩|a
  · cases p with
    | inl l => simp [slice,pack,flipBit,shift,unitBit]
    | inr l =>
      rcases j with ⟨i,t'⟩
      simp [slice,pack,c.add,flipBit,shift,unitBit,vecBits]
      grind
  simp [slice,pack,flipBit,shift,unitBit]

omit [Fintype α] [DecidableEq α] [DecidableEq L] in
theorem slice_predicate (x : N → K) (u : Cube κ) (t : Cube (L × Bits)) :
    predicate c w Z G (slice c w Z x u t) = imageMember c G t := by
  rw [slice,pack_target]
  simp only [detected,add_assoc,c.two_vec,add_zero,imageMember]

theorem padded_immune {d : ℕ} (h : Immune (imageMember c G) d) :
    Immune (predicate c w Z G) d := by
  intro P hP hp b
  obtain ⟨z,hz⟩ := hp
  obtain ⟨⟨⟨x,y⟩,u⟩,rfl⟩ := (pack c w).surjective z
  let L' := slice c w Z x u
  have hl : Degree d (P ∘ L') :=
    hP.substitute _ (fun j => ⟨unitBit (w (.inl (.inr j.1,j.2))),slice_flip c w Z x u j⟩)
  have hn : ∃ t, (P ∘ L') t = true := by
    refine ⟨vecBits c L (y+applyRows Z x),?_⟩
    simpa only [Function.comp_apply,L',slice,Equiv.symm_apply_apply,add_assoc,c.two_vec,add_zero]
      using hz
  obtain ⟨t,ht,hh⟩ := h _ hl hn b
  exact ⟨L' t,(slice_predicate c w Z _ _ _).trans ht,hh⟩

theorem immunity_parameters {k l : ℕ} (hk : 4 ≤ k) (hl : l = k/2) :
    77*(k+l)+(11*(k+l))/4 < 512*l := by omega

end Juntas.Decoding
