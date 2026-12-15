import Juntas.WordBasis
import Juntas.Codec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The geometric conclusions of Lemmas 22 and 23 for any binary
encoding of the field and any separated syndrome map. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K I L : Type} [AddCommGroup K] [Fintype I] [DecidableEq I]
    [DecidableEq K] [Fintype L]
    (c : Codec K) (G : (I → K) →+ (L → K))

def Separated := ∀ x ∈ c.box I 26, G x = 0 → x = 0
def syndromes : Finset (L → K) := (c.box I 11).image G
def member (w : L → K) : Bool := decide (w ∈ syndromes c G)

omit [DecidableEq K] [Fintype L] in
theorem split_injective (h : Separated c G) {x y : I → K}
    (hx : x ∈ c.box I 15) (hy : y ∈ c.box I 11) (he : G x = G y) : x = y := by
  have hxy : x + y ∈ c.box I 26 := by
    apply c.box_mem.mpr
    intro i
    exact (c.subadd _ _).trans (Nat.add_le_add (c.box_mem.mp hx i) (c.box_mem.mp hy i))
  have h₀ := h (x+y) hxy (by rw [map_add,he,c.two_vec])
  exact add_right_cancel (h₀.trans (c.two_vec y).symm)

omit [DecidableEq K] [Fintype L] in
theorem unique_13 (h : Separated c G) : Set.InjOn G (c.box I 13 : Set (I → K)) := by
  intro x hx y hy he
  have hxy : x + y ∈ c.box I 26 := by
    apply c.box_mem.mpr
    intro i
    exact (c.subadd _ _).trans (Nat.add_le_add (c.box_mem.mp hx i) (c.box_mem.mp hy i))
  have h₀ := h (x+y) hxy (by rw [map_add,he,c.two_vec])
  exact add_right_cancel (h₀.trans (c.two_vec y).symm)

theorem syndrome_size (h : Separated c G) :
    (syndromes c G).card = dimPoly 512 11 ^ Fintype.card I := by
  rw [syndromes,card_image_of_injOn,Codec.box_size]
  apply (unique_13 c G h).mono
  intro x hx
  exact c.box_mem.mpr fun i => le_trans (c.box_mem.mp hx i) (by decide)

theorem no_period (h : Separated c G) {v : L → K} (hv : v ≠ 0) :
    ∃ w, member c G (w+v) ≠ member c G w := by
  by_contra! hp
  let W := syndromes c G
  have hl (x) : x+v ∈ W ↔ x ∈ W := by
    simpa only [member,decide_eq_decide,W] using hp x
  have he : W.image (fun x => x+v) = W := by
    ext y
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hl x).mpr hx
    intro hy
    exact ⟨y+v,(hl y).mpr hy,by rw [add_assoc,c.two_vec,add_zero]⟩
  have hs := sum_image (s := W) (g := fun x => x+v) (f := fun x => x)
    (show Set.InjOn (fun x => x+v) (W : Set (L → K)) from
      fun _ _ _ _ hh => add_right_cancel hh)
  simp only [he,sum_add_distrib,sum_const] at hs
  have hz : W.card • v = 0 := by exact add_left_cancel (hs.symm.trans (add_zero _).symm)
  have ho : Odd W.card := by unfold W; rw [syndrome_size c G h]; exact size11_odd.pow
  obtain ⟨k,hk⟩ := ho
  rw [hk,add_nsmul,one_nsmul,mul_comm,mul_nsmul,two_nsmul,c.two_vec,zero_add] at hz
  exact hv hz

def transform (M : I → Equiv.Perm Word) (a : I → Word) : I → K :=
  fun i => c.bits.symm (M i (a i))

omit [DecidableEq K] in
theorem local_basis (p : K) : ∃ M : Equiv.Perm Word, BinaryLinear M ∧
    ∀ a : Word, wt a ≤ 2 →
      (c.weight (p + c.bits.symm (M a)) ≤ 11 ↔ c.weight p ≤ 11) ∧
      (c.weight p ≤ 13 → c.weight (p + c.bits.symm (M a)) ≤ 15) := by
  obtain ⟨M,hM,h⟩ := word_basis (by simp [Bits]) (c.bits p)
  refine ⟨M,hM,fun a ha => ?_⟩
  simpa only [Codec.weight,c.add,Equiv.apply_symm_apply] using h a ha

theorem syndrome_basis (h : Separated c G) (w : L → K) :
    ∃ M : I → Equiv.Perm Word, (∀ i, BinaryLinear (M i)) ∧
      ∀ a : I → Word, (∀ i, wt (a i) ≤ 2) →
        member c G (w + G (transform c M a)) = member c G w := by
  by_cases hx : ∃ z ∈ c.box I 13, G z = w
  · obtain ⟨z,hz,rfl⟩ := hx
    choose M hm ht using fun i => local_basis c (z i)
    refine ⟨M,hm,fun a ha => ?_⟩
    let u := z + transform c M a
    have hu : u ∈ c.box I 15 :=
      c.box_mem.mpr fun i => (ht i (a i) (ha i)).2 (c.box_mem.mp hz i)
    have he : u ∈ c.box I 11 ↔ z ∈ c.box I 11 := by
      rw [c.box_mem,c.box_mem]
      exact forall_congr' fun i => (ht i (a i) (ha i)).1
    have iff11 (x : I → K) (hₓ : x ∈ c.box I 15) :
        G x ∈ syndromes c G ↔ x ∈ c.box I 11 := by
      constructor
      · intro hh
        obtain ⟨y,hy,hy'⟩ := mem_image.mp hh
        exact (split_injective c G h hₓ hy hy'.symm).symm ▸ hy
      exact fun hy => mem_image.mpr ⟨x,hy,rfl⟩
    rw [← map_add]
    apply Bool.eq_iff_iff.mpr
    have hz' : z ∈ c.box I 15 := c.box_mem.mpr fun i => (c.box_mem.mp hz i).trans (by decide)
    simpa only [member,decide_eq_true_eq] using
      (iff11 u hu).trans (he.trans (iff11 z hz').symm)
  refine ⟨fun _ => Equiv.refl _,fun _ _ _ => rfl,fun a ha => ?_⟩
  let u := transform c (fun _ : I => Equiv.refl _) a
  have h₀ : w ∉ syndromes c G := by
    intro hh
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    exact hx ⟨y,c.box_mem.mpr fun i => (c.box_mem.mp hy i).trans (by decide),he⟩
  have h₁ : w + G u ∉ syndromes c G := by
    intro hh
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    have hu (i) : c.weight (u i) ≤ 2 := by simpa [Codec.weight,u,transform] using ha i
    refine hx ⟨y+u,c.box_mem.mpr (fun i => (c.subadd _ _).trans
      (Nat.add_le_add (c.box_mem.mp hy i) (hu i))),?_⟩
    rw [map_add,he,add_assoc,c.two_vec,add_zero]
  change member c G (w+G u) = _
  simp [member,h₀,h₁]

end Juntas.Decoding
