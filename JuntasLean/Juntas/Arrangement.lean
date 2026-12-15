import Juntas.Colors
import Juntas.Solve

/-! Changing from increasing support order to color order leaves the
planted matrix, separation, and target set unchanged. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K J O N L : Type} [Field K] {ι : Type}
    (e : Arrangement J O N) (H : J → L → K)

def selected {X : Type} (x : N → X) : J → X := (ungroup e X x).1
def unused {X : Type} (x : N → X) : O → X := (ungroup e X x).2
def place := (ungroup e (L → K)).symm (H,0)

theorem selected_place (j : J) : place e H (e (.inl j)) = H j := by
  simp [place,ungroup]
theorem other_place (o : O) : place e H (e (.inr o)) = 0 := by
  simp [place,ungroup]
@[simp] theorem selected_join {X : Type} (x : J → X) (y : O → X) :
    selected e ((ungroup e X).symm (x,y)) = x := by
  unfold selected
  rw [Equiv.apply_symm_apply]
@[simp] theorem unused_join {X : Type} (x : J → X) (y : O → X) :
    unused e ((ungroup e X).symm (x,y)) = y := by
  unfold unused
  rw [Equiv.apply_symm_apply]

def reorder (s : Equiv.Perm J) : Arrangement J O N :=
  (Equiv.sumCongr s.symm (Equiv.refl O)).trans e

theorem place_reorder (s : Equiv.Perm J) : place (reorder e s) (H ∘ s.symm) = place e H := by
  funext n
  obtain ⟨n,rfl⟩ := e.surjective n
  cases n <;> simp [place,reorder,ungroup]

def Aligned (e : Arrangement J O N) (χ : N → J) := ∀ j, χ (e (.inl j)) = j

theorem good_reorder {χ : N → J} (h : colorsGood e χ) :
    ∃ s : Equiv.Perm J, Aligned (reorder e s) χ := by
  let s := Equiv.ofBijective _ (show Function.Bijective (inSet e χ) from h)
  exact ⟨s,fun j => s.apply_symm_apply j⟩

variable [Fintype J] [DecidableEq J] [Fintype O] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L] [DecidableEq K]

omit [DecidableEq J] [Fintype O] [DecidableEq N] [DecidableEq L] in
theorem active_size (h : NonzeroRows H) : (active (place e H)).card = Fintype.card J := by
  symm
  rw [← card_univ]
  apply card_bij (fun j _ => e (.inl j))
  · intro j _
    rw [mem_active,selected_place]
    exact h j
  · exact fun _ _ _ _ he => Sum.inl.inj (e.injective he)
  intro i hi
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j => exact ⟨j,mem_univ _,rfl⟩
  | inr o => exact ((mem_active.mp hi) (other_place _ _ _)).elim

omit [DecidableEq J] [DecidableEq N] [Fintype L] [DecidableEq L] [DecidableEq K] in
theorem place_action (x : N → K) :
    applyRows (place e H) x = applyRows H (selected e x) := by
  rw [applyRows,← e.sum_comp,Fintype.sum_sum_type,applyRows]
  simp only [selected_place,other_place,smul_zero,sum_const_zero,add_zero]
  rfl

omit [DecidableEq J] [Fintype L] [DecidableEq L] [DecidableEq K] in
theorem systematic_reorder (s : Equiv.Perm J) (x : J ⊕ L → K) :
    systematic (H ∘ s.symm) (x ∘ Equiv.sumCongr s.symm (Equiv.refl L)) = systematic H x := by
  change (∑ j, x (.inl (s.symm j)) • H (s.symm j)) + x ∘ Sum.inr =
    (∑ j, x (.inl j) • H j) + x ∘ Sum.inr
  rw [Equiv.sum_comp s.symm (fun j => x (.inl j) • H j)]

variable (c : Codec K)
omit [DecidableEq K] in
theorem separated_permute (s : Equiv.Perm J) (h : Separated c (systematic H)) :
    Separated c (systematic (H ∘ s.symm)) := by
  intro y hy hz
  let x := y ∘ Equiv.sumCongr s (Equiv.refl L)
  have he : x ∘ Equiv.sumCongr s.symm (Equiv.refl L) = y := by
    funext i; cases i <;> simp [x]
  have h₁ : x ∈ c.box _ 26 := c.box_mem.mpr fun i => c.box_mem.mp hy _
  have h₂ : systematic H x = 0 := by rw [← systematic_reorder H s x,he,hz]
  exact he.symm.trans (by rw [h _ h₁ h₂]; rfl)

theorem syndrome_subset (s : Equiv.Perm J) :
    syndromes c (systematic H) ⊆ syndromes c (systematic (H ∘ s.symm)) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,c.box_mem.mpr (fun _ => c.box_mem.mp hx _),systematic_reorder H s x⟩

theorem syndrome_permute (s : Equiv.Perm J) :
    syndromes c (systematic (H ∘ s.symm)) = syndromes c (systematic H) := by
  have hh := syndrome_subset (H ∘ s.symm) c s.symm
  have ht : (H ∘ s.symm) ∘ s.symm.symm = H := by funext i; simp
  rw [ht] at hh
  exact Subset.antisymm hh (syndrome_subset H c s)

end Juntas.Decoding
