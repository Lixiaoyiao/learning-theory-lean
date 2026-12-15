import Juntas.BlockTests
import Juntas.Monomials

/-! The two symbolic tests can also be implemented by evaluating on
exactly the squarefree basis points, rather than the whole cube. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {f g : BoolFn ι}

def sameLow (d : ℕ) (f g : BoolFn ι) :=
  ∀ S ∈ monomials ι d, f (mask S) = g (mask S)

theorem sameLow_iff (hf : Degree d f) (hg : Degree d g) : sameLow d f g ↔ f = g := by
  constructor
  · intro h
    apply hf.determined hg
    intro x hx
    simpa using h _ (mem_monomials.mpr hx : supp x ∈ monomials ι d)
  rintro rfl
  exact fun _ _ => rfl

def relevantLow (d : ℕ) (f : BoolFn ι) :=
  univ.filter (fun i => ¬ sameLow d f (fun x => f (flipBit i x)))

def togetherLow (d : ℕ) (f : BoolFn ι) (i j : ι) :=
  sameLow d (fun x => f (flipBit i (flipBit j x))) f

theorem relevantLow_eq (hf : Degree d f) : relevantLow d f = actualSupport f := by
  ext i
  simp [relevantLow,actualSupport,sameLow_iff hf (hf.flip i),Function.ne_iff,relevant_iff]

theorem togetherLow_eq (hf : Degree d f) (i j : ι) :
    togetherLow d f i j ↔ Together f i j := by
  rw [togetherLow,sameLow_iff ((hf.flip i).flip j) hf,Together,funext_iff]

def decodeBlocks (d : ℕ) (f : BoolFn ι) : Family ι :=
  (relevantLow d f).image fun i => (relevantLow d f).filter (togetherLow d f i)

theorem decodeBlocks_exact {F : Family ι} (h : Valid F) (hd : F.card ≤ d) :
    decodeBlocks d (threshold F) = F := by
  have hf := degree_threshold h hd
  have he : togetherLow d (threshold F) = Together (threshold F) :=
    funext fun i => funext fun j => propext (togetherLow_eq hf i j)
  rw [decodeBlocks,relevantLow_eq hf,he]
  exact recoverFamily_exact h

end Juntas
