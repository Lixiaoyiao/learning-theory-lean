import Juntas.ParityMap
import Juntas.Blocks

/-! Embedding a public binary row in an arbitrary padded input cube. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι J κ α : Type}

abbrev Layout (ι J κ α : Type) := ((Option J × ι) ⊕ κ) ≃ α

namespace Layout
variable (e : Layout ι J κ α)

def pack (e : Layout ι J κ α) : (BinaryInput ι J × Cube κ) ≃ Cube α where
  toFun z a := match e.symm a with
    | .inl (none,i) => z.1.2 i
    | .inl (some j,i) => z.1.1 j i
    | .inr t => z.2 t
  invFun x := ((fun j i => x (e (.inl (some j,i))),fun i => x (e (.inl (none,i)))),
    fun t => x (e (.inr t)))
  left_inv z := by ext <;> simp
  right_inv x := by
    funext a
    obtain ⟨a,rfl⟩ := e.surjective a
    rcases a with ⟨_|_,_⟩|t <;> simp

@[simp] theorem response (z : BinaryInput ι J × Cube κ) (i : ι) :
    e.pack z (e (.inl (none,i))) = z.1.2 i := by simp [pack]
@[simp] theorem variable_bit (z : BinaryInput ι J × Cube κ) (i : ι) (j : J) :
    e.pack z (e (.inl (some j,i))) = z.1.1 j i := by simp [pack]

variable [DecidableEq α]

def block (S : Finset J) (i : ι) :=
  insert (e (.inl (none,i))) (S.image fun j => e (.inl (some j,i)))

theorem response_mem (S : Finset J) (i : ι) : e (.inl (none,i)) ∈ e.block S i :=
  mem_insert_self _ _

theorem response_not_image (S : Finset J) (i : ι) :
    e (.inl (none,i)) ∉ S.image (fun j => e (.inl (some j,i))) := by simp

theorem block_size (S : Finset J) (i : ι) : (e.block S i).card = S.card+1 := by
  rw [block,card_insert_of_notMem (e.response_not_image _ _),card_image_of_injective]
  exact fun _ _ h => by simpa using h

theorem block_unique {S : Finset J} {i j : ι} {a : α}
    (hi : a ∈ e.block S i) (hj : a ∈ e.block S j) : i = j := by
  simp only [block,mem_insert,mem_image] at hi hj
  rcases hi with rfl|⟨l,_,rfl⟩ <;> rcases hj with h|⟨k,_,h⟩ <;> simp at h <;> grind

theorem block_injective (S : Finset J) : Function.Injective (e.block S) := by
  intro i j h
  exact e.block_unique (e.response_mem S i) (by rw [← h]; exact e.response_mem _ _)

variable [Fintype ι]
def family (S : Finset J) : Family α := univ.image (e.block S)

theorem family_count (S : Finset J) : (e.family S).card = Fintype.card ι := by
  rw [family,card_image_of_injective _ (e.block_injective _),card_univ]

theorem family_valid (S : Finset J) : Valid (e.family S) := by
  constructor
  · intro B hB
    obtain ⟨i,_,rfl⟩ := mem_image.mp hB
    exact ⟨_,e.response_mem S i⟩
  intro A hA B hB x hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hA
  obtain ⟨j,_,rfl⟩ := mem_image.mp hB
  exact congrArg (e.block S) (e.block_unique hx hy)

theorem family_lengths (S : Finset J) : ∀ B ∈ e.family S, B.card = S.card+1 := by
  intro B hB
  obtain ⟨i,_,rfl⟩ := mem_image.mp hB
  exact e.block_size _ _

theorem family_size (S : Finset J) :
    (positions (e.family S)).card = Fintype.card ι * (S.card+1) := by
  rw [(e.family_valid S).size,sum_congr rfl (e.family_lengths S),sum_const,family_count,
    smul_eq_mul]

variable [Fintype α] [Fintype J] [DecidableEq J]

omit [Fintype ι] in
theorem block_vote (S : Finset J) (z : BinaryInput ι J × Cube κ) (i : ι) :
    vote (e.block S i) (e.pack z) = shift z.1.2 (columns S z.1.1) i := by
  apply signBit_injective
  rw [vote_sign,block,prod_insert (e.response_not_image S i),prod_image]
  · simp only [response,variable_bit,shift,signBit_xor,columns_sign]
  exact fun _ _ _ _ h => by simpa using h

theorem target (S : Finset J) (z : BinaryInput ι J × Cube κ) :
    threshold (e.family S) (e.pack z) = majorityTarget S z.1 := by
  have hc : countVotes (e.family S) (e.pack z) = wt (shift z.1.2 (columns S z.1.1)) := by
    rw [countVotes,voters,family,filter_image,card_image_of_injective _ (e.block_injective _)]
    simp only [wt,supp,block_vote]
  apply Bool.eq_iff_iff.mpr
  simp [threshold,family_count,hc,majorityTarget,maj]

end Layout
end Juntas
