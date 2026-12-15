import Juntas.Binary
import Juntas.Influence
import Mathlib.Data.Finset.Card

/-! Disjoint parities, including unequal length and zero remaining votes. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι : Type} [DecidableEq ι]

abbrev Family (ι : Type) := Finset (Finset ι)
def Valid (F : Family ι) : Prop :=
  (∀ B ∈ F, B.Nonempty) ∧
  (∀ A ∈ F, ∀ B ∈ F, ∀ i ∈ A, i ∈ B → A = B)
def positions (F : Family ι) := F.biUnion id
def mask (S : Finset ι) : Cube ι := fun i => decide (i ∈ S)

variable {F G : Family ι} {B C : Finset ι} {i : ι}

@[simp] theorem mem_positions : i ∈ positions F ↔ ∃ B ∈ F, i ∈ B := by
  simp [positions]

omit [DecidableEq ι] in
theorem Valid.sub (hF : Valid F) (h : G ⊆ F) : Valid G :=
  ⟨fun S hS => hF.1 S (h hS),fun S hS T hT => hF.2 S (h hS) T (h hT)⟩

theorem Valid.disj (hF : Valid F) (h : insert B G ⊆ F) (hb : B ∉ G) (hi : i ∈ B) :
    i ∉ positions G := by
  intro hx
  obtain ⟨A,hA,hiA⟩ := mem_positions.mp hx
  have he := hF.2 B (h (mem_insert_self _ _)) A (h (mem_insert_of_mem hA)) i hi hiA
  exact hb (he.symm ▸ hA)

theorem positions_mono (h : G ⊆ F) : positions G ⊆ positions F :=
  fun _ hx => by obtain ⟨A,hA,hi⟩ := mem_positions.mp hx; exact mem_positions.mpr ⟨A,h hA,hi⟩

theorem positions_insert (B : Finset ι) (F : Family ι) :
    positions (insert B F) = B ∪ positions F := by
  simp [positions]

theorem Valid.size (h : Valid F) :
    (positions F).card = ∑ B ∈ F, B.card := by
  apply card_biUnion
  intro A ha B hb hn
  exact disjoint_left.mpr fun i hi hi' => hn (h.2 _ ha _ hb i hi hi')

theorem Valid.count (h : Valid F) : F.card ≤ (positions F).card := by
  rw [h.size]
  simpa using sum_le_sum (s := F) (f := fun _ => 1) (g := fun B => B.card)
    (fun B hB => card_pos.mpr (h.1 B hB))

variable [Fintype ι]

@[simp] theorem supp_mask (S : Finset ι) : supp (mask S) = S := by
  ext i; simp [mask]

@[simp] theorem mask_supp (x : Cube ι) : mask (supp x) = x := by
  funext i; simp [mask]

def vote (B : Finset ι) (x : Cube ι) : Bool := parity (mask B) x
def voters (F : Family ι) (x : Cube ι) : Family ι := F.filter (fun B => vote B x)
def countVotes (F : Family ι) (x : Cube ι) := (voters F x).card
def threshold (F : Family ι) (x : Cube ι) := decide (F.card < 2 * countVotes F x)

theorem vote_sign (B : Finset ι) (x : Cube ι) :
    signBit (vote B x) = ∏ i ∈ B, signBit (x i) := by
  rw [vote,parity_sign]
  simp only [chi,mask,decide_eq_true_eq,← prod_filter]
  simp

theorem vote_depends (B : Finset ι) : Depends (vote B) B := by
  intro x y h
  apply signBit_injective
  rw [vote_sign,vote_sign]
  exact prod_congr rfl fun i hi => congrArg signBit (h i hi)

theorem vote_flip (hi : i ∈ B) (x : Cube ι) :
    vote B (flipBit i x) = !(vote B x) :=
  parity_flip (by simpa [mask] using hi : mask B i = true) x

theorem vote_unchanged (hi : i ∉ B) (x : Cube ι) :
    vote B (flipBit i x) = vote B x :=
  vote_depends B _ _ fun j hj => flipBit_other (by rintro rfl; contradiction) x

theorem count_insert (hB : B ∉ F) (x : Cube ι) :
    countVotes (insert B F) x = countVotes F x + if vote B x then 1 else 0 := by
  simp only [countVotes,voters,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [hB])]
  simp

theorem voters_eq {x y : Cube ι} (h : ∀ B ∈ F, vote B x = vote B y) :
    voters F x = voters F y := filter_congr fun B hB => by rw [h B hB]

theorem count_eq {x y : Cube ι} (h : ∀ i ∈ positions F, x i = y i) :
    countVotes F x = countVotes F y := by
  apply congrArg card
  exact voters_eq fun B hB => vote_depends B _ _ fun i hi => h i (mem_positions.mpr ⟨B,hB,hi⟩)

theorem count_flip (hi : i ∉ positions F) (x : Cube ι) :
    countVotes F (flipBit i x) = countVotes F x :=
  count_eq fun _ hj => flipBit_other (by rintro rfl; contradiction) x

theorem threshold_depends (F : Family ι) : Depends (threshold F) (positions F) := by
  intro x y h
  simp [threshold,count_eq h]

theorem threshold_junta {r : ℕ} (h : (positions F).card ≤ r) : IsJunta (threshold F) r :=
  ⟨_,h,threshold_depends _⟩

end Juntas
