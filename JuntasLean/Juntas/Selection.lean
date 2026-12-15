import Juntas.FairVotes

/-! Real-variable proof for binary sums. A sign selection is made by
averaging one bit at a time, keeping a nonzero function of the offset. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Arithmetic
variable {α G : Type} [DecidableEq α] [AddCommGroup G] (v : α → G)

def bitsum (S : Finset α) (x : Cube α) := ∑ i ∈ S, if x i then v i else 0

omit [DecidableEq α] in
theorem bitsum_congr {S : Finset α} {x y : Cube α}
    (h : ∀ i ∈ S, x i = y i) : bitsum v S x = bitsum v S y :=
  sum_congr rfl (fun i hi => by rw [h i hi])

theorem bitsum_flip {i : α} {S : Finset α} (h : i ∉ S) (x : Cube α) :
    bitsum v S (flipBit i x) = bitsum v S x :=
  bitsum_congr v fun j hj => flipBit_other (j := j) (i := i) (fun e => h (e ▸ hj)) _

theorem bitsum_insert {i : α} {S : Finset α} (h : i ∉ S) (x : Cube α) :
    bitsum v (insert i S) x = (if x i then v i else 0) + bitsum v S x := sum_insert h

variable [Fintype α] (F : G → ℝ)

def select (S T : Finset α) (y : G) :=
  avg fun x => F (bitsum v S x + y) * chi (mask T) x

theorem chi_mask (T : Finset α) (x : Cube α) :
    chi (mask T) x = ∏ i ∈ T, signBit (x i) := by
  classical
  simp [chi,mask]

theorem select_empty (y : G) :
    select v F ∅ ∅ y = F y := by simp [select,chi_mask,bitsum,avg_const]

def chooseBit (i : α) (T : Finset α) (b : Bool) :=
  if b then insert i T else T

theorem select_step {i : α} {S T : Finset α} (hi : i ∉ S) (ht : T ⊆ S)
    (b : Bool) (y : G) :
    2 * select v F (insert i S) (chooseBit i T b) y =
    select v F S T y + signBit b * select v F S T (v i + y) := by
  have hn : i ∉ T := fun h => hi (ht h)
  have hc (x : Cube α) :
      chi (mask (chooseBit i T b)) x =
        (if b then signBit (x i) else 1) * chi (mask T) x := by
    cases b <;> simp [chi_mask,chooseBit,hn]
  have he (x : Cube α) : chi (mask T) (flipBit i x) = chi (mask T) x := by
    simp [flipBit,chi_shift,chi_unitBit,mask,hn,signBit]
  unfold select
  rw [double_flip_avg i,← avg_mul,← avg_add]
  apply congrArg avg
  funext x
  rw [bitsum_insert v hi,bitsum_insert v hi,bitsum_flip v hi,hc,hc,he,flipBit_self]
  cases b <;> cases h : x i <;> simp [signBit,add_assoc,add_comm]

theorem pick_first {i : α} (h : ∃ y, F y ≠ F (v i + y)) :
    select v F {i} {i} ≠ 0 := by
  obtain ⟨y,hy⟩ := h
  intro he
  have hh := select_step v F (notMem_empty i) (Subset.refl _) true y
  simp [select_empty,signBit,chooseBit] at hh
  rw [show select v F {i} {i} y = 0 from congrFun he y] at hh
  exact hy (by linarith)

end Juntas.Arithmetic
