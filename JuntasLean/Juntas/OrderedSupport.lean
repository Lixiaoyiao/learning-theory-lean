import Juntas.Arrangement
import Juntas.SparseWitness
import Mathlib.Data.Fintype.Sort

/-! The specified hidden-support distribution, in increasing order. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

variable {N K L : Type} [Fintype N] [LinearOrder N] {k : ℕ}

def ordered (S : Weight N k) : Arrangement (Fin k) (Fin (Fintype.card N - k)) N :=
  finSumEquivOfFinset (mem_powersetCard.mp S.property).2 (by
    rw [card_compl,(mem_powersetCard.mp S.property).2])

def supportLaw (N : Type) [Fintype N] [LinearOrder N] (k : ℕ) [Nonempty (Weight N k)] :=
  (Law.uniform (Weight N k)).map ordered

theorem ordered_in (S : Weight N k) (i : Fin k) : ordered S (.inl i) ∈ S.val := by
  rw [ordered,finSumEquivOfFinset_inl]
  exact orderEmbOfFin_mem _ _ _

theorem ordered_increasing (S : Weight N k) :
    StrictMono (fun i => ordered S (.inl i)) :=
  (S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2).strictMono

variable [Field K] [DecidableEq K] [Fintype L]
theorem ordered_active (S : Weight N k) (H : Fin k → L → K) (hh : NonzeroRows H) :
    active (place (ordered S) H) = S.val := by
  apply eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨a,rfl⟩ := (ordered S).surjective n
    cases a with
    | inl i => exact ordered_in S i
    | inr i => exact (mem_active.mp hn (other_place _ _ i)).elim
  rw [active_size _ H hh,Fintype.card_fin,(mem_powersetCard.mp S.property).2]

end Juntas.Decoding
