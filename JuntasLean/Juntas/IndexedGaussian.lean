import Juntas.ComputedGaussian
import Juntas.TaylorSize

/-! Executable indexing by Fin (2L+1). This avoids any dependence on
the instance chosen for the order on integer interval subtypes. -/
open Finset
namespace Juntas.Numeric
open Sampling
abbrev Index (L : ℕ) := Fin (2*L+1)

def integerAt (L : ℕ) (i : Index L) : ℤ := (i.val:ℤ)-L
def center (L : ℕ) : Index L := ⟨L,by omega⟩

def indexedProb (V : ℚ) (p L : ℕ) (i : Index L) :=
  coeff V p L (integerAt L i) / ∑ j : Index L, coeff V p L (integerAt L j)

def indexedCounts (V : ℚ) (p L : ℕ) : Index L → ℕ :=
  counts (indexedProb V (p+1) L) (center L) (2^(p+1))

def takeTicket (V : ℚ) (p L : ℕ) (x : Fin (2^(p+1))) : ℤ :=
  integerAt L (lookup (indexedCounts V p L) (center L)
    (List.finRange (2*L+1)) x.val)

noncomputable section
variable {L p b : ℕ} {V : ℚ}

def index (L : ℕ) : Index L ≃ Small L where
  toFun i := ⟨integerAt L i,mem_Icc.mpr (by unfold integerAt Index at *; omega)⟩
  invFun z := ⟨(z.val+L).toNat,by
    have := mem_Icc.mp z.property
    omega⟩
  left_inv i := Fin.ext (by simp [integerAt])
  right_inv z := Subtype.ext (by
    have := mem_Icc.mp z.property
    simp only [integerAt]
    omega)

theorem indexed_prob_eq (V : ℚ) (p L : ℕ) (i : Index L) :
    indexedProb V p L i = probabilities V p L (index L i) := by
  unfold probabilities
  rw [← (index L).sum_comp]
  rfl

theorem indexed_count_eq (V : ℚ) (p L : ℕ) (i : Index L) :
    indexedCounts V p L i = tickets V p L (index L i) := by
  have hc : index L (center L) = zeroSmall L := by
    apply Subtype.ext
    simp [index,center,integerAt,zeroSmall]
  have he : index L i = zeroSmall L ↔ i = center L := by
    rw [← hc,Equiv.apply_eq_iff_eq]
  have hh : (∑ j, entries (probabilities V (p+1) L) (2^(p+1)) j) =
      ∑ j, entries (indexedProb V (p+1) L) (2^(p+1)) j := by
    rw [← (index L).sum_comp]
    simp only [entries,indexed_prob_eq]
  unfold indexedCounts tickets
  change _ = counts (probabilities V (p+1) L) (zeroSmall L) (2^(p+1)) (index L i)
  simp only [counts,hh,he]
  simp only [entries,indexed_prob_eq]

theorem probability_bits (hV : Sized b V) (i : Index L) :
    Sized (coeffBits p L b + (2*L+1)*(coeffBits p L b+1)) (indexedProb V p L i) := by
  have hb (j : Index L) : Sized (coeffBits p L b) (coeff V p L (integerAt L j)) :=
    coeff_size hV (index L j) _
  have ht := Sized.sum (univ : Finset (Index L)) (fun j _ => hb j)
  rw [card_univ,Fintype.card_fin] at ht
  exact (hb i).div ht

end
end Juntas.Numeric
