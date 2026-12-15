import Juntas.CorrectSpan
import Juntas.IntersectionRisk

/-! A family of trials shared by all nonzero vectors. Sharing makes
the union bound for linear dependence smaller and leaves every
individual covering probability unchanged. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K N L Y : Type} [Field K] [DecidableEq K] [Fintype K]
    [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
    [AddCommGroup Y] [Module K Y] {m t k w : ℕ}
    (A : N → Y) (Z : N → L → K)

abbrev Draws (N : Type) [Fintype N] (m t : ℕ) := Fin t → Weight N m

def possible (L K : Type) [Fintype L] [DecidableEq L] [Field K] [Fintype K]
    [DecidableEq K] := (univ : Finset (L → K)).erase 0

@[simp] theorem mem_possible {v : L → K} : v ∈ possible L K ↔ v ≠ 0 := by simp [possible]

def collect (U : Draws N m t) (B : L → Y) :=
  univ.biUnion fun j => (possible L K).biUnion fun v => record A v (U j).val B

def AllIndependent (U : Draws N m t) :=
  ∀ j, IndependentOn K A ((U j).val ∪ active Z)

def Reached (U : Draws N m t) :=
  ∀ i ∈ active Z, ∃ v : L → K, v ≠ 0 ∧ imageVector Z v i ≠ 0 ∧
    ∃ j, support (imageVector Z v) ⊆ (U j).val

theorem collected {U : Draws N m t} (ha : AllIndependent A Z U) (hh : Reached Z U) :
    collect (K := K) A U (syndromeMatrix A Z) = active Z := by
  ext i
  simp only [collect,mem_biUnion,mem_possible,mem_univ,true_and,deletion_exact _ _ _ (ha _)]
  constructor
  · rintro ⟨j,v,_,hi⟩
    split at hi
    · exact covered_subset _ _ hi
    exact (notMem_empty i hi).elim
  intro hi
  obtain ⟨v,hv,hn,j,hj⟩ := hh i hi
  exact ⟨j,v,hv,by rw [if_pos hj]; exact support_mem.mpr hn⟩

omit [Fintype K] [DecidableEq L] in
theorem Covers.exists_at {J O : Type} [Fintype J] (e : Arrangement J O N)
    {H : J → L → K} (hc : Covers H w) {i : N} (hi : i ∈ active (place e H)) :
    ∃ v : L → K, v ≠ 0 ∧ (support (imageVector (place e H) v)).card = w ∧
      imageVector (place e H) v i ≠ 0 := by
  obtain ⟨p,rfl⟩ := e.surjective i
  cases p with
  | inr j => exact (mem_active.mp hi (other_place _ _ j)).elim
  | inl j =>
    obtain ⟨v,hv,hw,hi⟩ := hc j
    exact ⟨v,hv,(placement_weight e H v).trans hw,
      by simpa [imageVector,selected_place] using hi⟩

end Juntas.Decoding
