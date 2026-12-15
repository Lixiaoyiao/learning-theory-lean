import Juntas.Arrangement
import Juntas.DecodeLinear

/-! Viewing an extension-field coefficient matrix as a binary linear
map is bijective once a basis is fixed. Selected and unused columns
are therefore independent uniform binary maps. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

abbrev Bin (I : Type) := I → F2
variable {K D N L J O : Type} [Field K] [Module F2 K]
  [Fintype D] [DecidableEq D] [Fintype N] [Fintype J] [Fintype O]

def binRead (s : Bin D) (a : D → K) := ∑ i, s i • a i

def binMatrix (A : N → D → K) : Bin D →ₗ[F2] (N → K) where
  toFun s j := binRead s (A j)
  map_add' x y := by funext j; simp [binRead,add_smul,sum_add_distrib]
  map_smul' a x := by funext j; simp [binRead,smul_sum,mul_smul]

omit [Fintype N] in
theorem read_basis (A : N → D → K) (i : D) (j : N) :
    binMatrix A (Pi.single i 1) j = A j i := by
  change ∑ k, (Pi.single i (1:F2) : D → F2) k • A j k = _
  rw [sum_eq_single i]
  · simp
  · intro k _ h; simp [Pi.single_eq_of_ne h]
  simp

def binEquiv (N D K : Type) [Field K] [Module F2 K] [Fintype D] [DecidableEq D] :
    (N → D → K) ≃ (Bin D →ₗ[F2] (N → K)) where
  toFun := binMatrix
  invFun P j i := P (Pi.single i 1) j
  left_inv _ := funext fun j => funext fun i => read_basis _ i j
  right_inv P := by
    apply LinearMap.ext
    intro s
    have he : ∑ i, s i • (Pi.single i 1 : Bin D) = s := by
      funext j
      rw [sum_apply,sum_eq_single j]
      · simp
      · intro i _ h; simp [Pi.single_eq_of_ne (Ne.symm h)]
      simp
    have hh := congrArg P he
    rw [map_sum] at hh
    funext j
    have hu := congrFun hh j
    simpa only [map_smul,sum_apply,Pi.smul_apply] using hu

def binSplit (e : Arrangement J O N) (D K : Type)
    [Field K] [Module F2 K] [Fintype D] [DecidableEq D] :
    (N → D → K) ≃ ((Bin D →ₗ[F2] (J → K)) × (Bin D →ₗ[F2] (O → K))) :=
  (ungroup e (D → K)).trans (Equiv.prodCongr (binEquiv J D K) (binEquiv O D K))

omit [DecidableEq D] in
theorem bin_action (A : N → D → K) (x : N → K) (s : Bin D) :
    binRead s (applyRows A x) = ∑ j, binRead s (A j) * x j := by
  simp only [binRead,applyRows,sum_apply,smul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rcases f2_cases (s j) with he|he <;> simp [he,mul_comm]

omit [DecidableEq D] in
theorem bin_syndrome (A : N → D → K) (Z : N → L → K) (s : Bin D) :
    binMatrix (syndromeMatrix A Z) s = applyRows Z (binMatrix A s) := by
  funext l
  change binRead s (applyRows A (fun j => Z j l)) = _
  rw [bin_action]
  simp [applyRows,sum_apply,binMatrix]

omit [DecidableEq D] in
theorem bin_selected (A : N → D → K) (e : Arrangement J O N) (H : J → L → K)
    (s : Bin D) :
    binMatrix (syndromeMatrix A (place e H)) s = applyRows H (binMatrix (selected e A) s) := by
  rw [bin_syndrome,place_action]; rfl

end Juntas.Decoding
