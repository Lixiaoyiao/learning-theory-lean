import Juntas.Advantage
import Juntas.Blocks

/-! Bridge from single Bernoulli-corrupted public rows to a b-row tape. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def regroup (ι J : Type) : (ι → Example (Cube J)) ≃ BinaryInput ι J where
  toFun z := (fun j i => (z i).1 j,fun i => (z i).2)
  invFun p := fun i => (fun j => p.1 j i,p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def transposeWords (ι J : Type) : (ι → Cube J) ≃ (J → Cube ι) :=
  ⟨fun z j i => z i j, fun p i j => p j i, fun _ => rfl,fun _ => rfl⟩

variable {J : Type} [Fintype J] [DecidableEq J]
  {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)

def sparseRow (S : Finset J) : Law (Example (Cube J)) :=
  ((Law.uniform (Cube J)).prodLaw (coin η h₀ h₁)).map
    fun z => (z.1,vote S z.1 ^^ z.2)

theorem group_sparse (b : ℕ) (S : Finset J) :
    ((sparseRow h₀ h₁ S).iid b).map (regroup (Fin b) J) =
      plantedRows S (errors (Fin b) η h₀ h₁) := by
  apply Law.ext_mean
  intro f
  rw [sparseRow,Law.iid_map,Law.iid_prod,Law.mean_map,Law.mean_map,Law.mean_map,
    Law.mass_iid_uniform,Law.mean_prod_comm,plantedRows,Law.mean_bind]
  apply congrArg ((coin η h₀ h₁).iid b).mean
  funext e
  rw [Law.mean_map,← Law.map_equiv_uniform (transposeWords (Fin b) J),Law.mean_map]
  rfl

theorem group_null (b : ℕ) :
    ((Law.uniform (Example (Cube J))).iid b).map (regroup (Fin b) J) = Law.uniform _ := by
  rw [Law.mass_iid_uniform,Law.map_equiv_uniform]

theorem grouped_mean (b m : ℕ) (μ : Law (Example (Cube J)))
    (D : (Fin m → BinaryInput (Fin b) J) → ℝ) :
    ((μ.iid b).iid m).mean (fun z => D (regroup (Fin b) J ∘ z)) =
    (((μ.iid b).map (regroup (Fin b) J)).iid m).mean D := by
  rw [Law.iid_map,Law.mean_map]

end Juntas
