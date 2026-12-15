import Juntas.ChecksDistance

/-! Admissibility of the projection-and-span query, without assuming
independence of the columns in the tested set. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding
variable {K N L Y : Type} [Field K] [Fintype L] [DecidableEq L]
    [AddCommGroup Y] [Module K Y] {g : ℕ}

def columnTest (v : L → K) : (L → Y) →ₗ[K] Y where
  toFun B := applyRows B v
  map_add' A B := by simp [applyRows,smul_add,sum_add_distrib]
  map_smul' a A := by
    change (∑ i, v i • a • A i) = a • ∑ i, v i • A i
    rw [smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem column_surjective {v : L → K} (h : v ≠ 0) :
    Function.Surjective (columnTest (Y := Y) v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change v i ≠ 0 at hi
  intro y
  refine ⟨fun j => if j = i then (v i)⁻¹ • y else 0,?_⟩
  simp [columnTest,applyRows,smul_ite,smul_smul,hi]

variable (K) in
def spanMap (A : N → Y) (S : Finset N) : (↥S → K) →ₗ[K] Y where
  toFun t := applyRows (fun i : S => A i.val) t
  map_add' x y := by simp [applyRows,add_smul,sum_add_distrib]
  map_smul' a x := by simp [applyRows,smul_sum,mul_smul]

def spanTest (A : N → Y) (v : L → K) (S : Finset N) (B : L → Y) :=
  columnTest v B ∈ LinearMap.range (spanMap K A S)

variable [FiniteDimensional K Y]
theorem span_admissible (A : N → Y) {v : L → K} (hv : v ≠ 0)
    {S : Finset N} (hs : S.card + g ≤ finrank K Y) :
    Flat K g (spanTest A v S) := by
  let U := LinearMap.range (spanMap K A S)
  let f := U.mkQ.comp (columnTest v)
  have hu : finrank K U ≤ S.card := by
    refine (spanMap K A S).finrank_range_le.trans ?_
    rw [finrank_pi,Fintype.card_coe]
  have he : g ≤ finrank K (Y ⧸ U) := by
    have := U.finrank_quotient_add_finrank
    omega
  have hp : spanTest A v S = fun B => f B = 0 := by
    funext B
    exact propext (Submodule.Quotient.mk_eq_zero U).symm
  rw [hp]
  exact flat_linear f (U.mkQ_surjective.comp (column_surjective hv)) _ he

end Juntas.Decoding
