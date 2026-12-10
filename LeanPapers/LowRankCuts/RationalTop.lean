import LeanPapers.LowRankCuts.RationalRetention
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

/-! Retaining the largest rational diagonal entries by descending merge sort. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

variable {H K : ℕ}

def rationalColumnOrder (weight : Fin H → ℚ) : List (Fin H) :=
  (List.finRange H).mergeSort (fun i j => decide (weight j ≤ weight i))

theorem rationalColumnOrder_length (weight : Fin H → ℚ) :
    (rationalColumnOrder weight).length = H := by simp [rationalColumnOrder]

def rationalTop (weight : Fin H → ℚ) (h : K ≤ H) : Fin K ↪ Fin H where
  toFun i := (rationalColumnOrder weight).get ⟨i.val, (rationalColumnOrder_length weight).symm ▸
    (i.isLt.trans_le h)⟩
  inj' i j hget := by
    have hperm := List.mergeSort_perm (List.finRange H) (fun i j => decide (weight j ≤ weight i))
    have hnd : (rationalColumnOrder weight).Nodup := hperm.nodup_iff.mpr (List.nodup_finRange H)
    exact Fin.ext (congrArg (@Fin.val (rationalColumnOrder weight).length)
      ((List.nodup_iff_injective_get.mp hnd) hget))

theorem rationalTop_spec (weight : Fin H → ℚ) (h : K ≤ H) :
    ∀ i ∉ Finset.univ.map (rationalTop weight h), ∀ j ∈ Finset.univ.map (rationalTop weight h),
      weight i ≤ weight j := by
  intro i hi j hj
  let l := rationalColumnOrder weight
  have hperm := List.mergeSort_perm (List.finRange H) (fun i j => decide (weight j ≤ weight i))
  have himem : i ∈ l := hperm.mem_iff.mpr (List.mem_finRange _)
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp himem
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hj
  have hia : K ≤ a.val := by
    by_contra! hsmall
    let u : Fin K := ⟨a.val, hsmall⟩
    have hu : rationalTop weight h u = i := ha
    exact hi (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, hu⟩)
  have hsort : l.Pairwise (fun s t => decide (weight t ≤ weight s)) := by
    exact List.pairwise_mergeSort
      (fun a b c hab hbc => by simpa using (of_decide_eq_true hbc).trans (of_decide_eq_true hab))
      (fun a b => by simpa using (le_total (weight b) (weight a))) _
  let b' : Fin l.length := ⟨b.val, (rationalColumnOrder_length weight).symm ▸ b.isLt.trans_le h⟩
  have hj' : l.get b' = j := hb
  rw [← ha, ← hj']
  exact of_decide_eq_true (hsort.rel_get_of_lt (show b' < a from b.isLt.trans_le hia))

/-- The sorted rational rotation provides the next prefix family on every
sampled covariance satisfying the cut's error budget and norm bound. -/
theorem rationalSortedRetain_cut {X Y : Type*} [Fintype X] [Fintype Y]
    (φ : Fin H → X → ℝ) (hφ : UniformON φ) (g : X × Y → ℝ)
    (A : Matrix (Fin H) (Fin H) ℚ) (hK : 0 < K) (hKH : K ≤ H)
    (hA : Aᵀ = A) (hfull : rationalFullEnergy A ≤ 4)
    (hclose : frobenius (realMatrix A - covarianceMatrix g φ) ≤ 1 / (100 * (K : ℝ))) :
    let (B, U) := rationalDiagonalize A (1 / (100 * (K : ℚ)))
    let sel := rationalTop (fun i => B i i) hKH
    ∃ c : CovarianceCutCertificate g K, ∀ z,
      rowProjection φ g z - rowProjection (rotationFamily φ (realMatrix U) ∘ sel) g z =
        discardedComponent g c.basis c.retained z :=
  rationalRetain_cut φ hφ g A (hK.trans_le hKH) hK hA hfull hclose _
    (rationalTop_spec _ hKH)

end LeanPapers.LowRankCuts
