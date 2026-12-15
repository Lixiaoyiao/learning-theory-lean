import Juntas.DynamicTable
import Juntas.PolyTables

/-! Number of candidate pairs examined by the integer convolution
algorithm, and a bound on each temporary integer in a running sum. -/
open Finset Filter
namespace Juntas.Numeric
open LWE

def cells (L k : ℕ) := 2*halfRange L k + 1
def checks (L : ℕ) : ℕ → ℕ
  | 0 => cells L 0 * (2*L+1)
  | k+1 => checks L k + cells L (k+1) * (2*L+1) * cells L k

theorem cells_mono {i j : ℕ} (L : ℕ) (h : i ≤ j) : cells L i ≤ cells L j := by
  unfold cells halfRange
  gcongr

theorem check_count (L k : ℕ) : checks L k ≤ (k+1)*(cells L k)^3 := by
  have h₀ : 2*L+1 = cells L 0 := by simp [cells,halfRange]
  induction k with
  | zero =>
    rw [checks,h₀,zero_add,one_mul,← pow_two]
    exact Nat.pow_le_pow_right (by unfold cells; omega) (by decide)
  | succ k ih =>
    have h := cells_mono L (Nat.le_succ k)
    rw [checks,Nat.succ_mul (k+1) ((cells L (k+1))^3)]
    apply Nat.add_le_add
    · exact ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    rw [h₀,pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cells_mono _ (Nat.zero_le _))) h

theorem poly_checks {L k : ℕ → ℕ} (hl : Poly L) (hk : Poly k) :
    Poly (fun i => checks (L i) (k i)) := by
  have hh : Poly (fun i => cells (L i) (k i)) :=
    ((Poly.const 2).mul ((((Poly.const 2).mul hk).add (Poly.const 1)).mul hl)).add (Poly.const 1)
  exact ((hk.add (Poly.const 1)).mul (hh.pow 3)).mono (Eventually.of_forall fun _ => check_count _ _)

theorem partial_bound (V : ℚ) (p L k : ℕ) (t : Index (halfRange L (k+1)))
    (I : Finset (Index L)) (J : Index L → Finset (Index (halfRange L k))) :
    (∑ x ∈ I, ∑ y ∈ J x,
      if integerAt _ y - 2*integerAt _ x = integerAt _ t then
        indexedCounts V p L x * get (lumpCounts V p L k) y else 0) ≤ 2^((p+1)*(k+2)) := by
  apply le_trans _ (entry_le V p L (k+1) t)
  unfold lumpCounts
  simp only [compute,step,get,Vector.getElem_ofFn,Fin.eta]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun _ _ _ => Nat.zero_le _))
  exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem product_bound (V : ℚ) (p L k : ℕ)
    (x : Index L) (y : Index (halfRange L k)) :
    indexedCounts V p L x * get (lumpCounts V p L k) y ≤ 2^((p+1)*(k+2)) := by
  have he := (single_le_sum (f := indexedCounts V p L) (fun _ _ => Nat.zero_le _)
    (mem_univ x)).trans_eq (ticket_total V p L)
  rw [show (p+1)*(k+2) = (p+1)*(k+1)+(p+1) by ring,pow_add,mul_comm]
  exact Nat.mul_le_mul (entry_le _ _ _ _ _) he

end Juntas.Numeric
