import Juntas.LumpRecursion

/-! Integer dynamic programming. A table is an eager vector, so
the previous layer is materialized once per stage. For each output
cell the inner loop enumerates the base and previous supports. -/
open Finset
namespace Juntas.Numeric
open LWE
abbrev Counts (L : ℕ) := Vector ℕ (2*L+1)

variable {L k D : ℕ}

def get (v : Counts L) (i : Index L) := v[i.val]

def init (w : Index L → ℕ) : Counts (halfRange L 0) :=
  Vector.ofFn fun i => ∑ j, if integerAt L j = integerAt _ i then w j else 0

def step (w : Index L → ℕ) (k : ℕ) (u : Counts (halfRange L k)) : Counts (halfRange L (k+1)) :=
  Vector.ofFn fun t => ∑ x : Index L, ∑ y : Index (halfRange L k),
    if integerAt _ y - 2*integerAt _ x = integerAt _ t then w x * get u y else 0

def compute (w : Index L → ℕ) : (k : ℕ) → Counts (halfRange L k)
  | 0 => init w
  | k+1 => step w k (compute w k)

def lumpCounts (V : ℚ) (p L k : ℕ) := compute (indexedCounts V p L) k

noncomputable section
variable {μ : Law (Small L)} {w : Index L → ℕ}

theorem zero_cell (t : Small (halfRange L 0)) :
    (lumpTable μ 0).w t = ∑ x : Small L, if x.val = t.val then μ.w x else 0 := by
  rw [lump_zero,Law.map_w,Law.prob,Law.mean]
  apply sum_congr rfl
  intro x _
  have he : clipInt (halfRange L 0) x.val = t ↔ x.val = t.val := by
    rw [← Subtype.val_inj,clip_val (by simpa [halfRange] using small_bound x)]
  simp only [he,mul_ite,mul_one,mul_zero]

theorem compute_exact (hw : ∀ i, μ.w (index L i) = (w i:ℝ) / D) (k : ℕ)
    (t : Index (halfRange L k)) :
    (lumpTable μ k).w (index _ t) = (get (compute w k) t : ℝ) / (D:ℝ)^(k+1) := by
  induction k with
  | zero =>
    rw [zero_cell,← (index L).sum_comp]
    simp only [compute,init,get,Vector.getElem_ofFn,Fin.eta,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_zero,
      sum_div,hw]
    apply sum_congr rfl
    intro i _
    change (if integerAt L i = integerAt _ t then (w i:ℝ)/D else 0) = _
    split <;> simp
  | succ k ih =>
    rw [lump_cell,← (index L).sum_comp]
    simp only [compute,step,get,Vector.getElem_ofFn,Fin.eta,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_zero,
      Nat.cast_mul,sum_div]
    apply sum_congr rfl
    intro x _
    rw [← (index (halfRange L k)).sum_comp]
    apply sum_congr rfl
    intro y _
    rw [hw,ih]
    change (if integerAt _ y - 2*integerAt _ x = integerAt _ t then
      (w x:ℝ)/D * ((get (compute w k) y:ℝ)/(D:ℝ)^(k+1)) else 0) = _
    split
    · rw [div_mul_div_comm,pow_succ' (D:ℝ) (k+1)]; rfl
    simp

theorem table_exact (V : ℚ) (p L k : ℕ) (i : Index (halfRange L k)) :
    (lumpTable (resulting V p L) k).w (index _ i) =
      (get (lumpCounts V p L k) i:ℝ) / (2:ℝ)^((p+1)*(k+1)) := by
  have he (j : Index L) := real_counts V p L (index L j)
  simp_rw [← indexed_count_eq] at he
  simpa only [Nat.cast_pow,Nat.cast_ofNat,pow_mul,lumpCounts] using compute_exact he k i

theorem entry_le (V : ℚ) (p L k : ℕ) (i : Index (halfRange L k)) :
    get (lumpCounts V p L k) i ≤ 2^((p+1)*(k+1)) := by
  have he := (lumpTable (resulting V p L) k).w_le_one (index _ i)
  rw [table_exact,div_le_one (by positivity)] at he
  exact_mod_cast he

end
end Juntas.Numeric
