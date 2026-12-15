import Juntas.BinaryBounds
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! Exact integer cutoffs, including the two regimes of Theorem 4. -/
noncomputable section
open Real
namespace Juntas.Trade

def expense (r : ℕ) (s : ℝ) := max (√(r:ℝ)) (r/s)
def cutoff (r : ℕ) (s : ℝ) := ⌊min s (√(r:ℝ))⌋₊
def oddAbove (x : ℝ) := 2*⌊(x+1)/2⌋₊+1
def oddBelow (x : ℝ) := 2*⌊(x-1)/2⌋₊+1
def blocks (r : ℕ) (s : ℝ) :=
  if s ≤ √(r:ℝ) then oddAbove (1024*(s+1)) else oddBelow (√(r:ℝ))
def weight (r : ℕ) (s : ℝ) := sparseWeight r (blocks r s)
def sampleExponent (r : ℕ) (s : ℝ) :=
  if s ≤ √(r:ℝ) then s else (blocks r s:ℝ)/2048

variable {x s : ℝ} {r : ℕ}

theorem above (hx : 0 ≤ x) : x < oddAbove x ∧ (oddAbove x:ℝ) ≤ x+2 := by
  unfold oddAbove
  push_cast
  constructor <;> linarith [Nat.floor_le (by positivity : 0 ≤ (x+1)/2),
    Nat.lt_floor_add_one ((x+1)/2)]

theorem below (hx : 1 ≤ x) : x-2 < oddBelow x ∧ (oddBelow x:ℝ) ≤ x := by
  unfold oddBelow
  push_cast
  constructor <;> linarith [Nat.floor_le (by linarith : 0 ≤ (x-1)/2),
    Nat.lt_floor_add_one ((x-1)/2)]

theorem odd (r : ℕ) (s : ℝ) : blocks r s % 2 = 1 := by
  unfold blocks oddAbove oddBelow
  split <;> omega

theorem expense_eq (hr : 1 ≤ r) (hs : 1 ≤ s) :
    expense r s * min s (√(r:ℝ)) = r := by
  have hp : 0 < s := by linarith [show 1 ≤ (r:ℝ) by exact_mod_cast hr]
  have h := Real.sq_sqrt (by positivity : (0:ℝ) ≤ r)
  have hh : 0 ≤ √(r:ℝ) := Real.sqrt_nonneg _
  unfold expense
  rcases le_total s (√(r:ℝ)) with he|he
  · have ht : √(r:ℝ) ≤ r/s := (le_div_iff₀ hp).mpr (by nlinarith)
    rw [min_eq_left he,max_eq_right ht,div_mul_cancel₀ _ hp.ne']
  have ht : r/s ≤ √(r:ℝ) := (div_le_iff₀ hp).mpr (by nlinarith)
  rw [min_eq_right he,max_eq_left ht,← sq,h]

theorem cutoff_bounds (hr : 1 ≤ r) (hs : 1 ≤ s) :
    1 ≤ cutoff r s ∧ cutoff r s * cutoff r s ≤ r ∧ (cutoff r s:ℝ) ≤ s ∧
    ((r / cutoff r s:ℕ):ℝ) + (cutoff r s:ℝ) ≤ 3*expense r s := by
  let a := cutoff r s
  have hs' : 1 ≤ √(r:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  have ha : 1 ≤ a := Nat.le_floor (by simpa using (le_min hs hs'))
  have he : (a:ℝ) ≤ min s (√(r:ℝ)) := Nat.floor_le (by positivity)
  have hl : (a:ℝ) ≤ √(r:ℝ) := le_trans he (min_le_right _ _)
  have hh : a*a ≤ r := by
    have hx := (Real.le_sqrt (by positivity : 0 ≤ (a:ℝ)) (by positivity : 0 ≤ (r:ℝ))).mp hl
    rw [sq] at hx
    exact_mod_cast hx
  refine ⟨ha,hh,he.trans (min_le_left _ _),?_⟩
  have hu : min s (√(r:ℝ)) ≤ 2*a := by
    have h₀ : 1 ≤ (a:ℝ) := by exact_mod_cast ha
    have h₁ : min s (√(r:ℝ)) < a+1 := Nat.lt_floor_add_one _
    linarith
  have hx := expense_eq hr hs
  have hp : √(r:ℝ) ≤ expense r s := le_max_left _ _
  have hy := mul_le_mul_of_nonneg_left hu ((Real.sqrt_nonneg _).trans hp)
  have hr' : ((r/a:ℕ):ℝ)*a ≤ r := by exact_mod_cast Nat.div_mul_le_self r a
  have hv : ((r/a:ℕ):ℝ) ≤ 2*expense r s := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast ha : 0 < (a:ℝ))
    linarith only [hr',hx,hy]
  change ((r/a:ℕ):ℝ)+a ≤ _
  linarith

end Juntas.Trade
