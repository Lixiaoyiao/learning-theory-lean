import Juntas.Countable
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Discrete Gaussian on a coset. Squared width V is used throughout.
The law on indices n generates the integer a*n+r. -/
noncomputable section
open Real
open scoped Classical
namespace Juntas
namespace Discrete
def totalShift (f : ℤ → ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2,p.1 - f p.2)
  invFun p := (f p.1 + p.2,p.1)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Law of f(X)+Y for independent integer-valued X,Y. -/
def sumLaw (μ ν : Discrete ℤ) (f : ℤ → ℤ) :=
  ((μ.product ν).reindex (totalShift f)).marginal

theorem sum_weight (μ ν : Discrete ℤ) (f : ℤ → ℤ) (t : ℤ) :
    (sumLaw μ ν f).w t = ∑' i, μ.w i * ν.w (t-f i) := rfl

theorem sum_mean (μ ν : Discrete ℤ) (f : ℤ → ℤ) {g : ℤ → ℝ} (hg : Test g) :
    (sumLaw μ ν f).mean g = μ.mean fun i => ν.mean fun j => g (f i+j) := by
  rw [sumLaw,marginal_mean _ hg]
  let h : ℤ × ℤ → ℝ := fun z => g (f z.1+z.2)
  have he : (fun p : ℤ × ℤ => g p.1) = h ∘ totalShift f := by
    funext p; simp [h,totalShift]
  rw [he,reindex_mean,mean_product _ _ (show Test h from fun z => hg _)]

theorem sum_project (μ ν : Discrete ℤ) (f : ℤ → ℤ)
    {X : Type} [Fintype X] (g : ℤ → X) :
    (sumLaw μ ν f).project g = (μ.product ν).project (fun z => g (f z.1+z.2)) := by
  ext x
  have ht (κ : Discrete ℤ) :
      (κ.project g).w x = κ.mean (fun t => if g t = x then 1 else 0) := by
    simp [project,mean,mul_ite]
  rw [ht,sum_mean μ ν f (fun z => by split <;> norm_num)]
  have hh : Test (fun z : ℤ × ℤ => if g (f z.1+z.2) = x then 1 else 0) :=
    fun z => by dsimp only; split <;> norm_num
  rw [← mean_product _ _ hh]
  simp [project,mean,mul_ite]

end Discrete
namespace Gaussian

def raw (V : ℝ) (n : ℤ) := exp (-π / V * (n:ℝ)^2)
def location (a r n : ℤ) := a*n+r
def partition (V : ℝ) (a r : ℤ) := ∑' n : ℤ, raw V (location a r n)

theorem summable_raw {V : ℝ} (hv : 0 < V) : Summable (raw V) := by
  have hn : -π / V < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) hv
  have hh : Summable (fun n : ℕ => raw V n) := by
    apply Summable.of_nonneg_of_le (fun n => (exp_pos _).le) _
      (summable_geometric_of_lt_one (exp_pos (-π / V)).le (exp_lt_one_iff.mpr hn))
    intro n
    change raw V n ≤ _
    rw [raw,← Real.exp_nat_mul,exp_le_exp,Int.cast_natCast,mul_comm (n:ℝ)]
    apply mul_le_mul_of_nonpos_left _ hn.le
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  exact Summable.of_nat_of_neg hh (by simpa [raw] using hh)

theorem location_injective {a : ℤ} (ha : a ≠ 0) (r : ℤ) :
    Function.Injective (location a r) :=
  fun _ _ h => mul_left_cancel₀ ha (add_right_cancel h)

theorem summable_coset {V : ℝ} {a : ℤ} (hv : 0 < V) (ha : a ≠ 0) (r : ℤ) :
    Summable (fun n => raw V (location a r n)) :=
  (summable_raw hv).comp_injective (location_injective ha r)

theorem partition_pos {V : ℝ} {a : ℤ} (hv : 0 < V) (ha : a ≠ 0) (r : ℤ) :
    0 < partition V a r :=
  (summable_coset hv ha r).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

def coset {V : ℝ} (hv : 0 < V) {a : ℤ} (ha : a ≠ 0) (r : ℤ) : Discrete ℤ where
  w n := raw V (location a r n) / partition V a r
  nonneg _ := div_nonneg (exp_pos _).le (partition_pos hv ha r).le
  total := by
    have hh := (summable_coset hv ha r).hasSum.div_const (partition V a r)
    change HasSum _ (partition V a r / partition V a r) at hh
    rwa [div_self (partition_pos hv ha r).ne'] at hh

def D {V : ℝ} (hv : 0 < V) := coset hv (one_ne_zero : (1:ℤ) ≠ 0) 0
def Z (V : ℝ) := partition V 1 0

theorem Z_pos {V : ℝ} (hv : 0 < V) : 0 < Z V :=
  partition_pos hv one_ne_zero _

theorem D_w {V : ℝ} (hv : 0 < V) (n : ℤ) : (D hv).w n = raw V n / Z V := by
  simp only [D,coset,location,one_mul,add_zero,Z]

theorem Z_one {V : ℝ} (hv : 0 < V) : 1 ≤ Z V := by
  have hh := (summable_coset hv (one_ne_zero : (1:ℤ) ≠ 0) 0).le_tsum 0
    (fun _ _ => (exp_pos _).le)
  exact le_trans (by simp [raw,location]) hh

end Gaussian
end Juntas
