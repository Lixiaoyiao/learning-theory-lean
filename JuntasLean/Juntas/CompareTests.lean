import Juntas.Bernoulli
import Juntas.Statistics
import Juntas.Batch
import Juntas.Regroup

/-! Sampling two test outputs and taking their difference estimates
a gap even if the common null acceptance probability is unknown. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
variable {X Y : Type} [Fintype X] [Fintype Y] (ν : Law X)
    {D : X → ℝ} (hd : Test D)

def payoff (p : Bool × Bool) : ℝ :=
  (if p.1 then 1 else 0) - (if p.2 then 1 else 0)

theorem payoff_bound (p : Bool × Bool) : |payoff p - 0| ≤ 1 := by
  rcases p with ⟨_|_,_|_⟩ <;> norm_num [payoff]

def runTest (hd : Test D) (x : X) := coin (D x) (hd x).1 (hd x).2
def compare (hd : Test D) (x : X) :=
  (runTest hd x).prodLaw (ν.bind (runTest hd))

omit [Fintype X] in
theorem run_mean (x : X) :
    (runTest hd x).mean (fun b => if b then 1 else 0) = D x := by
  simp [Law.mean,runTest,coin]

theorem compare_mean (μ : Law X) :
    (μ.bind (compare ν hd)).mean payoff = μ.mean D - ν.mean D := by
  rw [Law.mean_bind]
  simp only [compare,payoff,Law.mean_prodLaw,Law.mean_sub]
  simp only [Law.mean_bind,Law.mean_const,run_mean]
  congr 1
  apply congrArg μ.mean
  funext x
  refine Eq.trans ?_ (run_mean hd x)
  apply congrArg (runTest hd x).mean
  funext b
  refine Eq.trans ?_ (ν.mean_const (if b then 1 else 0))
  apply congrArg ν.mean
  funext y
  exact (runTest hd y).mean_const _

variable {m b t : ℕ}

def foldTape (μ : Law Y) (b m : ℕ) := (μ.iid b).iid m

def oneTest {D : (Fin m → Fin b → X) → ℝ} (hd : Test D) (K : Y → Law X)
    (y : Fin (m*b) → Y) :=
  (Law.piLaw (fun i => K (y i))).bind fun z =>
    compare (foldTape ν b m) hd (Law.cut finProdFinEquiv z)

theorem oneTest_law {D : (Fin m → Fin b → X) → ℝ}
    (hd : Test D) (K : Y → Law X) (μ : Law Y) :
    (μ.iid (m*b)).bind (oneTest ν hd K) =
      (foldTape (μ.bind K) b m).bind (compare (foldTape ν b m) hd) := by
  have hh : ((μ.bind K).iid (m*b)).map (Law.cut finProdFinEquiv) = foldTape (μ.bind K) b m :=
    Law.iid_cut _ _
  rw [← hh,Law.bind_map,Law.iid_bind,Law.bind_assoc]
  rfl

def testSeries (t : ℕ) {D : (Fin m → Fin b → X) → ℝ} (hd : Test D) (K : Y → Law X)
    (y : Fin (t*(m*b)) → Y) := Law.piLaw fun i : Fin t =>
      oneTest ν hd K (Law.cut finProdFinEquiv y i)

theorem series_law {D : (Fin m → Fin b → X) → ℝ} (hd : Test D) (K : Y → Law X)
    (μ : Law Y) (t : ℕ) :
    (μ.iid (t*(m*b))).bind (testSeries ν t hd K) =
      ((foldTape (μ.bind K) b m).bind (compare (foldTape ν b m) hd)).iid t := by
  have hh : (μ.iid (t*(m*b))).map (Law.cut finProdFinEquiv) =
      (μ.iid (m*b)).iid t := Law.iid_cut _ _
  rw [← oneTest_law,Law.iid_bind,← hh,Law.bind_map]
  rfl

end Juntas.XOR
