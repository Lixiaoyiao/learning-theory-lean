import Juntas.Pilot

/-! Sequentially sampling the pilot maximum. The recursive sampler
does not depend on a finite upper bound for the observations. -/
noncomputable section
open Finset
namespace Juntas.Clock

def sampleMax (E : (ℕ → ℝ) → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | j+1, f => E (fun x => sampleMax E j (fun y => f (max x y)))

variable {Y : Type} {j : ℕ}

theorem cutoff_cons (time : Y → ℕ) (x : Y) (z : Fin j → Y) :
    cutoff time (Fin.cons x z) = max (time x) (cutoff time z) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    refine Fin.cases ?_ (fun a => ?_) i
    · simp
    simp only [Fin.cons_succ]
    exact (le_sup (f := fun i => time (z i)) (mem_univ a)).trans (le_max_right _ _)
  refine max_le ?_ (Finset.sup_le fun i _ => ?_)
  · simpa using (le_sup (f := fun i => time ((Fin.cons x z : Fin (j+1) → Y) i)) (mem_univ 0))
  simpa using (le_sup (f := fun a => time ((Fin.cons x z : Fin (j+1) → Y) a)) (mem_univ i.succ))

theorem sampleMax_law [Fintype Y] (μ : Law Y) (time : Y → ℕ)
    {E : (ℕ → ℝ) → ℝ} (he : ∀ f, μ.mean (fun x => f (time x)) = E f)
    (j : ℕ) (f : ℕ → ℝ) :
    (μ.iid j).mean (fun z => f (cutoff time z)) = sampleMax E j f := by
  induction j generalizing f with
  | zero =>
    have hz (z : Fin 0 → Y) : cutoff time z = 0 := by simp [cutoff]
    simp only [hz,Law.mean_const,sampleMax]
  | succ j ih =>
    rw [Law.mean_iid_succ,sampleMax,← he]
    apply congrArg μ.mean
    funext x
    simp_rw [cutoff_cons]
    exact ih (fun y => f (max (time x) y))

end Juntas.Clock
