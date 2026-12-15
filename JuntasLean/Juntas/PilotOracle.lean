import Juntas.Stream

/-! The analysis may pad a pilot up to a time B, but its sampling
semantics only requests examples when the process actually reads.
The resulting operation is independent of B. -/
noncomputable section
namespace Juntas.Clock.Online
variable {Y H : Type} [Fintype Y]

def expect (μ : Law Y) : Online Y H → (ℕ × H → ℝ) → ℝ
  | .done h, f => f (0,h)
  | .tick p, f => expect μ p (f ∘ inc)
  | .read p, f => μ.mean fun y => expect μ (p y) (f ∘ inc)

theorem match_padded (p : Online Y H) (μ : Law Y) (f : ℕ × H → ℝ)
    {t : ℕ} (ext : (Fin t → Y) → ℕ → Y)
    (he : ∀ z (i : Fin t), ext z i.val = z i)
    (ht : ∀ z, (p.run (ext z)).1 ≤ t) :
    (μ.iid t).mean (fun z => f (p.run (ext z))) = expect μ p f := by
  induction p generalizing f t with
  | done h =>
    simp only [run,expect,Law.mean_const]
  | tick p ih =>
    rw [expect]
    exact ih (f ∘ inc) ext he (fun z => Nat.le_of_succ_le (ht z))
  | read p ih =>
    cases t with
    | zero =>
      have hz := ht (fun i => Fin.elim0 i)
      simp [run,inc] at hz
    | succ t =>
      rw [Law.mean_iid_succ,expect]
      apply congrArg μ.mean
      funext y
      let tail := fun (z : Fin t → Y) i => ext (Fin.cons y z) (i+1)
      have hh (z : Fin t → Y) : ext (Fin.cons y z) 0 = y := by
        simpa using he (Fin.cons y z) 0
      have hh' (z : Fin t → Y) :
          (.read p : Online Y H).run (ext (Fin.cons y z)) = inc ((p y).run (tail z)) := by
        rw [run,hh]
      simp_rw [hh']
      refine ih y (f ∘ inc) tail ?_ ?_
      · intro z i
        simpa [tail] using he (Fin.cons y z) i.succ
      intro z
      have hu := ht (Fin.cons y z)
      rw [hh'] at hu
      exact Nat.le_of_succ_le_succ hu

end Juntas.Clock.Online
