import Juntas.Solve
import Juntas.Predict

/-! On the ideal branch, exact support recovery followed by solving
the restricted linear system. Randomized evaluators are allowed. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.Decoding
variable {K N I L α κ Ω X G : Type} [Field K] [Fintype K] [DecidableEq K]
  [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype α] [DecidableEq α] [Fintype X] [Fintype Ω]
  [AddCommGroup G] [Module K G] {k r m t : ℕ}

def recoverRows (w : Wire N L κ α) (ν : Law Ω) (eval : X → Cube α → Ω → Bool)
    (A : Learner (Cube α) X m) (t r k : ℕ) (D : N → G) (B : L → G)
    (z : Fin m → Example (Cube α)) : Law (Option (N → L → K)) :=
  (recoverSupport ν eval A t r z).map (fun s => verify D B k (readPositions w s))

variable (c : Codec K) (w : Wire N L κ α) (ν : Law Ω)
  (eval : X → Cube α → Ω → Bool) (A : Learner (Cube α) X m)

theorem positions_exact {Z : N → L → K} {D : N → G}
    {F : (I → K) →+ (L → K)} (hf : Separated c F)
    (ha : NoRelation K D (2*k)) (hk : (active Z).card = k)
    (hr : r = 512*(k+Fintype.card L))
    (h : 2/3 ≤ success ν eval A (labeled (predicate c w Z F)) (1/2^(r+4)))
    (ht : 0 < t) (hb : log (200*Fintype.card α) ≤ (t:ℝ) / 2^(2*r+3)) :
    66/100 ≤ (((labeled (predicate c w Z F)).iid m).bind
      (recoverRows w ν eval A t r k D (syndromeMatrix D Z))).w (some Z) := by
  have hj : IsJunta (predicate c w Z F) r := by
    rw [hr,← hk]
    exact target_junta _ _ _ _
  have hh := recoverSupport_accuracy ν eval A hj h ht hb
  unfold recoverRows
  rw [← Law.map_bind,Law.map_w]
  refine hh.trans (Law.prob_mono _ ?_)
  intro s hs
  rw [hs,readPositions_exact c w Z F hf,verify_accept ha hk]

def branchScore (w : Wire N L κ α) (ν : Law Ω) (eval : X → Cube α → Ω → Bool)
    (A : Learner (Cube α) X m) (t r k : ℕ) (D : N → G) (Z : N → L → K)
    (z : Fin m → Example (Cube α)) :=
  (recoverRows w ν eval A t r k D (syndromeMatrix D Z) z).w (some Z)

theorem branchScore_test (D : N → G) (Z : N → L → K) :
    Test (branchScore w ν eval A t r k D Z) :=
  fun _ => ⟨Law.nonneg _ _,Law.w_le_one _ _⟩

theorem ideal_correct {Z : N → L → K} {D : N → G}
    {F : (I → K) →+ (L → K)} (hf : Separated c F)
    (ha : NoRelation K D (2*k)) (hk : (active Z).card = k)
    (hr : r = 512*(k+Fintype.card L))
    (h : 2/3 ≤ success ν eval A (labeled (predicate c w Z F)) (1/2^(r+4)))
    (ht : 0 < t) (hb : log (200*Fintype.card α) ≤ (t:ℝ) / 2^(2*r+3)) :
    66/100 ≤ ((labeled (predicate c w Z F)).iid m).mean (branchScore w ν eval A t r k D Z) :=
  positions_exact c w ν eval A hf ha hk hr h ht hb

end Juntas.Decoding
