import Juntas.XorBound
import Juntas.Twelve
import Juntas.FiniteDecoder

noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
open Decoding

variable {u k b m a l : ℕ} {h : Valid (rate u) (dyadic u) k}
    {T : (Fin m → Fin b → Example (Cube (SupportIndex u))) → ℝ}
    (ht : Test T) (V : ExtraBook h a l)
    [NeZero ((population u).choose k)] [NeZero (repeats u * (m*b))]

theorem capacity (u k : ℕ) : Fintype.card (SupportIndex u) - k ≤ dimension u ^2 := by
  rw [Fintype.card_fin]
  exact enough_columns u k

def testIndex (S : Weight (SupportIndex u) k) :=
  supportTest ht V (D := xorRows u k) (Fintype.card_fin _) (capacity u k)
    (repeats u) (attempts (rowBudget u b m)) S

def distinguish : LpnDecision (dimension u) :=
  averageLpn (Sampling.drawSupport (population u) k (attempts (rowBudget u b m)))
    (testIndex ht V)

def recover : Algorithm (SupportIndex u) (xorRows u k) :=
  finiteSearch ht V (repeats u) (attempts (rowBudget u b m))

omit [NeZero ((population u).choose k)] in
theorem test_valid (S : Weight (SupportIndex u) k) (R) : Test (testIndex ht V S R) :=
  support_valid _ _ _ _ _ _ _

theorem finite_12 [Nonempty (Weight (SupportIndex u) k)] (hu : 6 ≤ u)
    (hT : MatchGap h T) :
    (∀ R, Test (distinguish ht V R)) ∧
      (1/2 < recovery k (recover ht V) ∨
        1/(40*rowBudget u b m) ≤ |Hardware.score u (distinguish ht V)|) := by
  have hr : 0 < repeats u := by
    have : 0 < u := by omega
    unfold repeats; positivity
  let j := attempts (rowBudget u b m)
  have he := ensemble ht V (D := xorRows u k) (Fintype.card_fin _) (capacity u k) hT j hr
  have hs := average_close (Sampling.draw_support (population u) k j) (test_valid ht V)
    (binaryNoise (rate u) (rate_positive u).le (rate_bound u) (Fin (dimension u ^ 2)))
  rw [Fintype.card_fin] at he
  refine ⟨average_valid _ (test_valid ht V),?_⟩
  exact xor_margin (NeZero.pos (repeats u * (m*b))) he hs (fail_small (by omega))
    (rank_small (dimension_big (by omega)))

end Juntas.XOR
