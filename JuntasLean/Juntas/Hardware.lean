import Juntas.DecoderMargin
import Juntas.SignSample

/-! Input-independent public data and sampling tables at the chosen
parameters. The kit is constructed without the learner or an instance. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

abbrev Remaining (u k : ℕ) := Fin (Fintype.card (Fin (population u)) - k)

theorem unused_le (u k : ℕ) : Fintype.card (Remaining u k) ≤ population u := by
  simp [Remaining]

theorem height_rank (u k : ℕ) :
    Fintype.card (Fin (height u k)) = dimension u + 512*Fintype.card (Fin k) := by
  rw [Fintype.card_fin,Fintype.card_fin,height]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {u k : ℕ}
  [Nonempty (Fin k)] {c : Codec K}

def Hardware (c : Codec K) (u k : ℕ) [Nonempty (Fin k)] :=
  (Wire (Fin (population u)) (Fin (k/2)) (Fin (padLength u k)) (Fin (bitLength u))) ×
  (Σ S : Book c u k, Kit S (3*u)) ×
  (Σ h : PLift (rate u < 1/2), SignKit (rate_positive u).le (rate_bound u) h.down (3*u)) ×
  PLift (Fintype.card (Remaining u k) * 512 ≤ dimension u ^2)

namespace Hardware
def w (V : Hardware c u k) := V.1
def S (V : Hardware c u k) := V.2.1.1
def W (V : Hardware c u k) := V.2.1.2
theorem small (V : Hardware c u k) : rate u < 1/2 := V.2.2.1.1.down
def T (V : Hardware c u k) : SignKit (rate_positive u).le (rate_bound u) V.small (3*u) :=
  V.2.2.1.2
theorem room (V : Hardware c u k) : Fintype.card (Remaining u k) * 512 ≤ dimension u ^2 :=
  V.2.2.2.down
end Hardware

set_option exponentiation.threshold 1024 in
theorem hardware_exists (c : Codec K) (hu : 512 ≤ u) (hk : k ≤ 8*u) :
    Nonempty (Hardware c u k) := by
  obtain ⟨w⟩ := wiring hk
  obtain ⟨S⟩ := available_book c hu hk
  have h : rate u < 1/2 := by linarith [rate_tiny hu,rate_positive u]
  obtain ⟨T⟩ := signed_kit hu h
  have ht : columnCost (Fintype.card (Fin k)+Fintype.card (Fin (k/2)))
      (Fintype.card K) (rate u) < 1/2 := by
    rw [Fintype.card_fin,Fintype.card_fin,c.cardinal]
    exact column_small hu hk
  obtain ⟨W⟩ := kit_exists S (d := 3*u) rfl (by linarith [rate_tiny hu,rate_positive u]) ht
  refine ⟨⟨w,⟨S,W⟩,⟨⟨h⟩,T⟩,⟨?_⟩⟩⟩
  rw [Fintype.card_fin,Fintype.card_fin]
  exact space_for_lpn (by omega) k

end Juntas.Decoding
