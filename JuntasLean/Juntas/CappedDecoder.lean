import Juntas.SamplerKit
import Juntas.Trajectory

/-! An explicit bounded-draw version of all trials. The same table
can be used across different colors and all training examples. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K N L J D α κ X Ω : Type} [Field K] [Module F2 K] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D]
  [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [Fintype X] [Fintype Ω] {m t : ℕ}
  {η : ℝ} {h₀ : 0 ≤ η} {h₁ : η ≤ 1}
  {c : Codec K} (w : Wire N L κ α) (ν : Law Ω)
  (eval : X → Cube α → Ω → Bool) (A : Learner (Cube α) X m)
  (S : TableBook h₀ h₁ c J L)

def trialError (N G k m j : ℕ) : ℝ :=
  colorTries k * ((N:ℝ) * (1/2^j) + (G:ℝ) * (m * (1/2^j)))

namespace Kit
variable [Nonempty J] {d : ℕ} {S} (W : Kit S d)

def once (j t : ℕ) (P : N → D → K) (B : L → D → K) (χ : N → J) (H : J → L → K) :
    Law (Option (N → L → K)) :=
  if hs : Separated c (systematic H) then
    ((W.cappedRows j χ P B H hs).iid m).bind (solver c w ν eval A J t P B)
  else Law.point none

def singleColor (j t : ℕ) (P : N → D → K) (B : L → D → K) (χ : N → J) :=
  many (W.once w ν eval A j t P B χ) (validated P B (Fintype.card J))

def solve (j t : ℕ) (P : N → D → K) (B : L → D → K) :=
  repeatPick ((W.paint j N).bind (W.singleColor w ν eval A j t P B))
    (colorTries (Fintype.card J)) (validated P B (Fintype.card J))

theorem once_close (j t : ℕ) (P : N → D → K) (B : L → D → K) (χ : N → J) (H : J → L → K) :
    Close (m * (1/(2:ℝ)^j)) (W.once w ν eval A j t P B χ H) (attempt w ν eval A S t P B χ H) := by
  unfold once attempt
  split
  · rename_i hs
    exact ((W.capped_close j χ P B H hs).iid m).bind _
  exact Close.refl _ (by positivity)

theorem color_close (j t : ℕ) (P : N → D → K) (B : L → D → K) (χ : N → J) :
    Close (Fintype.card (J → L → K) * (m * (1/(2:ℝ)^j)))
      (W.singleColor w ν eval A j t P B χ) (runColor w ν eval A S t P B χ) :=
  (Law.pi_close (W.once_close w ν eval A j t P B χ)).map _

theorem solve_close (j t : ℕ) (P : N → D → K) (B : L → D → K) :
    Close (trialError (Fintype.card N) (Fintype.card (J → L → K)) (Fintype.card J) m j)
      (W.solve w ν eval A j t P B) (decoder w ν eval A S t P B) :=
  (((W.paint_close j N).bind_both (W.color_close w ν eval A j t P B)).iid _).map _

end Kit
end Juntas.Decoding
