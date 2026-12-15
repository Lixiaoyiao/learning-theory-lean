import Juntas.CenterTables
import Juntas.FairBook
import Juntas.Decoder

/-! Bounded rejection for the rational center prior of each
separated guess, and independent uniform colors. -/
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

def priorBits (K J L : Type) [Fintype K] [Fintype J] [Fintype L] (d : ℕ) :=
  bitBound (Fintype.card K^Fintype.card L) (d*512*(Fintype.card J + Fintype.card L))

structure Kit [Nonempty J] (S : TableBook h₀ h₁ c J L) (d : ℕ) where
  colors : Sampling.Book (Law.uniform J) (Nat.clog 2 (Fintype.card J))
  prior : ∀ H hs, Sampling.Book (S H hs).π (priorBits K J L d)

variable [Nonempty J] {d j : ℕ}

omit [Module F2 K] in
theorem kit_exists (he : η = 1/(2:ℝ)^d) (hη : 512*η ≤ 1)
    (ht : columnCost (Fintype.card J+Fintype.card L) (Fintype.card K) η < 1/2) :
    Nonempty (Kit S d) := by
  obtain ⟨u⟩ := Sampling.book (Classical.arbitrary J) (uniform_grid J)
    Fintype.card_pos (Nat.le_pow_clog (by decide : 1 < 2) _)
  have h (H hs) : Nonempty (Sampling.Book (S H hs).π (priorBits K J L d)) := by
    obtain ⟨M,hM,hb,hg⟩ := scheme_table h₀ h₁ (S H hs) he hη ht
    exact Sampling.book 0 hg hM hb
  exact ⟨⟨u,fun H hs => Classical.choice (h H hs)⟩⟩

namespace Kit
variable {S} (W : Kit S d)

def paint (j : ℕ) (N : Type) [Fintype N] [DecidableEq N] :=
  Law.piLaw fun _ : N => W.colors.output j

omit [Module F2 K] in
theorem paint_close (j : ℕ) (N : Type) [Fintype N] [DecidableEq N] :
    Close (Fintype.card N * (1/(2:ℝ)^j)) (W.paint j N) (Law.uniform _) := by
  have h := W.colors.repeated N j
  rw [Law.uniform_pi] at h
  exact h

def cappedRows (j : ℕ) (χ : N → J) (P : N → D → K) (B : L → D → K)
    (H : J → L → K) (hs : Separated c (systematic H)) :=
  ((W.prior H hs).output j).bind fun a =>
    (allNoise h₀ h₁ (N ⊕ L)).bind fun x =>
      (Law.uniform (Bin D)).map fun s => (S H hs).scene χ P B s a x

theorem capped_close (j : ℕ) (χ : N → J) (P : N → D → K) (B : L → D → K)
    (H : J → L → K) (hs : Separated c (systematic H)) :
    Close (1/(2:ℝ)^j) (W.cappedRows j χ P B H hs) ((S H hs).publicRows χ P B) :=
  ((W.prior H hs).accurate j).bind _

end Kit
end Juntas.Decoding
