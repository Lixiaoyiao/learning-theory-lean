import Juntas.ConditionDraw
import Juntas.CappedDecoder
import Juntas.TwentyOne
import Juntas.SupportDraw

/-! Explicit finite samplers for the hidden auxiliary information of
the LPN test. They are never used as advice by the actual decoder. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

variable {K J L N O : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype L] [DecidableEq L]
    [Fintype N] [DecidableEq N] [Fintype O] [DecidableEq O]
    {η : ℝ} {h₀ : 0 ≤ η} {h₁ : η ≤ 1}
    {c : Codec K} {S : TableBook h₀ h₁ c J L} {b : ℕ}
    (W : Kit S b) (e : Arrangement J O N)

def Kit.matchedColors (j : ℕ) :=
  Sampling.conditioned (W.paint j N) (colorsGood e) (fun _ => Classical.arbitrary J)
    (colorTries (Fintype.card J)*j)

def colorError (n k j : ℕ) :=
  1/(2:ℝ)^j + ↑(colorTries k * j) * (n * (1/2^j))

theorem matched_close (j : ℕ) :
    Close (colorError (Fintype.card N) (Fintype.card J) j)
      (conditionedColors e) (W.matchedColors e j) := by
  apply Sampling.conditioned_close (W.paint_close j N).symm _ (color_exists e)
  have h := no_color e
  rw [Law.prob_iid_all _ (fun x => ¬colorsGood e x),Law.prob_not] at h
  linarith

def legalSample (K : Type) [Field K] [Fintype K] [DecidableEq K] (k j : ℕ) :=
  Sampling.conditioned (Law.uniform (Fin k → Fin (k/2) → K)) NonzeroRows 0 j

variable {k n : ℕ}

theorem legal_close (c : Codec K) (hk : 32 ≤ k) (j : ℕ) :
    Close (1/(2:ℝ)^j) (values c hk) (legalSample K k j) := by
  have hr := rows_positive (J := Fin k) (L := Fin (k/2)) c
  rw [Fintype.card_fin,Fintype.card_fin] at hr
  have ht := Sampling.conditioned_close (Close.refl _ (le_refl (0:ℝ)))
    NonzeroRows (legal_positive c hk) 0 (s := 1) (by
      rw [pow_one]
      linarith [tiny_empty hk]) j
  simpa only [one_mul,mul_zero,add_zero,values,legalSample] using ht

def supportSample (n k j : ℕ) [NeZero (n.choose k)] :=
  (Sampling.drawSupport n k j).map ordered

theorem support_close [NeZero (n.choose k)] [Nonempty (Weight (Fin n) k)] (j : ℕ) :
    Close (1/(2:ℝ)^j) (supportLaw (Fin n) k) (supportSample n k j) :=
  (Sampling.draw_support n k j).map ordered

end Juntas.Decoding
