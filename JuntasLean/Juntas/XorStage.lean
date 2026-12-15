import Juntas.XorCoin
import Juntas.XorGap
import Juntas.CappedRank
import Juntas.SupportDraw

/-! A specific binary LPN test for XOR search, with bounded draws
both for the response correction and the hybrid row. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.XOR
open Decoding

variable {N J O D : Type} [DecidableEq N] [Fintype N] [DecidableEq J] [Fintype J]
    [DecidableEq O] [Fintype O] [DecidableEq D] [Fintype D]
    {p η : ℝ} {a b k d M : ℕ} {h : Valid p η k}
    (T : ExtraBook h a b)

def limitedRows (j : ℕ) (A : N → Bin D) (v : Bin D) :=
  (errors N p h.nonneg (by linarith [h.small])).bind fun z =>
    (T.output j).bind fun y =>
      (Law.uniform (Bin D)).map (sample A v z y)

theorem rows_near (j : ℕ) (A : N → Bin D) (v : Bin D) :
    Close (1/(2:ℝ)^j) (publicRows h A v) (limitedRows T j A v) :=
  Close.under _ (fun _ => (T.accurate j).symm.bind _)

def cappedErrors (J : Type) [Fintype J] [DecidableEq J] (j : ℕ) :=
  (errors J p h.nonneg (by linarith [h.small])).prodLaw (T.output j)

theorem error_near (j : ℕ) :
    Close (1/(2:ℝ)^j) (bitsError J h) (cappedErrors T J j) := by
  intro g hg
  rw [bitsError,cappedErrors,Law.mean_prodLaw,Law.mean_prodLaw]
  exact Law.mean_abs_diff _ fun x => (T.accurate j).symm _ fun y => hg (x,y)

variable (e : Arrangement J O N) (hk : Fintype.card J = k)
    (hd : Fintype.card D = d+k) (ho : Fintype.card O ≤ d^2)

def shortMap :
    Arrangement O (Fin (d^2-Fintype.card O)) (Fin (d^2)) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le ho])

include hk hd in
omit [DecidableEq J] [DecidableEq D] in
theorem xor_rank : finrank F2 (Bin D) = finrank F2 (Bin J) + finrank F2 (Bin (Fin d)) := by
  simp [Bin,hd,hk,add_comm]

variable [NeZero M] (g : (Fin M → Example (Cube N)) → ℝ)

def testAt (j : ℕ) : LpnDecision d :=
  let μ := binaryNoise p h.nonneg (by linarith [h.small]) O
  let L := takeBits (shortMap (O := O) (d := d) ho)
  fun A z => cappedRank (unsigned μ) (cappedErrors T J j)
    (identity (O := O)) (observe e) (fun _ _ => g) (xor_rank (J := J) (D := D) hk hd)
    (Law.point 0) (Sampling.draw M j) (L.comp A) (L z)

theorem valid_test (hg : Test g) (j : ℕ) (A) :
    Test (testAt T e hk hd ho g j A) :=
  fun _ => rank_valid _ _ _ _ _ _ (fun _ _ => hg) _ _ _ _

theorem at_gap (hg : Test g) (j : ℕ) :
    |rowGap h D (location e) g -
      lpnGap (binaryNoise p h.nonneg (by linarith [h.small]) _)
        (testAt T e hk hd ho g j) * M| ≤
      1/(2:ℝ)^d + hybridPenalty M (1/2^j) 0 (1/2^j) * M := by
  let μ := binaryNoise p h.nonneg (by linarith [h.small]) O
  have hs : (unsigned μ).sample = Law.point 0 := by
    ext x
    change |(unsigned μ).k x|/absMass (unsigned μ).k = _
    rw [no_price,div_one]
    by_cases hx : x = 0 <;> simp [hx,unsigned,Law.point]
    exact Ne.symm hx
  have he := capped_gap (unsigned μ) (identity (O := O)) (observe e) (fun _ _ => g)
    (xor_rank (J := J) (D := D) hk hd) (error_near T j) (κ := Law.point 0) (ε := 0)
    (by rw [hs]; exact Close.refl _ le_rfl) (Sampling.draw_close M j)
    (fun _ _ => hg) (NeZero.pos M)
  let L := takeBits (shortMap (O := O) (d := d) ho)
  unfold testAt
  dsimp only
  rw [project_lpn L (take_all _),take_error,row_gap_eq e h _ hk]
  rw [no_price,mul_one] at he
  simpa only [μ,Bin,finrank_pi,Fintype.card_fin] using he

end Juntas.XOR
