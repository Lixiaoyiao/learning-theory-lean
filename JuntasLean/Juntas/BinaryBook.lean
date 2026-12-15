import Juntas.CenterTables
import Juntas.FairBook
import Juntas.SparseReduction

/-! Common-denominator preparation for the sparse parity channel.
Every table entry depends only on the public parameters. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {η : ℝ} {h₀ : 0 ≤ η} {h₁ : η ≤ 1} {d : ℕ}

theorem prior_from_channel (μ π : Law (Cube ι)) (L : Cube ι → Equiv.Perm (Cube ι))
    (hp : (plantedRows (∅ : Finset J) μ).bind (encodeRow L π) = cleanRows ∅) :
    π.bind (fun c => μ.map (fun x => shift c (L c x))) = Law.uniform _ := by
  apply Law.ext_mean
  intro g
  have he := congrArg (fun p => Law.mean p (fun z => g z.1.2)) hp
  dsimp only at he
  have hh (e : Cube ι) (A : J → Cube ι) (c : Cube ι) :
      (binaryChange (L c) c J (A,shift (columns (∅ : Finset J) A) e)).2 = shift c (L c e) := by
    rw [columns_empty,zeros_shift]
    exact shift_comm _ _
  simp only [plantedRows,cleanRows,encodeRow,Law.mean_bind,Law.mean_map,hh,
    Law.mean_const,← Law.uniform_prod,Law.mean_prodLaw] at he
  simp only [Law.mean_bind,Law.mean_map]
  rw [Law.mean_comm]
  simpa only [Law.mean_const] using he

def centerBits (b d : ℕ) := bitBound (2^b) (d*b)

structure BinaryBook (ι J : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (d : ℕ) where
  L : Cube ι → Equiv.Perm (Cube ι)
  linear : ∀ c, BinaryLinear (L c)
  π : Law (Cube ι)
  prior : Sampling.Book π (centerBits (Fintype.card ι) d)
  null : (Law.uniform (BinaryInput ι J)).bind (encodeRow L π) = Law.uniform _
  plant : ∀ S : Finset J, Close (binaryLoss (Fintype.card ι) η)
    ((plantedRows S (errors ι η h₀ h₁)).bind (encodeRow L π)) (cleanRows S)

theorem binary_book (ho : oddSize ι) (he : η = 1/(2:ℝ)^d)
    (hd : (2:ℝ)^Fintype.card ι * (Fintype.card ι * η) < 1/2) :
    Nonempty (BinaryBook ι J h₀ h₁ d) := by
  let P := fun e : Cube ι => wt e ≤ Fintype.card ι/64
  let μ := errors ι η h₀ h₁
  have hl : 1-Fintype.card ι*η ≤ μ.w (zeros _) := errors_zero_lb h₀ h₁ ι
  have h : (Fintype.card ι : ℝ)*η < 1 := by
    have ht : 1 ≤ (2:ℝ)^Fintype.card ι := one_le_pow₀ (by norm_num)
    linarith [le_mul_of_one_le_left (show 0 ≤ (Fintype.card ι:ℝ)*η by positivity) ht]
  have hz : P (zeros ι) := by simp [P]
  have hp : 0 < μ.prob P := by
    have hw : μ.w (zeros _) ≤ μ.prob P := by
      rw [← μ.prob_point]
      exact μ.prob_mono fun e he => he.symm ▸ hz
    exact lt_of_lt_of_le (sub_pos.mpr h) (hl.trans hw)
  have hh : (Fintype.card (Cube ι) : ℝ) * (1 - (μ.condition P hp).w (zeros ι)) < 1/2 := by
    have hx : μ.w (zeros ι) ≤ (μ.condition P hp).w (zeros ι) := Law.cond_w hz
    simp only [Cube,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hd
  obtain ⟨L,π,hL,_,hplant,hnull⟩ := uniform_disjoint_parities (J := J)
    ho (μ.condition P hp) hh (fun _ h => Law.cond_pos (P := P) h)
  have hu := prior_from_channel _ π L (hplant ∅)
  obtain ⟨D,hD,hb,hg⟩ := majority_table h₀ h₁ he hp L hL π hh hu
  obtain ⟨T⟩ := Sampling.book (zeros _) hg hD hb
  refine ⟨⟨L,hL,π,T,hnull,fun S => ?_⟩⟩
  rw [← hplant]
  apply Close.bind
  apply Close.bind
  apply (μ.close_condition P hp).weaken
  simpa only [binaryLoss,P,not_le,μ] using errors_tail h₀ h₁ ι (Fintype.card ι/64)

end Juntas
