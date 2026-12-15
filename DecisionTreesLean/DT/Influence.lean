import DT.Sensitivity
import DT.Entropy

/-! Lemma 34. Influence is uniform flip probability. We use the exact real
logarithm, with the zero-minority case included. -/
namespace DT
open Finset
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

def influence (f : Cube I → Bool) (i : I) : ℝ :=
  ((boundary f i).card : ℝ) / Fintype.card (Cube I)

def minorityBit (f : Cube I → Bool) : Bool :=
  if (side f false).card ≤ (side f true).card then false else true

def minority (f : Cube I → Bool) : ℝ :=
  ((side f (minorityBit f)).card : ℝ) / Fintype.card (Cube I)

theorem minority_eq (f : Cube I → Bool) :
    minority f = ((min (side f false).card (side f true).card : ℕ) : ℝ) /
      Fintype.card (Cube I) := by
  unfold minority minorityBit
  split
  · rename_i h; rw [min_eq_left h]
  · rename_i h; rw [min_eq_right (le_of_not_ge h)]

def logTwo (r : ℝ) := Real.log r / Real.log 2

private theorem surprise_identity (t : Tree I Bool) (b : Bool) (x : Cube I)
    (hx : x ∈ side t.eval b) :
    ((t.path x).card : ℝ) * Real.log 2 =
      Info.surprise (side t.eval b) t.trace x + Real.log (Fintype.card (Cube I)) -
        Real.log (side t.eval b).card := by
  let s := side t.eval b
  have hf : Info.fibre s t.trace (t.trace x) = cell t (t.trace x) := by
    ext y
    constructor
    · intro hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    · intro hy
      have eq := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        ((t.same x y eq).1).trans (mem_filter.mp hx).2⟩,eq⟩
  have hm : Info.freq s t.trace x * (2:ℝ) ^ (t.path x).card = Fintype.card (Cube I) := by
    unfold Info.freq
    rw [hf,cell_eq]
    exact_mod_cast card_box (t.path x) x
  have hh := congrArg Real.log hm
  rw [Real.log_mul (Info.freq_pos s t.trace hx).ne' (by positivity),Real.log_pow] at hh
  unfold Info.surprise
  unfold s at hh
  linarith only [hh]

theorem depth_entropy (t : Tree I Bool) (b : Bool) {m : ℕ} (hs : t.leaves ≤ m) :
    (∑ x ∈ side t.eval b, ((t.path x).card : ℝ)) * Real.log 2 ≤
    ((side t.eval b).card : ℝ) *
      (Real.log m + Real.log (Fintype.card (Cube I)) - Real.log (side t.eval b).card) := by
  let a := side t.eval b
  have hle : (a.image t.trace).card ≤ m :=
    (card_le_card (image_subset_image (subset_univ _))).trans (t.trace_card.trans hs)
  have h := Info.entropy_bound a t.trace (t.leaves_pos.trans_le hs) hle
  rw [sum_mul]
  rw [sum_congr rfl (fun x hx => surprise_identity t b x hx)]
  rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold Info.entropy at h
  unfold a at h
  linarith only [h]

theorem influence_bound (t : Tree I Bool) {m : ℕ} (hs : t.leaves ≤ m) :
    (∑ i, influence t.eval i) ≤
    2 * minority t.eval * logTwo (m / minority t.eval) := by
  let N := (Fintype.card (Cube I) : ℝ)
  let b := minorityBit t.eval
  let P := ((side t.eval b).card : ℝ)
  let Y := (∑ i, ((boundary t.eval i).card : ℝ))
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (t.leaves_pos.trans_le hs)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have rel : Y ≤ 2 * ∑ x ∈ side t.eval b, ((t.path x).card : ℝ) := by
    unfold Y
    exact_mod_cast sensitivity_bound t b
  have dep := depth_entropy t b hs
  have hp : 0 ≤ P := Nat.cast_nonneg _
  have key : Y * Real.log 2 ≤ 2 * P * Real.log (m / (P/N)) := by
    have hc := (mul_le_mul_of_nonneg_right rel h2.le)
    change _ ≤ P * (Real.log m + Real.log N - Real.log P) at dep
    rcases hp.eq_or_lt with h|h
    · rw [← h] at dep ⊢
      linarith only [hc,dep]
    · rw [Real.log_div hm.ne' (div_pos h hn).ne', Real.log_div h.ne' hn.ne']
      linarith only [hc,dep]
  unfold influence
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv]
  change Y/N ≤ 2*(P/N)* (Real.log (m/(P/N))/Real.log 2)
  field_simp
  rw [div_div_eq_mul_div,mul_comm (m:ℝ) N] at key
  exact key

def restrict (f : Cube I → Bool) (s : Finset I) (a : Cube I) : Cube I → Bool :=
  fun x => f (fun i => if i ∈ s then a i else x i)

/-- For every restriction, relative to the original size bound s. -/
theorem lemma34 {f : Cube I → Bool} {s : ℕ} (t : Tree I Bool)
    (size : t.leaves ≤ s) (realizes : ∀ x, t.eval x = f x)
    (fixed : Finset I) (bits : Cube I) :
    let g := restrict f fixed bits
    (∑ i, influence g i) ≤ 2 * minority g * logTwo (s / minority g) := by
  have eq : restrict f fixed bits = (t.pin fixed bits).eval := by
    funext x
    rw [Tree.pin_eval,realizes]
    rfl
  dsimp only
  rw [eq]
  exact influence_bound _ ((t.pin_size fixed bits).trans size)

end
end DT
