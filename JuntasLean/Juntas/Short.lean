import Juntas.BlockTests

/-! The exact pivotal coefficient, support of all coefficients and the
deterministic minimal-hit rule of Theorem 10. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Family ι}
    {B S : Finset ι} {i j : ι}

def score (f : Cube ι → Bool) (S : Finset ι) (x : Cube ι) : ℝ :=
  signBit (f x) * signBit (vote S x)

theorem score_mean (f : Cube ι → Bool) (S : Finset ι) :
    avg (score f S) = hat (signBit ∘ f) (mask S) := by
  apply congrArg avg
  funext x
  rw [score,vote,parity_sign]; rfl

theorem coeff_whole {f : Cube ι → Bool}
    (ht : Together f i j) (hi : i ∈ S) (hj : j ∉ S) : avg (score f S) = 0 := by
  let e := ((shift_involutive (unitBit j)).toPerm).trans (shift_involutive (unitBit i)).toPerm
  have h : avg (score f S) = avg (fun x => -1 * score f S x) := by
    apply avg_equiv e
    intro x
    change score f S x = -1 * score f S (flipBit i (flipBit j x))
    rw [score,score,ht,vote_flip hi,vote_unchanged hj]
    cases vote S x <;> cases f x <;> norm_num [signBit]
  rw [avg_mul] at h
  linarith

theorem coeff_contains (h : Valid F) (hs : S.Nonempty)
    (hc : avg (score (threshold F) S) ≠ 0) : ∃ B ∈ F, B ⊆ S := by
  obtain ⟨i,hi⟩ := hs
  have hp : i ∈ positions F := by
    rw [score_mean] at hc
    exact hat_supported (threshold_depends _) hc (by simpa using hi)
  obtain ⟨B,hB,hi'⟩ := mem_positions.mp hp
  refine ⟨B,hB,fun j hj => ?_⟩
  exact by_contradiction fun hn => hc (coeff_whole (same_block h hB hi' hj) hi hn)

private theorem pivot_sum (j k : ℕ) (b : Bool) :
    signBit (decide (2*j+1 < 2*(k+if b then 1 else 0))) * signBit b +
    signBit (decide (2*j+1 < 2*(k+if !b then 1 else 0))) * signBit (!b) =
    2 * (if k = j then 1 else 0 : ℝ) := by
  rcases lt_trichotomy k j with h|h|h
  · have hl : ¬ 2*j+1 < 2*k := by omega
    have hl' : ¬ 2*j+1 < 2*(k+1) := by omega
    cases b <;> norm_num [signBit,hl,hl',h.ne]
  · subst k
    have hl : ¬ 2*j+1 < 2*j := by omega
    have hl' : 2*j+1 < 2*(j+1) := by omega
    cases b <;> norm_num [signBit,hl,hl']
  · have hl : 2*j+1 < 2*k := by omega
    have hl' : 2*j+1 < 2*(k+1) := by omega
    cases b <;> norm_num [signBit,hl,hl',h.ne']

theorem coeff_block (h : Valid F) (hB : B ∈ F) {a : ℕ} (ho : F.card = 2*a+1) :
    avg (score (threshold F) B) = fairCount (2*a) a := by
  obtain ⟨i,hi⟩ := h.1 B hB
  have he (x : Cube ι) : countVotes F x =
      countVotes (F.erase B) x + if vote B x then 1 else 0 := by
    simpa only [insert_erase hB] using count_insert (notMem_erase B F) x
  have hc : (F.erase B).card = 2*a := by rw [card_erase_of_mem hB,ho]; omega
  have hp := vote_probability (h.sub (erase_subset B F)) a
  rw [hc] at hp
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [double_flip_avg i,← hp,mass,← avg_mul]
  apply congrArg avg
  funext x
  simp only [score,threshold,he,count_flip (h.isolated hB hi),vote_flip hi,ho]
  rw [pivot_sum]
  by_cases ht : countVotes (F.erase B) x = a <;> simp [ht]

def shortBlocks (F : Family ι) (K : ℕ) := F.filter (fun B => B.card ≤ K)
def minimalHits (T : Family ι) := T.filter (fun B => ∀ A ∈ T, A ⊆ B → A = B)

omit [Fintype ι] [DecidableEq ι] in
theorem valid_antichain (h : Valid F) {A B : Finset ι} (ha : A ∈ F) (hb : B ∈ F)
    (hle : A ⊆ B) : A = B := by
  obtain ⟨i,hi⟩ := h.1 A ha
  exact h.2 _ ha _ hb i hi (hle hi)

theorem minimalHits_eq (h : Valid F) {K : ℕ} (T : Family ι)
    (hc : shortBlocks F K ⊆ T)
    (ht : ∀ A ∈ T, ∃ B ∈ shortBlocks F K, B ⊆ A) :
    minimalHits T = shortBlocks F K := by
  ext B
  rw [minimalHits,mem_filter]
  constructor
  · rintro ⟨hb,hm⟩
    obtain ⟨A,ha,hsub⟩ := ht B hb
    exact hm A (hc ha) hsub ▸ ha
  intro hb
  refine ⟨hc hb,fun A ha hsub => ?_⟩
  obtain ⟨C,hc',hs⟩ := ht A ha
  have he := valid_antichain h (mem_filter.mp hc').1 (mem_filter.mp hb).1 (hs.trans hsub)
  exact Subset.antisymm hsub (he ▸ hs)

end Juntas
