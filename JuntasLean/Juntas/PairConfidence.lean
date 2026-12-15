import Juntas.Pairs
import Juntas.Batch

/-! Success with slack for the dependent observations. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} {m r : ℕ}

abbrev Pair (ι : Type) := Cube ι × Cube ι
def tableCount (r : ℕ) := draws r + draws r
def pairCount (r m : ℕ) := m + tableCount r

theorem uncovered_twice (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (S : Finset ι) (hr : S.card ≤ r) :
    ((pairLaw ρ h₀ h₁ ι).iid (tableCount r)).prob
      (fun xs => ¬ Covers (fun k => (xs k).1) S) ≤ 1/16 := by
  let μ := pairLaw ρ h₀ h₁ ι
  let P := fun y : Fin (draws r) → Pair ι => ¬ Covers (fun k => (y k).1) S
  let ν := μ.iid (draws r)
  have h : ν.prob P ≤ 1/4 := pair_uncovered h₀ h₁ _ hr
  rw [tableCount,Law.iid_append,Law.prob_map]
  refine le_trans (b := (ν.prodLaw ν).prob (fun z => P z.1 ∧ P z.2))
    (Law.prob_mono _ ?_) ?_
  · rintro ⟨x,y⟩ hn
    constructor
    · intro hx
      apply hn
      intro z
      obtain ⟨k,hk⟩ := hx z
      exact ⟨Fin.castAdd (draws r) k,by simpa using hk⟩
    · intro hy
      apply hn
      intro z
      obtain ⟨k,hk⟩ := hy z
      exact ⟨Fin.natAdd (draws r) k,by simpa only [Fin.append_right] using hk⟩
  have he : (ν.prodLaw ν).prob (fun z => P z.1 ∧ P z.2) = ν.prob P * ν.prob P := by
    rw [Law.prob,Law.mean_prodLaw,Law.prob,← Law.mean_mul]
    apply congrArg ν.mean
    funext x
    by_cases hx : P x
    · simp only [hx,true_and,if_true,one_mul]
      apply congrArg ν.mean
      funext y
      by_cases hy : P y <;> simp [hy]
    simp [hx]
  rw [he]
  nlinarith [ν.prob_nonneg P]

def learnPairTape (ρ : ℝ) (r m : ℕ) (z : Fin (pairCount r m) → Pair ι)
    (y : Fin (pairCount r m) → Bool × Bool) : Cube ι → Bool :=
  lookup (fun i : Fin (tableCount r) => (z (Fin.natAdd m i)).1)
    (fun i => (y (Fin.natAdd m i)).1)
    (estimatedSupport ρ r (z ∘ Fin.castAdd (tableCount r)) (y ∘ Fin.castAdd (tableCount r)))

theorem iid_pairs_strong (h₀ : 0 < ρ) (h₁ : ρ < 1) {f : Cube ι → Bool}
    (hf : IsJunta f r) (hm : 0 < m)
    (hm' : 1728 * (Fintype.card ι : ℝ) ≤ m * (pairGap ρ r)^2) :
    5/6 ≤ ((pairLaw ρ h₀.le h₁.le ι).iid (pairCount r m)).prob
      (fun z => learnPairTape ρ r m z (pairLabels f z) = f) := by
  let μ := pairLaw ρ h₀.le h₁.le ι
  have ha := (support_error h₀ h₁ hf hm).trans (pair_sample_bound _ _ hm')
  obtain ⟨S,hS,hdep⟩ := hf
  have hb := uncovered_twice h₀.le h₁.le (actualSupport f)
    ((card_le_card (actualSupport_min hdep)).trans hS)
  let P := fun x : Fin m → Pair ι => estimatedSupport ρ r x (pairLabels f x) ≠ actualSupport f
  let Q := fun y : Fin (tableCount r) → Pair ι => ¬ Covers (fun k => (y k).1) (actualSupport f)
  have hp : ((μ.iid m).prodLaw (μ.iid (tableCount r))).prob (fun z => P z.1) ≤ 1/12 := by
    rw [Law.prob_fst]
    exact ha
  have hq : ((μ.iid m).prodLaw (μ.iid (tableCount r))).prob (fun z => Q z.2) ≤ 1/16 := by
    rw [Law.prob_snd]
    exact hb
  unfold pairCount
  rw [Law.iid_append,Law.prob_map]
  refine le_trans (show (5:ℝ)/6 ≤ 1-(1/12+1/16) by norm_num) (Law.prob_bad_union _ hp hq ?_)
  rintro ⟨x,y⟩ hx hy
  have he : estimatedSupport ρ r x (pairLabels f x) = actualSupport f := not_not.mp hx
  have hx' : Fin.append x y ∘ Fin.castAdd (tableCount r) = x := by funext i; simp
  have hl : pairLabels f (Fin.append x y) ∘ Fin.castAdd (tableCount r) = pairLabels f x := by
    funext i; simp [pairLabels]
  unfold learnPairTape
  dsimp only
  erw [hx',hl,he]
  simp only [pairLabels,Fin.append_right]
  apply lookup_eq (fun _ => rfl) (depends_actualSupport f) (Subset.refl _) (not_not.mp hy)
  rintro ⟨i,j,hij,hm⟩
  exact hij (depends_actualSupport f _ _ hm)

end Juntas
