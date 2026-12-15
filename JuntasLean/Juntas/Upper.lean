import Juntas.Interpolation
import Juntas.LowProbes
import Juntas.Eliminate
import Juntas.Search

/-! Theorem 10, a uniform learner with the finite sample counts of
Appendix A. No block, length, sign pattern or support is supplied. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F G : Family ι}
    {r a d m l : ℕ}

def fitMatrix (d : ℕ) (G : Family ι) (xs : Fin l → Cube ι) (j : Fin l) : Coeff ι d :=
  if retain G (xs j) then features d (blank (positions G) (xs j)) else zeros _

def fitRhs (G : Family ι) (xs : Fin l → Cube ι) (y : Fin l → Bool) (j : Fin l) :=
  if retain G (xs j) then y j else false

theorem matches_iff (c : Coeff ι d) (xs : Fin l → Cube ι) (y : Fin l → Bool) :
    Matches G c xs y ↔ Solves (fitMatrix d G xs) (fitRhs G xs y) c := by
  constructor
  · intro h j
    unfold fitMatrix fitRhs
    split
    · rename_i hj
      rw [parity_symm]
      exact h j hj
    exact parity_zero _
  intro h j hj
  have he := h j
  rw [fitMatrix,fitRhs,if_pos hj,if_pos hj,parity_symm] at he
  exact he

def learnLong (d : ℕ) (G : Family ι) (xs : Fin l → Cube ι) (y : Fin l → Bool) :=
  decodeBlocks d (fitted G (solveBinary (fitMatrix d G xs) (fitRhs G xs y)))

theorem learnLong_correct (h : Valid F) (hg : G ⊆ F) (ho : F.card % 2 = 1)
    (hd : (F \ G).card ≤ d) (xs : Fin l → Cube ι) (hn : ¬ BadFit F G d xs) :
    learnLong d G xs (threshold F ∘ xs) = F \ G := by
  obtain ⟨c,hc⟩ := consistent_exists h hg ho hd xs
  have hh := solveBinary_correct ((matches_iff _ _ _).mp hc)
  have he := (matches_iff _ _ _).mpr hh
  have ht : fitted G (solveBinary (fitMatrix d G xs) (fitRhs G xs (threshold F ∘ xs))) =
      threshold (F \ G) := by_contradiction (fun h' => hn ⟨_,h',he⟩)
  rw [learnLong,ht]
  exact decodeBlocks_exact (h.sub sdiff_subset) hd

def learnBlocks (r a : ℕ) (xs : Fin m → Cube ι) (ys : Fin m → Bool)
    (zs : Fin l → Cube ι) (bs : Fin l → Bool) :=
  let G := findShort r (r/a) xs ys
  G ∪ learnLong (a-1) G zs bs

def probeBudget (r L : ℕ) : ℝ := 36 * r * log (12*L)

theorem blocks_exact (h : Valid F) (ho : F.card % 2 = 1) (hr : (positions F).card ≤ r)
    (ha : 1 ≤ a) (hm : 0 < m)
    (hb : probeBudget r (probes ι (r/a)).card ≤ m)
    (hl : fitBudget r (a-1) (dimPoly (Fintype.card ι) (a-1)) ≤ l) :
    2/3 ≤ mass (fun z : (Fin m → Cube ι) × (Fin l → Cube ι) =>
      learnBlocks r a z.1 (threshold F ∘ z.1) z.2 (threshold F ∘ z.2) = F) := by
  let G := shortBlocks F (r/a)
  have hg : G ⊆ F := filter_subset _ _
  have hd : (F \ G).card ≤ a-1 := residual_count h hr ha
  have hs := findShort_error h ho hr hm hb
  have he := bad_fit_le h hg ((card_le_card hg).trans (h.count.trans hr)) ho hd hl
  let P (x : Fin m → Cube ι) := findShort r (r/a) x (threshold F ∘ x) ≠ G
  let Q := BadFit (m := l) F G (a-1)
  let μ := Law.uniform ((Fin m → Cube ι) × (Fin l → Cube ι))
  have h₁ : μ.prob (fun z => P z.1) ≤ 1/6 := by
    rw [Law.prob_uniform,mass_fst]
    exact hs
  have h₂ : μ.prob (fun z => Q z.2) ≤ 1/6 := by
    rw [Law.prob_uniform,mass,avg_prod]
    change avg (fun _ : Fin m → Cube ι => mass Q) ≤ _
    rw [avg_const]
    exact he
  rw [← Law.prob_uniform]
  refine le_trans (show (2:ℝ)/3 ≤ 1-(1/6+1/6) by norm_num) (μ.prob_bad_union h₁ h₂ ?_)
  intro z hx hz
  have hx' := not_ne_iff.mp (show ¬ findShort r (r/a) z.1 (threshold F ∘ z.1) ≠ G from hx)
  unfold learnBlocks
  rw [hx']
  dsimp only
  rw [learnLong_correct h hg ho hd _ hz,union_sdiff_of_subset hg]

end Juntas
