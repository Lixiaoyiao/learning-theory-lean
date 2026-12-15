import Juntas.IntersectionRisk
import Juntas.FreshColumns
import Juntas.BadFlats

/-! The exact finite L-th moment for ordered supports, followed by
the bound simultaneous over all affine subspace queries. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding
variable {K N L D : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype N] [LinearOrder N] [Nonempty N]
    [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
    {k s g t : ℕ} [Nonempty (Weight N k)]
    (H : Fin k → L → K)

def planted (H : Fin k → L → K) (A : N → D → K) (S : Weight N k) :=
  syndromeMatrix A (place (ordered S) H)

def perQuery (q n k g t s : ℕ) :=
  1/(q:ℝ)^g + overlapCost n k (t*k) s

omit [Fintype K] [Nonempty N] [Nonempty (Weight N k)] [DecidableEq L] in
theorem active_subset (S : Weight N k) : active (place (ordered S) H) ⊆ S.val := by
  intro n hn
  obtain ⟨a,rfl⟩ := (ordered S).surjective n
  cases a with
  | inl i => exact ordered_in S _
  | inr i => exact (mem_active.mp hn (other_place _ _ i)).elim

theorem query_step (hd : Distant H s) (hs : s ≤ k)
    (a : System K (L → D → K) g) (ha : Function.Surjective a.1)
    (U : Finset N) (hu : U.card ≤ t*k)
    (P : (N → D → K) → Prop) (hp : Exposed U P) :
    (Law.uniform (Weight N k)).mean (fun S => (Law.uniform _).prob
      (fun A => P A ∧ systemTest a (planted H A S))) ≤
    (Law.uniform _).prob P * perQuery (Fintype.card K) (Fintype.card N) k g t s := by
  let μ := Law.uniform (N → D → K)
  let ρ := Law.uniform (Weight N k)
  let r := 1/(Fintype.card K:ℝ)^g
  let bad (S : Weight N k) := s ≤ (S.val ∩ U).card
  have hh (S : Weight N k) :
      μ.prob (fun A => P A ∧ systemTest a (planted H A S)) ≤
        μ.prob P * (r + if bad S then 1 else 0) := by
    by_cases h : bad S
    · rw [if_pos h]
      refine (μ.prob_mono (fun _ ha => ha.1)).trans ?_
      exact le_mul_of_one_le_right (μ.prob_nonneg P) (le_add_of_nonneg_left (by unfold r; positivity))
    rw [if_neg h,add_zero]
    apply le_of_eq
    exact conditional_hit _ hp (hd.place_rows (ordered S))
      ((card_le_card (inter_subset_inter (active_subset H S) (Subset.refl _))).trans_lt (lt_of_not_ge h)) a ha
  refine (ρ.mean_mono hh).trans ?_
  rw [Law.mean_smul,Law.mean_add,Law.mean_const]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (μ.prob_nonneg _)
  refine le_trans (le_of_eq ?_) (overlap_probability U hu hs)
  apply congrArg ρ.mean
  funext x
  by_cases hx : bad x <;> simp [bad] at hx ⊢

theorem query_moment (hd : Distant H s) (hs : s ≤ k)
    (a : System K (L → D → K) g) (ha : Function.Surjective a.1) :
    (Law.uniform (N → D → K)).mean (fun A =>
      (Law.uniform (Weight N k)).prob (fun S => systemTest a (planted H A S)) ^ t) ≤
      perQuery (Fintype.card K) (Fintype.card N) k g t s ^ t := by
  have hh := high_moment (Law.uniform (N → D → K)) (Law.uniform (Weight N k))
    Subtype.val (fun A S => systemTest a (planted H A S)) (k := k) (m := t*k)
    (d := perQuery (Fintype.card K) (Fintype.card N) k g t s)
    (by unfold perQuery overlapCost; positivity)
    (fun S => (weight_card S).le)
    (fun S => syndrome_exposed _ (active_subset H S) (systemTest a))
    (query_step H hd hs a ha)
    t (U := ∅) (P := fun _ => True) (by simp) (fun _ _ _ => Iff.rfl)
  simpa [Law.prob] using hh

theorem query_concentration (hd : Distant H s) (hs : s ≤ k) :
    (Law.uniform (N → D → K)).prob (fun A => ¬ FlatBound K (Law.uniform (Weight N k))
      (planted H A) g (perQuery (Fintype.card K) (Fintype.card N) k g t s)) ≤
      flatRisk (Fintype.card K) (Fintype.card D * Fintype.card L) g t := by
  have hr : finrank K (L → D → K) = Fintype.card D * Fintype.card L := by
    rw [finrank_pi_fintype]
    simp [mul_comm]
  rw [← hr]
  exact simultaneous _ _ _ (by unfold perQuery overlapCost; positivity) (query_moment H hd hs)

end Juntas.Decoding
