import LeanPapers.DirectSums.Risk.PAC

/-! Distribution-free minimax consequences of coordinatewise learning. -/

open scoped BigOperators
open Set

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*}

def conceptPower (H : Set (X → Y)) (r : ℕ) : Set ((Fin r → X) → Fin r → Y) :=
  {f | ∃ h : Fin r → X → Y, (∀ i, h i ∈ H) ∧ f = fun x i => h i (x i)}

theorem conceptPower_nonempty {H : Set (X → Y)} (hH : H.Nonempty) (r : ℕ) :
    (conceptPower H r).Nonempty := by
  obtain ⟨h, hh⟩ := hH
  exact ⟨fun x i => h (x i), fun _ => h, fun _ => hh, rfl⟩

theorem conceptPower_identifiable (H : Set (X → Y)) (r : ℕ)
    (hid : ∀ {f g : X → Y}, f ∈ H → g ∈ H → ∀ x, f x = g x → f = g)
    {f g : (Fin r → X) → Fin r → Y} (hf : f ∈ conceptPower H r) (hg : g ∈ conceptPower H r)
    (x : Fin r → X) (hx : f x = g x) : f = g := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  funext z i
  exact congrFun (hid (ha i) (hb i) (x i) (congrFun hx i)) (z i)

variable [Fintype X] [Fintype Y]

private def attainable (H : Set (X → Y)) (n : ℕ) : Set ℝ :=
  {v | ∃ A : Learner X Y n, ∀ (p : Law X) (h : X → Y), h ∈ H → realizableLoss p h A ≤ v}

private theorem attainable_one [Nonempty Y] (H : Set (X → Y)) (n : ℕ) : 1 ∈ attainable H n := by
  refine ⟨fun _ _ => Classical.choice ‹Nonempty Y›, ?_⟩
  intro p h _
  rw [realizableLoss_eq]
  exact (Law.pi (fun _ : Fin n => p)).expect_le_one _ fun _ => p.expect_le_one _ fun _ => error_le_one _ _

private theorem attainable_bddBelow [Nonempty X] {H : Set (X → Y)} (hH : H.Nonempty) (n : ℕ) :
    BddBelow (attainable H n) := by
  obtain ⟨h, hh⟩ := hH
  let p := Law.point (Classical.choice ‹Nonempty X›)
  refine ⟨0, ?_⟩
  rintro v ⟨A, hA⟩
  refine le_trans ?_ (hA p h hh)
  rw [realizableLoss_eq]
  exact (Law.pi (fun _ : Fin n => p)).expect_nonneg _ fun _ =>
    p.expect_nonneg _ fun _ => error_nonneg _ _

/-- Distribution-free realizable direct-sum upper bound in the finite discrete model. -/
theorem distributionFreeRealizableRisk_power_upper [Nonempty X] [Nonempty Y]
    (H : Set (X → Y)) (hH : H.Nonempty) (n r : ℕ) :
    distributionFreeRealizableRisk (conceptPower H r) n ≤
      min 1 ((r : ℝ) * distributionFreeRealizableRisk H n) := by
  let w := distributionFreeRealizableRisk H n
  let v := distributionFreeRealizableRisk (conceptPower H r) n
  have hv : ∀ a ∈ attainable (conceptPower H r) n, v ≤ a :=
    fun _ ha => csInf_le (attainable_bddBelow (conceptPower_nonempty hH r) n) ha
  apply le_min (hv 1 (attainable_one _ _))
  by_contra! hstrict
  have hr : 0 < (r : ℝ) + 1 := by positivity
  let δ := (v - (r : ℝ) * w) / ((r : ℝ) + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hstrict) hr
  have ht : sInf (attainable H n) < w + δ := by change w < w + δ; linarith
  obtain ⟨a, ⟨A, hA⟩, ha⟩ := exists_lt_of_csInf_lt ⟨1, attainable_one H n⟩ ht
  have hpower : (r : ℝ) * a ∈ attainable (conceptPower H r) n := by
    refine ⟨coordinateLearner (fun _ : Fin r => A), ?_⟩
    rintro q _ ⟨h, hh, rfl⟩
    refine (coordinateLearner_realizableLoss_le q h _).trans ?_
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
        (f := fun i => realizableLoss (marginal q i) (h i) A) (g := fun _ => a)
        (fun i _ => hA (marginal q i) (h i) (hh i)))
  have hmul := mul_le_mul_of_nonneg_left ha.le (show 0 ≤ (r : ℝ) by positivity)
  have heq : δ * ((r : ℝ) + 1) = v - (r : ℝ) * w := div_mul_cancel₀ _ (ne_of_gt hr)
  have hle := hv _ hpower
  nlinarith

/-- The whole repeated class admits exact prediction after one observed row. -/
theorem distributionFreeRealizableRisk_identifiable_power [Nonempty X] [Nonempty Y]
    (H : Set (X → Y)) (hH : H.Nonempty) (n r : ℕ)
    (hid : ∀ {f g : X → Y}, f ∈ H → g ∈ H → ∀ x, f x = g x → f = g) :
    distributionFreeRealizableRisk (conceptPower H r) (n + 1) = 0 :=
  distributionFreeRealizableRisk_eq_zero_of_identifiable _ (conceptPower_nonempty hH r) n
    (conceptPower_identifiable H r hid)

end LeanPapers.DirectSums.Risk
