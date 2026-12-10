import LeanPapers.LowRankCuts.BagComponents
import LeanPapers.LowRankCuts.ReadMarkers

/-! Combining the component event with the correlation argument of B.12. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)

noncomputable section

theorem option_marker_selection_mass {P : Type*} [Fintype P] (p : Law (Option P)) {q : ℝ}
    (hnone : p.mass none = 1-q) :
    p.expect (indicator (fun x => x.isSome = true)) = q := by
  have hm := p.sum_mass
  rw [Fintype.sum_option, hnone] at hm
  unfold Law.expect
  rw [Fintype.sum_option]
  simp only [indicator, Option.isSome_none, Bool.false_eq_true, if_false,
    Option.isSome_some, if_true, mul_zero, mul_one, zero_add]
  linarith

private theorem markerEventMass_law {Ω : Type*} [Fintype Ω] (p : Law Ω) (E : Ω → Prop) :
    markerEventMass p.mass E = p.expect (indicator E) := by
  unfold markerEventMass Law.expect
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : E x <;> simp only [indicator, h, if_true, if_false, mul_one, mul_zero]

/-- Correlation and component-size success hold on the same draw of the
independent marks. The component event is the one used to construct the
actual bag order. -/
theorem marked_bag_good_score_probability {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    (bag : I → Finset I) (p : Law P) (selected : P → Bool) {q : ℝ} (hq : 0 ≤ q)
    (hmean : p.expect (indicator (fun x => selected x = true)) = q)
    (d : ℕ) (hdeg : ∀ u, Fintype.card {v // bagIntersects bag u v} ≤ d) (hsmall : 4*q*d ≤ 1/2)
    (K : ℕ) (hk : 0 < K) (score : (I → P) → ℝ) {B γ : ℝ} (hB : 0 < B) (hγ : 0 < γ)
    (hcap : ∀ z, score z ≤ B) (hscore : γ/2 ≤ (Law.pi (fun _ : I => p)).expect score)
    (hK : (Fintype.card I:ℝ)*q*dyadicMass K ≤ γ/(16*B)) :
    let μ := Law.pi (fun _ : I => p)
    5*γ/(16*B) ≤ μ.expect (indicator (fun z =>
      let sel := Finset.univ.filter (fun u => selected (z u) = true)
      (∀ b : BagComponent bag sel, (bagComponentCenters bag sel b).card ≤ K) ∧ γ/8 ≤ score z)) := by
  let μ := Law.pi (fun _ : I => p)
  let good (z : I → P) :=
    let sel := Finset.univ.filter (fun u => selected (z u) = true)
    ∀ b : BagComponent bag sel, (bagComponentCenters bag sel b).card ≤ K
  have hbad : markerEventMass μ.mass (fun z => ¬good z) ≤ γ/(16*B) := by
    rw [markerEventMass_law]
    have he : (fun z => ¬good z) = (fun z =>
        let sel := Finset.univ.filter (fun u => selected (z u) = true)
        ∃ b : BagComponent bag sel, K < (bagComponentCenters bag sel b).card) := by
      funext z
      apply propext
      simp only [good, not_forall, not_le]
    rw [he]
    exact (bagComponent_cap_failure bag p selected hq hmean d hdeg hsmall K hk).trans hK
  change 5*γ/(16*B) ≤ μ.expect (indicator (fun z => good z ∧ γ/8 ≤ score z))
  exact (marker_good_positive_mass μ.mass score good μ.mass_nonneg μ.sum_mass hB hγ hcap hscore hbad).trans_eq
    (markerEventMass_law μ _)

/-- The auxiliary complex marks are projected away. The distribution
in the conclusion draws independent centers and tests their chosen order. -/
theorem sampled_bag_good_order_probability {n : ℕ} {P : Type*} [Fintype P]
    (bag : Fin n → Finset (Fin n)) (p : Law P) (selected : P → Bool) {q : ℝ} (hq : 0 ≤ q)
    (hmean : p.expect (indicator (fun x => selected x = true)) = q)
    (d : ℕ) (hdeg : ∀ u, Fintype.card {v // bagIntersects bag u v} ≤ d) (hsmall : 4*q*d ≤ 1/2)
    (K : ℕ) (hk : 0 < K) (score : (Fin n → P) → ℝ) {B γ : ℝ} (hB : 0 < B) (hγ : 0 < γ)
    (hcap : ∀ z, score z ≤ B) (hscore : γ/2 ≤ (Law.pi (fun _ : Fin n => p)).expect score)
    (hK : (n:ℝ)*q*dyadicMass K ≤ γ/(16*B))
    (orderOf : Finset (Fin n) → Equiv.Perm (Fin n)) (goodOrder : Equiv.Perm (Fin n) → Prop)
    (hgood : ∀ z : Fin n → P,
      let sel := Finset.univ.filter (fun u => selected (z u) = true)
      (∀ b : BagComponent bag sel, (bagComponentCenters bag sel b).card ≤ K) →
      γ/8 ≤ score z → goodOrder (orderOf sel).symm) :
    let centers := Law.pi (fun _ : Fin n => p.map selected)
    5*γ/(16*B) ≤ centers.expect (indicator (fun draw : Fin n → Bool =>
      goodOrder (orderOf (Finset.univ.filter (fun u => draw u = true))).symm)) := by
  dsimp only
  rw [← Law.map_pi (fun _ : Fin n => p) (fun _ a => selected a), Law.expect_map]
  refine (marked_bag_good_score_probability bag p selected hq hmean d hdeg hsmall K hk score hB hγ
    hcap hscore (by simpa only [Fintype.card_fin] using hK)).trans ?_
  apply Law.expect_mono
  intro z
  let sel := Finset.univ.filter (fun u => selected (z u) = true)
  change indicator (fun _ : Unit => (∀ b : BagComponent bag sel,
    (bagComponentCenters bag sel b).card ≤ K) ∧ γ/8 ≤ score z) () ≤
      indicator (fun _ : Unit => goodOrder (orderOf sel).symm) ()
  unfold indicator
  split
  · rename_i h
    rw [if_pos (hgood z h.1 h.2)]
  · split <;> norm_num

end
end LeanPapers.LowRankCuts
