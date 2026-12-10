import A4CHNamedBayesProduct
import A4CHFiniteCutOrder
import A4CHCutApproximation
import Mathlib.Analysis.SpecificLimits.Basic

/-! A rational mesh lifts an actual rectangle law to the finite Bayes
product expectation on arbitrary named probability cuts. -/

open A4BooleanReal Lattice Filter
open scoped Topology
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B P : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype P]

/-- The rectangle law is used only as a product upper bound for rational
upper bounds on the actual marginal masses, locally in the Boolean algebra. -/
def NamedRectangleUpperLaw (Γ : B) (r : ℕ)
    (single : P → bSet B) (joint : (Fin r → P) → bSet B) : Prop :=
  ∀ Δ ≤ Γ, ∀ a : P → ℚ, (∀ p, 0 ≤ a p) →
    (∀ p, Δ ≤ single p ⊆ᴮ checkedCut (a p)) →
    ∀ t, Δ ≤ joint t ⊆ᴮ checkedCut (∏ i, a (t i))

private theorem checkedCut_le_of_le {Γ : B} {a b : ℚ} (h : a ≤ b) :
    Γ ≤ (checkedCut (B := B) a) ⊆ᴮ checkedCut b := by
  rw [checkedCut_subset_checked, if_pos h]
  exact le_top

private theorem rationalProductSum (r : ℕ) (w a : P → ℚ) :
    (∑ t : Fin r → P, (∏ i, w (t i)) * (∏ i, a (t i))) = (∑ p, w p * a p)^r := by
  calc
    _ = ∑ t : Fin r → P, ∏ i, w (t i) * a (t i) :=
      Finset.sum_congr rfl (fun _ _ => (Finset.prod_mul_distrib).symm)
    _ = ∏ _ : Fin r, ∑ p, w p * a p :=
      (Fintype.prod_sum (fun (_ : Fin r) (p : P) => w p * a p)).symm
    _ = _ := by simp

set_option maxHeartbeats 1700000 in
/-- On every local rational mesh branch, tensor the actual rectangle
probabilities and factor the prior-weighted ground coefficient sum.
The only slack comes from upper rounding of the base pattern masses. -/
theorem namedRectangleUpperLaw_product_cap_slack {Γ : B} (r m : ℕ) (hm : 0 < m)
    (single : P → bSet B) (joint : (Fin r → P) → bSet B) (hRect : NamedRectangleUpperLaw Γ r single joint)
    (hType : ∀ p, Γ ≤ single p ∈ᴮ roundedCutCarrier B)
    (hLo : ∀ p, Γ ≤ checkedCut 0 ⊆ᴮ single p)
    (hHi : ∀ p, Γ ≤ single p ⊆ᴮ checkedCut 1)
    (w : P → ℚ) (hw : ∀ p, 0 ≤ w p) {c : ℚ}
    (hSingle : Γ ≤ finiteWeightedCut w single ⊆ᴮ checkedCut c) :
    Γ ≤ finiteWeightedCut (fun t => ∏ i, w (t i)) joint ⊆ᴮ
      checkedCut ((c + (∑ p, w p)/(m:ℚ))^r) := by
  refine (le_inf le_rfl (finite_cutMesh_cover m hm single hType hLo hHi)).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro j
  let Δ := Γ ⊓ ⨅ p, cutMeshCell m (j p).val (single p)
  let low (p : P) := cutMeshValue m (j p).val
  let up (p : P) := cutMeshValue m ((j p).val+1)
  have hLocal (p : P) : Δ ≤ cutMeshCell m (j p).val (single p) := inf_le_right.trans (iInf_le _ p)
  have hUpper (p : P) : Δ ≤ single p ⊆ᴮ checkedCut (up p) := (hLocal p).trans inf_le_right
  have hLower (p : P) : Δ ≤ checkedCut (low p) ⊆ᴮ single p := (hLocal p).trans inf_le_left
  have hlu : (∑ p, w p * low p) ≤ c ∨ Δ = ⊥ := by
    apply or_iff_not_imp_left.mpr
    intro hn
    have h0 : Δ ≤ checkedCut (∑ p, w p * low p) ⊆ᴮ checkedCut c := by
      have hLow := finiteWeightedCut_mono w (fun p => checkedCut (low p)) single hLower
      have hEq : Δ ≤ finiteWeightedCut w (fun p => checkedCut (low p)) =ᴮ checkedCut (∑ p, w p * low p) :=
        le_top.trans (finiteWeightedCut_checked w low hw)
      have hLow' : Δ ≤ checkedCut (∑ p, w p * low p) ⊆ᴮ finiteWeightedCut w single :=
        bSet.bv_rw'' hEq hLow bSet.B_ext_subset_left
      exact bSet.subset_trans' hLow' (inf_le_left.trans hSingle)
    rw [checkedCut_subset_checked,if_neg hn] at h0
    exact le_bot_iff.mp h0
  rcases hlu with hLow | hBot
  · have hUp0 (p : P) : 0 ≤ up p := by unfold up cutMeshValue; positivity
    have hUpEq (p : P) : up p = low p + 1/(m:ℚ) := cutMeshValue_succ m (j p).val
    have hUp : (∑ p, w p * up p) ≤ c + (∑ p, w p)/(m:ℚ) := by
      simp_rw [hUpEq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← div_eq_mul_one_div]
      exact add_le_add hLow le_rfl
    have hg (t : Fin r → P) : Δ ≤ joint t ⊆ᴮ checkedCut (∏ i, up (t i)) :=
      hRect Δ inf_le_left up hUp0 hUpper t
    let w' (t : Fin r → P) := ∏ i, w (t i)
    let a' (t : Fin r → P) := ∏ i, up (t i)
    have hNumeric : (∑ t, w' t * a' t) ≤ (c + (∑ p, w p)/(m:ℚ))^r := by
      rw [show (∑ t, w' t * a' t) = (∑ p, w p * up p)^r from rationalProductSum r w up]
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun p _ => mul_nonneg (hw p) (hUp0 p))) hUp _
    have hM := finiteWeightedCut_mono w' joint (fun t => checkedCut (a' t)) hg
    have he : Δ ≤ finiteWeightedCut w' (fun t => checkedCut (a' t)) =ᴮ checkedCut (∑ t, w' t * a' t) :=
      le_top.trans (finiteWeightedCut_checked w' a' (fun t => Finset.prod_nonneg (fun i _ => hw (t i))))
    have hM' : Δ ≤ finiteWeightedCut w' joint ⊆ᴮ checkedCut (∑ t, w' t * a' t) :=
      bSet.bv_rw'' he hM bSet.B_ext_subset_right
    exact bSet.subset_trans' hM' (checkedCut_le_of_le hNumeric)
  · rw [show Γ ⊓ ⨅ i, cutMeshCell m (j i).val (single i) = (⊥ : B) from hBot]
    exact bot_le

#print axioms namedRectangleUpperLaw_product_cap_slack

set_option maxHeartbeats 1400000 in
/-- The exact product cap follows by roundedness of the actual named
product expectation, taking the rational meshes arbitrarily fine. -/
theorem namedRectangleUpperLaw_product_cap {Γ : B} (r : ℕ)
    (single : P → bSet B) (joint : (Fin r → P) → bSet B) (hRect : NamedRectangleUpperLaw Γ r single joint)
    (hType : ∀ p, Γ ≤ single p ∈ᴮ roundedCutCarrier B)
    (hLo : ∀ p, Γ ≤ checkedCut 0 ⊆ᴮ single p)
    (hHi : ∀ p, Γ ≤ single p ⊆ᴮ checkedCut 1)
    (hJoint : ∀ t, Γ ≤ joint t ∈ᴮ roundedCutCarrier B)
    (w : P → ℚ) (hw : ∀ p, 0 ≤ w p) {c : ℚ}
    (hSingle : Γ ≤ finiteWeightedCut w single ⊆ᴮ checkedCut c) :
    Γ ≤ finiteWeightedCut (fun t => ∏ i, w (t i)) joint ⊆ᴮ checkedCut (c^r) := by
  let X := finiteWeightedCut (fun t => ∏ i, w (t i)) joint
  have hX : Γ ≤ X ∈ᴮ roundedCutCarrier B := finiteWeightedCut_typed _ _ hJoint
  have hVal := hX.trans_eq (roundedCutCarrier_mem X)
  apply cutSubset_of_checked (C := X) (hVal.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))
  intro q
  rw [checkedCut_mem]
  by_cases hq : q < c^r
  · rw [if_pos hq]
    exact le_top
  · rw [if_neg hq]
    have hRound : Γ ⊓ (rationalTag q ∈ᴮ X) ≤ ⨆ b : {b : ℚ // q < b}, rationalTag b.val ∈ᴮ X :=
      deduction.mpr (hVal.trans (inf_le_right.trans (iInf_le _ q)))
    refine (le_inf inf_le_left hRound).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro b
    have hb : c^r < b.val := (le_of_not_gt hq).trans_lt b.property
    have ht : Tendsto (fun m : ℕ => ((c:ℝ) + ((∑ p, w p : ℚ):ℝ)/(m:ℝ))^r)
        atTop (𝓝 ((c:ℝ)^r)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat ((∑ p, w p : ℚ):ℝ))).pow r
    have he := ht.eventually (gt_mem_nhds (show (c:ℝ)^r < (b.val:ℝ) by exact_mod_cast hb))
    obtain ⟨m,hb',hm⟩ := (he.and (eventually_gt_atTop (0:ℕ))).exists
    have hh : (c + (∑ p, w p)/(m:ℚ))^r < b.val := by exact_mod_cast hb'
    have hg := namedRectangleUpperLaw_product_cap_slack r m hm single joint hRect hType hLo hHi w hw hSingle
    have h := bSet.mem_of_mem_subset (inf_le_left.trans hg)
      (inf_le_right : Γ ⊓ (rationalTag b.val ∈ᴮ X) ≤ rationalTag b.val ∈ᴮ X)
    rw [checkedCut_mem, if_neg (not_lt_of_gt hh)] at h
    exact h

#print axioms namedRectangleUpperLaw_product_cap

end A4CH
