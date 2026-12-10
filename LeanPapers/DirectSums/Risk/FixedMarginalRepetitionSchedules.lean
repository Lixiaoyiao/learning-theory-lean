import LeanPapers.DirectSums.Risk.FixedMarginalCofullSeparation
import LeanPapers.DirectSums.Risk.StandardCircleIteratedSeparation
import LeanPapers.DirectSums.Risk.NamedOrdinalTagSeparation
import Mathlib.Algebra.Order.Floor.Semiring

/-! Explicit exponential and inverse-mass repetition schedules for
Theorems A.1, A.4 and A.5. -/

open Filter
open scoped Topology

noncomputable section

namespace LeanPapers.DirectSums.Risk

private theorem inverseMassCount_bounds {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) :
    0 < ⌊p⁻¹⌋₊ ∧ (1/2 : ℝ) ≤ (⌊p⁻¹⌋₊ : ℝ)*p ∧ (⌊p⁻¹⌋₊ : ℝ)*p ≤ 1 := by
  have hfloor := Nat.floor_le (inv_nonneg.mpr hp.le)
  have hnext := Nat.lt_floor_add_one (p⁻¹)
  have hscaled := mul_lt_mul_of_pos_right hnext hp
  rw [inv_mul_cancel₀ hp.ne'] at hscaled
  have hhalf : (1/2 : ℝ) ≤ (⌊p⁻¹⌋₊ : ℝ)*p := by nlinarith
  have hpos : 0 < ⌊p⁻¹⌋₊ := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at hhalf
    norm_num at hhalf
  exact ⟨hpos,hhalf,(mul_le_mul_of_nonneg_right hfloor hp.le).trans_eq (inv_mul_cancel₀ hp.ne')⟩

private theorem inverseMassCount_mul_le {p v : ℝ} (hp : 0 < p) (hv : 0 ≤ v) :
    (⌊p⁻¹⌋₊ : ℝ)*v ≤ v/p := by
  rw [div_eq_mul_inv, mul_comm v]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hp.le)) hv

namespace CofullMarker

private theorem markedRisk_exponential_ratio_zero (single : ℕ → ℝ) (productRisk : ℕ → ℕ → ℝ)
    (hSingle : ∀ n, single (n+1) = (1/2)^(n+1)*(1/2))
    (hProduct : ∀ r n, 0 ≤ productRisk (r+1) (n+1) ∧ productRisk (r+1) (n+1) ≤ (1/2)^(n+1)) :
    Tendsto (fun n : ℕ =>
      productRisk (2^(n+1)) (n+1) / min 1 (((2^(n+1) : ℕ) : ℝ) * single (n+1)))
      atTop (𝓝 0) := by
  have hPQ (n : ℕ) : 0 ≤ productRisk (2^(n+1)) (n+1) ∧
      productRisk (2^(n+1)) (n+1) ≤ (1/2)^(n+1) := by
    have hp : 0 < (2:ℕ)^(n+1) := by positivity
    simpa only [Nat.sub_add_cancel hp] using hProduct (2^(n+1)-1) n
  have hden (n : ℕ) : min 1 (((2^(n+1) : ℕ) : ℝ) * single (n+1)) = 1/2 := by
    rw [hSingle,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_pow]
    norm_num
  have hlim : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply squeeze_zero (g := fun n : ℕ => (1/2 : ℝ)^n)
  · intro n
    rw [hden n]
    exact div_nonneg (hPQ n).1 (by norm_num)
  · intro n
    rw [hden n]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1/2)).mpr
    simpa only [pow_succ] using (hPQ n).2
  · exact hlim

/-- The exponential schedule has exactly two to the power of the actual
sample size many tasks, for both forms of iterated risk in Theorem A.1. -/
theorem markedRisk_exponential_separation :
    Tendsto (fun n : ℕ =>
      markedDeterministicProductMinimax (2^(n+1)) (n+1) /
        min 1 (((2^(n+1) : ℕ) : ℝ) * markedDeterministicMinimax (n+1))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      markedSeededProductMinimax (2^(n+1)) (n+1) /
        min 1 (((2^(n+1) : ℕ) : ℝ) * markedSeededSingleMinimax (n+1))) atTop (𝓝 0) := by
  constructor
  · apply markedRisk_exponential_ratio_zero _ _ markedDeterministicMinimax_exact
    intro r n
    obtain ⟨hL,hU⟩ := markedDeterministicProductMinimax_bounds r n
    exact ⟨(by positivity : 0 ≤ (1/2 : ℝ)^(n+1)*(1/2)).trans hL,hU⟩
  · apply markedRisk_exponential_ratio_zero _ _ markedSeededSingleMinimax_exact
    intro r n
    obtain ⟨hL,hU⟩ := markedSeededProductMinimax_bounds r n
    exact ⟨(by positivity : 0 ≤ (1/2 : ℝ)^(n+1)*(1/2)).trans hL,hU⟩

end CofullMarker

namespace StandardCircle

open scoped ENNReal

/-- Exactly one circle observation in a training record of size n+1. -/
def circleTrainingAmbiguity (a : Weights) (n : ℕ) : ℝ :=
  (n+1 : ℕ)*a.v.toReal*a.w.toReal^n

/-- The floor of the reciprocal ambiguous-training mass gives the
second separation schedule in Theorem A.4. -/
theorem exists_standardCircle_iterated_floor_separation (a : Weights)
    (hGap : nullIdealUniformity haar < nullIdealCovering haar) :
    ∃ T : Set G, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      let r := ⌊(circleTrainingAmbiguity a n)⁻¹⌋₊
      0 < r ∧ circleProductIteratedRisk a T r n /
        min 1 ((r : ℝ)*circleSingleIteratedRisk a T n) < ε := by
  obtain ⟨T,e,c,_,he,hc,hc₁,hLower⟩ := circleSingleIteratedRisk_lower a hGap
  have hFin : a.w ≠ ⊤ ∧ a.p ≠ ⊤ ∧ a.v ≠ ⊤ := by
    have ht : a.w+a.p+a.v ≠ ⊤ := by rw [a.total]; simp
    simpa only [ENNReal.add_ne_top,and_assoc] using ht
  obtain ⟨hwFin,hpFin,hvFin⟩ := hFin
  have hReal : a.w.toReal+a.p.toReal+a.v.toReal = 1 := by
    rw [← ENNReal.toReal_add hwFin hpFin,← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hwFin,hpFin⟩)
      hvFin,a.total,ENNReal.toReal_one]
  have hw := ENNReal.toReal_pos a.w_pos.ne' hwFin
  have hv := ENNReal.toReal_pos a.v_pos.ne' hvFin
  have hp := ENNReal.toReal_pos a.p_pos.ne' hpFin
  have hw₁ : a.w.toReal < 1 := by linarith
  have hcFin := ne_top_of_le_ne_top ENNReal.one_ne_top hc₁
  have hcReal := ENNReal.toReal_pos hc.ne' hcFin
  let π := circleTrainingAmbiguity a
  have hπ (n : ℕ) : 0 < π n := by
    unfold π circleTrainingAmbiguity
    positivity
  have hpow : Tendsto (fun n : ℕ => a.w.toReal^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hw.le hw₁
  have hmul : Tendsto (fun n : ℕ => (n : ℝ)*a.w.toReal^n) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hw.le hw₁
  have hπlim : Tendsto π atTop (𝓝 0) := by
    have h := ((hmul.add hpow).mul_const a.v.toReal)
    rw [zero_add,zero_mul] at h
    convert h using 1
    ext n
    unfold π circleTrainingAmbiguity
    push_cast
    ring
  let tail (n : ℕ) : ℝ := a.w.toReal / (((n+1 : ℕ):ℝ)*a.v.toReal)
  have htail : Tendsto tail atTop (𝓝 0) := by
    have hd : Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ)*a.v.toReal) atTop atTop := by
      push_cast
      exact (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const hv
    exact tendsto_const_nhds.div_atTop hd
  let den := min 1 (c.toReal/2)
  have hd : 0 < den := lt_min zero_lt_one (by positivity)
  refine ⟨T,fun ε hε => ?_⟩
  have hSmall := (tendsto_order.mp (hπlim.add htail)).2 (ε*den) (by simpa only [zero_add] using mul_pos hε hd)
  have hπSmall := (tendsto_order.mp hπlim).2 (1/2) (by norm_num)
  filter_upwards [hSmall,hπSmall] with n hn hπn
  let r := ⌊(π n)⁻¹⌋₊
  obtain ⟨hr,hfloor,_⟩ := inverseMassCount_bounds (hπ n) hπn.le
  have hs : c.toReal*π n ≤ circleSingleIteratedRisk a T n := by
    simpa only [π,circleTrainingAmbiguity,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,mul_assoc]
      using hLower n
  have hR : π n+(r:ℝ)*a.w.toReal^(n+1) ≥ circleProductIteratedRisk a T r n := by
    have he' := ENNReal.toReal_add (by finiteness : ((n+1 : ℕ):ℝ≥0∞)*(a.v*a.w^n) ≠ ⊤)
      (by finiteness : (r:ℝ≥0∞)*a.w^(n+1) ≠ ⊤)
    simpa only [π,circleTrainingAmbiguity,he',ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,mul_assoc]
      using circleProductIteratedRisk_upper (n := n) (r := r) a e he
  have htail' : (r:ℝ)*a.w.toReal^(n+1) ≤ tail n := by
    refine (inverseMassCount_mul_le (hπ n) (by positivity : 0 ≤ a.w.toReal^(n+1))).trans_eq ?_
    unfold tail π circleTrainingAmbiguity
    rw [pow_succ]
    field_simp
  have hDen : den ≤ min 1 ((r:ℝ)*circleSingleIteratedRisk a T n) := by
    apply min_le_min_left
    calc
      c.toReal/2 ≤ c.toReal*((r:ℝ)*π n) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hfloor hcReal.le
      _ = (r:ℝ)*(c.toReal*π n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  refine ⟨hr,(div_lt_iff₀ (hd.trans_le hDen)).mpr ?_⟩
  exact (hR.trans (add_le_add le_rfl htail')).trans_lt
    (hn.trans_le (mul_le_mul_of_nonneg_left hDen hε.le))

end StandardCircle

end LeanPapers.DirectSums.Risk

namespace LeanPapers.DirectSums.OmegaOne.NamedTags

open LeanPapers.DirectSums.Risk

/-- The reciprocal of the deterministic marker ambiguity in Theorem A.5,
rounded down to a whole task count. -/
def namedTagFloorSchedule (n : ℕ) : ℕ :=
  ⌊((1/4 : ℝ)*(3/4)^n)⁻¹⌋₊

/-- The exact floor schedule in Theorem A.5 separates the two product risks
from the capped sums of their respective single-task risks. -/
theorem exists_namedTag_floor_separation :
    ∃ (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool)),
      StandardBorelSpace (Tag ⊕ Bool) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        let r := namedTagFloorSchedule n
        0 < r ∧ namedProductDeterministicRisk S names r n < ε ∧
        namedProductRandomizedRisk S names r n < ε ∧
        (1/4 : ℝ) ≤ min 1 ((r : ℝ)*namedSingleDeterministicRisk S names n) ∧
        (1/4 : ℝ) ≤ min 1 ((r : ℝ)*namedSingleRandomizedRisk S names n) := by
  obtain ⟨S,names,hB,hSingle,hProduct⟩ := exists_namedTag_fixedMarginal_counterexample
  refine ⟨S,names,hB,fun ε hε => ?_⟩
  let ρ (n : ℕ) : ℝ := (1/4 : ℝ)*(3/4)^n
  have hpow : Tendsto (fun n : ℕ => (3/4 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hrest : Tendsto (fun n : ℕ => (1/3 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsum : Tendsto (fun n => ρ n+4*(1/3 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [ρ,mul_zero,zero_add] using (hpow.const_mul (1/4 : ℝ)).add (hrest.const_mul 4)
  have hnlim := (tendsto_order.mp hpow).2 (1/2) (by norm_num)
  have hsmall := (tendsto_order.mp hsum).2 ε hε
  filter_upwards [hnlim,hsmall] with n hn hsmall
  have hρ : 0 < ρ n := by unfold ρ; positivity
  have hρ' : ρ n ≤ 1/2 := by unfold ρ; linarith
  let r := namedTagFloorSchedule n
  obtain ⟨hr,hfloor,_⟩ := inverseMassCount_bounds hρ hρ'
  change (1/2 : ℝ) ≤ (r:ℝ)*ρ n at hfloor
  have hr' : r-1+1 = r := Nat.sub_add_cancel hr
  obtain ⟨hd,hh⟩ := hProduct (r-1) n hn.le
  rw [hr'] at hd hh
  change namedProductDeterministicRisk S names r n ≤ ρ n + (r:ℝ)*(1/4)^n at hd
  change namedProductRandomizedRisk S names r n ≤ ρ n/2 + (r:ℝ)*(1/4)^n at hh
  have htail : (r:ℝ)*(1/4)^n ≤ 4*(1/3)^n := by
    refine (inverseMassCount_mul_le hρ (by positivity : 0 ≤ (1/4 : ℝ)^n)).trans_eq ?_
    unfold ρ
    calc
      _ = 4 * ((1/4 : ℝ)^n / (3/4)^n) := by field_simp
      _ = _ := by rw [← div_pow]; norm_num
  have hSingleR : ρ n/2 ≤ namedSingleRandomizedRisk S names n := by
    rw [(hSingle n).2]
    exact le_add_of_nonneg_right (by positivity)
  have hSingleD : namedSingleRandomizedRisk S names n ≤ namedSingleDeterministicRisk S names n := by
    rw [(hSingle n).1,(hSingle n).2]
    change ρ n/2+(3/4)*(1/4)^n ≤ ρ n+(3/4)*(1/4)^n
    linarith only [hρ]
  have hBase : (1/4 : ℝ) ≤ min 1 ((r : ℝ)*namedSingleRandomizedRisk S names n) := by
    refine le_min (by norm_num) ?_
    have h := mul_le_mul_of_nonneg_left hSingleR (show 0 ≤ (r:ℝ) from Nat.cast_nonneg _)
    calc
      _ ≤ ((r:ℝ)*ρ n)/2 := by linarith
      _ = (r:ℝ)*(ρ n/2) := by ring
      _ ≤ _ := h
  exact ⟨hr,(hd.trans (add_le_add le_rfl htail)).trans_lt hsmall,
    (hh.trans (add_le_add (by linarith [hρ.le]) htail)).trans_lt hsmall,
    hBase.trans (min_le_min_left _ (mul_le_mul_of_nonneg_left hSingleD (by positivity))),hBase⟩

end LeanPapers.DirectSums.OmegaOne.NamedTags
