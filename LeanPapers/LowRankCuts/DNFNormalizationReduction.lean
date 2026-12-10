import LeanPapers.LowRankCuts.DNFNormalizationRisk
import Mathlib.Data.Nat.Log

/-! Comparator and accuracy reduction for Proposition F.1. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

def normalizationWidth (s : ℕ) (ε : ℝ) : ℕ := Nat.clog 2 ⌈8*((s:ℝ)+1)/ε⌉₊

def normalizationGate (s : ℕ) : ℕ := Nat.clog 2 (s+1)

private theorem two_pow_clog_le (m : ℕ) (hm : 0 < m) : 2^(Nat.clog 2 m) ≤ 2*m := by
  by_cases h : m ≤ 1
  · rw [Nat.clog_of_right_le_one h,pow_zero]
    omega
  · have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) (lt_of_not_ge h)
    have hc := Nat.clog_pos (by decide : 1 < (2:ℕ)) (lt_of_not_ge h)
    rw [← Nat.succ_pred_eq_of_pos hc,pow_succ]
    omega

theorem normalizationWidth_budget (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (s:ℝ)*((2:ℝ)^normalizationWidth s ε)⁻¹ ≤ ε/8 := by
  let x := 8*((s:ℝ)+1)/ε
  have hx : x ≤ (2:ℝ)^normalizationWidth s ε :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2:ℕ)) ⌈x⌉₊)
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hh := (div_le_iff₀ hε).mp hx
  linarith

/-- Size and inverse-precision controls for the restricted learner call. -/
theorem normalization_resource_bounds (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (2:ℝ)^normalizationWidth s ε ≤ 2*(8*((s:ℝ)+1)/ε+1) ∧
      2^normalizationGate s ≤ 2*(s+1) := by
  let x := 8*((s:ℝ)+1)/ε
  have hx : 0 < x := by dsimp [x]; positivity
  have hm : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  refine ⟨?_,two_pow_clog_le (s+1) (Nat.succ_pos _)⟩
  have hCeil : (2:ℝ)^normalizationWidth s ε ≤ 2*(⌈x⌉₊ : ℝ) := by
    exact_mod_cast two_pow_clog_le ⌈x⌉₊ hm
  exact hCeil.trans (by linarith [Nat.ceil_lt_add_one hx.le])

def EqualWidthOccupancy {I : Type*} [Fintype I] [DecidableEq I] (s w : ℕ) (c : Cube I → ℝ) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ s) (terms : Fin m → Conjunction I),
    (∀ j, (terms j).support.card = w) ∧
    (∑ j, average (indicator (terms j).holds)) ≤ 1 ∧
    c = dnfSign Finset.univ (fun j => (terms j).holds)

set_option maxHeartbeats 1500000 in
/-- Every original comparator yields a feasible normalized comparator. The
learned labels depend only on the oracle, not on the hidden comparator. -/
theorem exists_normalizedComparator {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (terms : J → Conjunction I) (f : Cube I → ℝ) {s : ℕ} (hSize : Fintype.card J ≤ s)
    {ε : ℝ} (hε : 0 < ε) :
    let w := normalizationWidth s ε
    let k := normalizationGate s
    ∃ c : Cube (PaddedVariable I w k) → ℝ, EqualWidthOccupancy (s*2^w) (w+k) c ∧
      disagreement (paddedLabel f) c ≤ ((2:ℝ)^k)⁻¹ *
        (disagreement f (dnfSign Finset.univ (fun j => (terms j).holds)) + ε/8) := by
  let w := normalizationWidth s ε
  let k := normalizationGate s
  let S : Finset J := Finset.univ.filter (fun j => (terms j).support.card ≤ w)
  let kept (j : S) := terms j.val
  have hKeep (j : S) : (kept j).support.card ≤ w := (Finset.mem_filter.mp j.property).2
  have hSize' : Fintype.card S ≤ s := by
    rw [Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans (by simpa using hSize)
  have hk : Fintype.card S ≤ 2^k := hSize'.trans
    ((Nat.le_succ s).trans (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) _))
  let A := PadChoices kept w
  let padded := paddedDNF kept w k
  let c := dnfSign Finset.univ (fun j : A => (padded j).holds)
  use c
  constructor
  · let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
    refine ⟨Fintype.card A,(card_padChoices_le kept w).trans (Nat.mul_le_mul_right _ hSize'),
      fun i => padded (e i),fun i => padTerm_width (kept (e i).1) (hKeep (e i).1) (e i).2,?_,?_⟩
    · exact (e.sum_comp (fun j : A => average (indicator (padded j).holds))).le.trans
        (paddedDNF_occupancy kept hKeep hk)
    · funext z
      have h : (∃ i, (padded (e i)).holds z) ↔ ∃ j, (padded j).holds z :=
        ⟨fun ⟨i,hi⟩ => ⟨e i,hi⟩,fun ⟨j,hj⟩ => ⟨e.symm j,by simpa only [e.apply_symm_apply] using hj⟩⟩
      simp only [c,dnfSign,Finset.mem_univ,true_and]
      by_cases hj : ∃ j : A, (padded j).holds z
      · rw [if_pos hj,if_pos (h.mpr hj)]
      · rw [if_neg hj,if_neg (fun hi => hj (h.mp hi))]
  · change disagreement (paddedLabel f) c ≤ _
    dsimp only [c,padded]
    rw [paddedDNF_disagreement kept w k f]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hEqual : dnfSign Finset.univ (fun j : S => (kept j).holds) = dnfSign S (fun j => (terms j).holds) := by
      funext z
      have h : (∃ j : S, (kept j).holds z) ↔ ∃ j ∈ S, (terms j).holds z :=
        ⟨fun ⟨j,hj⟩ => ⟨j.val,j.property,hj⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩
      simp only [dnfSign,Finset.mem_univ,true_and,h]
    rw [hEqual]
    refine (trimmedDNF_disagreement_le Finset.univ terms w f).trans (add_le_add_right ?_ _)
    rw [Finset.card_univ]
    have hS : (Fintype.card J:ℝ) ≤ s := by exact_mod_cast hSize
    exact (mul_le_mul_of_nonneg_right hS (by positivity)).trans (normalizationWidth_budget s hε)

/-- Reduce the error guarantee of a restricted-learner output to a lower
bound on the probability of a good frozen auxiliary assignment. -/
theorem normalization_goodSlices {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (f : Cube I → ℝ) (terms : J → Conjunction I) {s : ℕ} (hSize : Fintype.card J ≤ s)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (h : Cube (PaddedVariable I (normalizationWidth s ε) (normalizationGate s)) → ℝ)
    (hLearn : ∀ (c : Cube (PaddedVariable I (normalizationWidth s ε) (normalizationGate s)) → ℝ),
      EqualWidthOccupancy (s*2^normalizationWidth s ε)
        (normalizationWidth s ε+normalizationGate s) c →
      disagreement (paddedLabel f) h ≤ disagreement (paddedLabel f) c +
        ((2:ℝ)^normalizationGate s)⁻¹*(ε/8)) :
    ε/6 ≤ average (indicator (fun y : Cube (Fin (normalizationWidth s ε)) =>
      disagreement f (fun x => h (padInput x y (fun _ => true))) ≤
        disagreement f (dnfSign Finset.univ (fun j => (terms j).holds)) + ε/2)) := by
  let e := disagreement f (dnfSign Finset.univ (fun j => (terms j).holds))
  let loss (y : Cube (Fin (normalizationWidth s ε))) :=
    disagreement f (fun x => h (padInput x y (fun _ => true)))
  have hb (a b : Cube I → ℝ) : 0 ≤ disagreement a b ∧ disagreement a b ≤ 1 := by
    unfold disagreement
    exact ⟨average_nonneg (fun x => by split_ifs <;> norm_num),
      (average_mono (fun x => show (if a x = b x then (0:ℝ) else 1) ≤ 1 from by split_ifs <;> norm_num)).trans_eq
        (average_const 1)⟩
  apply good_slice_mass loss (fun y => (hb f _).1) (hb f _).2 hε₁
  obtain ⟨c,hC,hErr⟩ := exists_normalizedComparator terms f hSize hε
  have hp : 0 < ((2:ℝ)^normalizationGate s)⁻¹ := by positivity
  apply le_of_mul_le_mul_left _ hp
  have hSlice : ((2:ℝ)^normalizationGate s)⁻¹ * average loss ≤ disagreement (paddedLabel f) h :=
    average_slice_disagreement_le f h
  calc
    _ ≤ disagreement (paddedLabel f) h := hSlice
    _ ≤ disagreement (paddedLabel f) c + ((2:ℝ)^normalizationGate s)⁻¹*(ε/8) := hLearn c hC
    _ ≤ ((2:ℝ)^normalizationGate s)⁻¹*(e+ε/8) + ((2:ℝ)^normalizationGate s)⁻¹*(ε/8) :=
      add_le_add_left hErr _
    _ = _ := by ring

end

end LeanPapers.LowRankCuts
