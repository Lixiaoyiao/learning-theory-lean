import LeanPapers.DirectSums.DS
import LeanPapers.DirectSums.Risk.DirectSum
import Mathlib.Algebra.Order.Ring.Pow

/-! Finite realizable lower bounds from anchored pseudocubes. -/

open scoped BigOperators
open Set

noncomputable section

namespace LeanPapers.DirectSums.Risk

private theorem different_row {I Y : Type*} {C : Finset (I → Y)} (hC : DS.Cube 1 C)
    {a : I → Y} (ha : a ∈ C) (i : I) :
    ∃ b ∈ C, DS.SameOff i b a ∧ b i ≠ a i := by
  obtain ⟨e, he, h⟩ := hC.fiber a ha i
  by_cases h0 : e 0 i = a i
  · refine ⟨e 1, (h 1).1, (h 1).2, ?_⟩
    intro h1
    have h10 : e 1 = e 0 := DS.eq_of_sameOff_of_eq
      (fun j hj => ((h 1).2 j hj).trans (((h 0).2 j hj).symm)) (h1.trans h0.symm)
    exact (by decide : (1 : Fin 2) ≠ 0) (he h10)
  · exact ⟨e 0, (h 0).1, (h 0).2, h0⟩

/-- If prediction uses only the visible coordinates of a 1-pseudocube, its uniform average
error on the hidden coordinate is at least one half. -/
theorem half_card_le_sum_error_of_sameOff {I Y : Type*} {C : Finset (I → Y)}
    (hC : DS.Cube 1 C) (i : I) (predict : (I → Y) → Y)
    (hpred : ∀ a ∈ C, ∀ b ∈ C, DS.SameOff i a b → predict a = predict b) :
    (C.card : ℝ) / 2 ≤ ∑ a ∈ C, error (predict a) (a i) := by
  classical
  let good := C.filter fun a => predict a = a i
  let bad := C.filter fun a => predict a ≠ a i
  have hz (a : I → Y) (ha : a ∈ good) : ∃ b ∈ bad, DS.SameOff i b a := by
    obtain ⟨haC, haEq⟩ := Finset.mem_filter.mp ha
    obtain ⟨b, hbC, hba, hbi⟩ := different_row hC haC i
    refine ⟨b, Finset.mem_filter.mpr ⟨hbC, ?_⟩, hba⟩
    rw [hpred b hbC a haC hba, haEq]
    exact hbi.symm
  let f (a : I → Y) := if ha : a ∈ good then (hz a ha).choose else a
  have hf (a : I → Y) (ha : a ∈ good) : f a ∈ bad ∧ DS.SameOff i (f a) a := by
    simpa [f, ha] using (hz a ha).choose_spec
  have hle : good.card ≤ bad.card := Finset.card_le_card_of_injOn f
    (fun a ha => (hf a ha).1) (by
      intro a ha b hb hab
      obtain ⟨haC, haEq⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbC, hbEq⟩ := Finset.mem_filter.mp hb
      have hoff : DS.SameOff i a b := fun j hj =>
        (((hf a ha).2 j hj).symm.trans (congrFun hab j)).trans ((hf b hb).2 j hj)
      exact DS.eq_of_sameOff_of_eq hoff (haEq.symm.trans ((hpred a haC b hbC hoff).trans hbEq)))
  have hcard : (good.card : ℝ) + bad.card = C.card := by
    exact_mod_cast C.card_filter_add_card_filter_not (fun a => predict a = a i)
  have hsum : ∑ a ∈ C, error (predict a) (a i) = (bad.card : ℝ) := by
    simp only [error, bad, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : predict a = a i <;> simp [h]
  rw [hsum]
  have hle' : (good.card : ℝ) ≤ bad.card := by exact_mod_cast hle
  linarith

def anchoredInputLaw (m : ℕ) (w : ℝ) (hw : 0 ≤ w) (hmw : (m : ℝ) * w ≤ 1) :
    Law (Option (Fin m)) where
  mass := fun p => p.elim (1 - (m : ℝ) * w) (fun _ => w)
  mass_nonneg := fun p => by cases p <;> simp_all
  sum_mass := by rw [Fintype.sum_option]; simp [nsmul_eq_mul]

private theorem expect_indicator_avoids {α : Type*} [Fintype α] [DecidableEq α] (p : Law α) (a : α) :
    p.expect (fun x => if x ≠ a then (1 : ℝ) else 0) = 1 - p.mass a := by
  classical
  have h (x : α) : p.mass x * (if x ≠ a then (1 : ℝ) else 0) =
      p.mass x - (if x = a then p.mass x else 0) := by
    by_cases h : x = a <;> simp [h]
  simp only [Law.expect, h, Finset.sum_sub_distrib, p.sum_mass]
  simp

private theorem expect_indicator_noSample {α : Type*} [Fintype α] [DecidableEq α]
    (p : Law α) (a : α) (n : ℕ) :
    (Law.pi (fun _ : Fin n => p)).expect (fun s => if ∀ j, s j ≠ a then (1 : ℝ) else 0) =
      (1 - p.mass a) ^ n := by
  classical
  have heq (s : Fin n → α) : (if ∀ j, s j ≠ a then (1 : ℝ) else 0) =
      ∏ j, if s j ≠ a then (1 : ℝ) else 0 := by
    rw [Fintype.prod_ite_zero, Finset.prod_const_one]
    by_cases h : ∀ j, s j ≠ a <;> simp [h]
  calc
    _ = (Law.pi (fun _ : Fin n => p)).expect (fun s => ∏ j, if s j ≠ a then (1 : ℝ) else 0) :=
      congrArg _ (funext heq)
    _ = ∏ _ : Fin n, p.expect (fun x => if x ≠ a then (1 : ℝ) else 0) :=
      Law.expect_pi (fun _ : Fin n => p) (fun _ (x : α) => if x ≠ a then 1 else 0)
    _ = _ := by
      rw [expect_indicator_avoids]
      simp

private theorem expect_finset_sum {α β : Type*} [Fintype α] (p : Law α) (C : Finset β)
    (f : β → α → ℝ) : p.expect (fun a => ∑ b ∈ C, f b a) = ∑ b ∈ C, p.expect (f b) := by
  simp only [Law.expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- A uniform prior on an anchored pseudocube gives the stated lower bound against
every deterministic learner, with mass `w` on each varying direction. -/
theorem realizableLoss_anchored_cube_lower {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} {m n : ℕ} {C : Finset (Fin m → Y)} (hC : DS.Cube 1 C)
    (point : Option (Fin m) → X) (anchorLabel : Y)
    (hreal : ∀ a ∈ C, ∃ h ∈ H, h (point none) = anchorLabel ∧ ∀ i, h (point (some i)) = a i)
    (w : ℝ) (hw : 0 ≤ w) (hmw : (m : ℝ) * w ≤ 1) (A : Learner X Y n) :
    ∃ h ∈ H, (m : ℝ) * w * (1 - w) ^ n / 2 ≤
      realizableLoss ((anchoredInputLaw m w hw hmw).map point) h A := by
  classical
  let p := anchoredInputLaw m w hw hmw
  let Q := Law.pi (fun _ : Fin n => p)
  let concept (a : Fin m → Y) : X → Y :=
    if ha : a ∈ C then (hreal a ha).choose else fun _ => anchorLabel
  have hcH {a : Fin m → Y} (ha : a ∈ C) : concept a ∈ H := by
    simpa [concept, ha] using (hreal a ha).choose_spec.1
  have hcAnchor {a : Fin m → Y} (ha : a ∈ C) : concept a (point none) = anchorLabel := by
    simpa [concept, ha] using (hreal a ha).choose_spec.2.1
  have hcAxis {a : Fin m → Y} (ha : a ∈ C) (i : Fin m) : concept a (point (some i)) = a i := by
    simpa [concept, ha] using (hreal a ha).choose_spec.2.2 i
  let pred (s : Fin n → Option (Fin m)) (a : Fin m → Y) (j : Option (Fin m)) : Y :=
    A (fun k => (point (s k), concept a (point (s k)))) (point j)
  let loss (s : Fin n → Option (Fin m)) (a : Fin m → Y) (j : Option (Fin m)) : ℝ :=
    error (pred s a j) (concept a (point j))
  let unseen (s : Fin n → Option (Fin m)) (i : Fin m) : ℝ :=
    if ∀ k, s k ≠ some i then 1 else 0
  have htest (s : Fin n → Option (Fin m)) (i : Fin m) :
      ((C.card : ℝ) / 2) * unseen s i ≤ ∑ a ∈ C, loss s a (some i) := by
    by_cases hs : ∀ k, s k ≠ some i
    · have hpred (a : Fin m → Y) (ha : a ∈ C) (b : Fin m → Y) (hb : b ∈ C)
          (hoff : DS.SameOff i a b) : pred s a (some i) = pred s b (some i) := by
        have he : (fun k => (point (s k), concept a (point (s k)))) =
            (fun k => (point (s k), concept b (point (s k)))) := by
          funext k
          have hsk := hs k
          cases hj : s k with
          | none => rw [hcAnchor ha, hcAnchor hb]
          | some j =>
              rw [hcAxis ha, hcAxis hb, hoff j (fun hj' => hsk (hj.trans (congrArg some hj')))]
        exact congrArg (fun t => A t (point (some i))) he
      have hsum (a : Fin m → Y) (ha : a ∈ C) :
          loss s a (some i) = error (pred s a (some i)) (a i) := by
        dsimp [loss]
        rw [hcAxis ha]
      rw [Finset.sum_congr rfl hsum]
      simpa [unseen, hs] using half_card_le_sum_error_of_sameOff hC i (fun a => pred s a (some i)) hpred
    · simpa [unseen, hs] using Finset.sum_nonneg (fun a (_ : a ∈ C) =>
        error_nonneg (pred s a (some i)) (concept a (point (some i))))
  have hpop (s : Fin n → Option (Fin m)) :
      (∑ i, (w * ((C.card : ℝ) / 2)) * unseen s i) ≤
        p.expect (fun j => ∑ a ∈ C, loss s a j) := by
    unfold Law.expect
    rw [Fintype.sum_option]
    have hnonneg : 0 ≤ p.mass none * (∑ a ∈ C, loss s a none) :=
      mul_nonneg (p.mass_nonneg none) (Finset.sum_nonneg (fun _ _ => error_nonneg _ _))
    have hsum : (∑ i, (w * ((C.card : ℝ) / 2)) * unseen s i) ≤
        ∑ i, p.mass (some i) * (∑ a ∈ C, loss s a (some i)) := by
      apply Finset.sum_le_sum
      intro i _
      change (w * ((C.card : ℝ) / 2)) * unseen s i ≤ w * (∑ a ∈ C, loss s a (some i))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (htest s i) hw
    linarith
  have hrl (a : Fin m → Y) : realizableLoss (p.map point) (concept a) A =
      Q.expect fun s => p.expect fun j => loss s a j := by
    rw [realizableLoss_eq, ← Law.map_pi]
    simp [Q, Function.comp_def, loss, pred]
  have hconst (i : Fin m) : Q.expect (fun s => (w * ((C.card : ℝ) / 2)) * unseen s i) =
      (w * ((C.card : ℝ) / 2)) * (1 - w) ^ n := by
    have hq : Q.expect (fun s => unseen s i) = (1 - w) ^ n :=
      (expect_indicator_noSample p (some i) n)
    rw [← hq]
    unfold Law.expect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have htot := Q.expect_mono hpop
  rw [Law.expect_sum] at htot
  simp_rw [hconst] at htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  simp_rw [expect_finset_sum, ← hrl] at htot
  by_contra! hcontra
  have hs := Finset.sum_lt_sum_of_nonempty hC.nonempty (fun a ha => hcontra (concept a) (hcH ha))
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have heq : ((m : ℝ) * (w * ((C.card : ℝ) / 2) * (1 - w) ^ n)) =
      (C.card : ℝ) * ((m : ℝ) * w * (1 - w) ^ n / 2) := by ring
  linarith

/-- The distribution-free lower bound from the paper's recommended unseen-mass choice. -/
theorem distributionFreeRealizableRisk_anchored_cube_lower
    {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} {m n : ℕ} {C : Finset (Fin m → Y)} (hC : DS.Cube 1 C)
    (hm : 0 < m) (point : Option (Fin m) → X) (anchorLabel : Y)
    (hreal : ∀ a ∈ C, ∃ h ∈ H, h (point none) = anchorLabel ∧ ∀ i, h (point (some i)) = a i) :
    (m : ℝ) / (8 * (max m n : ℕ)) ≤ distributionFreeRealizableRisk H n := by
  let M : ℝ := (max m n : ℕ)
  have hM : 0 < M := by
    dsimp [M]
    exact_mod_cast hm.trans_le (le_max_left m n)
  have hmM : (m : ℝ) ≤ M := by
    dsimp [M]
    exact_mod_cast le_max_left m n
  have hnM : (n : ℝ) ≤ M := by
    dsimp [M]
    exact_mod_cast le_max_right m n
  let w := 1 / (2 * M)
  have hw : 0 ≤ w := by exact div_nonneg zero_le_one (by positivity)
  have hMw : M * w = 1 / 2 := by
    dsimp [w]
    field_simp
  have hmW : (m : ℝ) * w ≤ 1 := (mul_le_mul_of_nonneg_right hmM hw).trans (by rw [hMw]; norm_num)
  have hnW : (n : ℝ) * w ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hnM hw).trans_eq hMw
  have hw' : w ≤ 1 := by
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    simpa using (mul_le_mul_of_nonneg_right hm1 hw).trans hmW
  have hpow : 1 / 2 ≤ (1 - w) ^ n := by
    have h := one_add_mul_le_pow (a := -w) (by linarith) n
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h
    linarith
  have hnum : (m : ℝ) / (8 * M) ≤ (m : ℝ) * w * (1 - w) ^ n / 2 := by
    calc
      _ = (m : ℝ) * w * (1 / 2) / 2 := by dsimp [w]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) hw)) (by positivity)
  unfold distributionFreeRealizableRisk
  apply le_csInf
  · refine ⟨1, fun _ _ => anchorLabel, ?_⟩
    intro p h _
    rw [realizableLoss_eq]
    exact (Law.pi (fun _ : Fin n => p)).expect_le_one _ fun _ =>
      p.expect_le_one _ fun _ => error_le_one _ _
  · rintro v ⟨A, hA⟩
    obtain ⟨h, hh, hlo⟩ := realizableLoss_anchored_cube_lower hC point anchorLabel hreal w hw hmW A
    exact hnum.trans (hlo.trans (hA _ h hh))

/-- The realizable laws associated with a class have zero comparator loss. -/
theorem populationLoss_inf_graphLaw {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} {h : X → Y} (hh : h ∈ H) (p : Law X) :
    sInf (populationLoss (graphLaw p h) '' H) = 0 := by
  have hnonneg : ∀ a ∈ populationLoss (graphLaw p h) '' H, 0 ≤ a := by
    rintro a ⟨g, _, rfl⟩
    exact (graphLaw p h).expect_nonneg _ fun xy => error_nonneg (g xy.1) xy.2
  have hzero : 0 ∈ populationLoss (graphLaw p h) '' H :=
    ⟨h, hh, by simp [populationLoss, graphLaw, Function.comp_def, error]⟩
  exact le_antisymm (csInf_le ⟨0, hnonneg⟩ hzero) (le_csInf ⟨0, hzero⟩ hnonneg)

/-- Realizable lower bounds transfer to the agnostic expected excess risk. -/
theorem distributionFreeRealizableRisk_le_agnosticRisk {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] {H : Set (X → Y)} (hH : H.Nonempty) (n : ℕ) :
    distributionFreeRealizableRisk H n ≤ agnosticRisk H n := by
  obtain ⟨h₀, hh₀⟩ := hH
  unfold agnosticRisk
  apply le_csInf
  · refine ⟨1, fun _ => h₀, ?_⟩
    intro p
    have h₁ : expectedLoss p (fun _ : LabeledSample X Y n => h₀) ≤ 1 :=
      (Law.pi (fun _ : Fin n => p)).expect_le_one _ fun _ =>
        p.expect_le_one _ fun xy => error_le_one (h₀ xy.1) xy.2
    have h₂ : 0 ≤ sInf (populationLoss p '' H) := by
      refine le_csInf ⟨_, ⟨h₀, hh₀, rfl⟩⟩ ?_
      rintro _ ⟨h, _, rfl⟩
      exact p.expect_nonneg _ fun xy => error_nonneg (h xy.1) xy.2
    unfold agnosticExcess
    linarith
  · rintro v ⟨A, hA⟩
    unfold distributionFreeRealizableRisk
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨B, hB⟩
      let p₀ := Law.point (Classical.choice ‹Nonempty X›)
      apply le_trans ?_ (hB p₀ h₀ hh₀)
      rw [realizableLoss_eq]
      exact (Law.pi (fun _ : Fin n => p₀)).expect_nonneg _ fun _ =>
        p₀.expect_nonneg _ fun _ => error_nonneg _ _
    · refine ⟨A, ?_⟩
      intro p h hh
      simpa [agnosticExcess, populationLoss_inf_graphLaw hh p, realizableLoss] using hA (graphLaw p h)

end LeanPapers.DirectSums.Risk
