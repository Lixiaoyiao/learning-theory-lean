import LeanPapers.DirectSums.Risk.QuantitativeMenuGame
import LeanPapers.DirectSums.Risk.MeasurableMenuForward
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! A measurable causal predictor with the quantitative game bound for
precomputed measurable finite menus. -/

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {Q X Y A : Type*} [MeasurableSpace Q] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] [Fintype A] [Nonempty A]

private def chooseActiveSlot (b : A → Bool) : Option A :=
  if h : ∃ a, b a = true then some (Classical.choose h) else none

/-- Erase a label unless it matches a positive-weight menu slot. -/
def encodeActiveSlot (labels : A → Y) (p : Law A) (y : Y) : Option A :=
  chooseActiveSlot (fun a => decide (0 < p.mass a ∧ labels a = y))

omit [MeasurableSpace Y] [MeasurableEq Y] [Nonempty A] in
private theorem encodeActiveSlot_sound {labels : A → Y} {p : Law A} {y : Y} {a : A}
    (h : encodeActiveSlot labels p y = some a) : 0 < p.mass a ∧ labels a = y := by
  unfold encodeActiveSlot chooseActiveSlot at h
  split at h
  · rename_i hE
    rw [← Option.some.inj h]
    exact of_decide_eq_true (Classical.choose_spec hE)
  · cases h

/-- The penalized comparator hit in the actual retained-label observation. -/
def retainedSlotHit (γ : ℝ) (labels : A → Y) (p : Law A) (prediction y : Y) : ℝ :=
  (encodeActiveSlot labels p y).elim 0
    (fun a => if prediction = labels a then slotPenalty γ (p.mass a) else 0)

omit [Nonempty A] [MeasurableEq Y] in
private theorem measurable_maskedSlotValue {H : Set (X → Y)} (hValue : HasMeasurableFiniteMenuValue H)
    {m : ℕ} (default : A) (γ : ℝ) (x : Q → Fin m → X) (labels : Q → Fin m → A → Y)
    (p : Q → Fin m → Law A) (hx : ∀ i, Measurable (fun q => x q i))
    (hl : ∀ i a, Measurable (fun q => labels q i a)) (hp : ∀ i a, Measurable (fun q => (p q i).mass a))
    (ys : Fin m → Option A) :
    Measurable (fun q => weightedSlotComparatorValue H γ (x q) (labels q) (p q)
      (neutralizePath (slotActive (p q)) ys)) := by
  let w (q : Q) (i : Fin m) (a : A) :=
    if 0 < (p q i).mass a then slotPenalty γ ((p q i).mass a) else 0
  have hw (i : Fin m) (a : A) : Measurable (fun q => w q i a) := by
    have he : (fun q => w q i a) = fun q => if 0 < (p q i).mass a then
        max 0 (1 - γ * Real.exp (Real.log ((p q i).mass a) * (-(1/8 : ℝ)))) else 0 := by
      funext q
      by_cases h : 0 < (p q i).mass a
      · simp [w,h,slotPenalty,Real.rpow_def_of_pos h]
      · simp [w,h]
    rw [he]
    exact Measurable.ite (measurableSet_lt measurable_const (hp i a))
      (measurable_const.max (measurable_const.sub (measurable_const.mul
        (Real.continuous_exp.measurable.comp ((Real.measurable_log.comp (hp i a)).mul_const _))))) measurable_const
  have he (q : Q) : weightedSlotComparatorValue H γ (x q) (labels q) (p q)
      (neutralizePath (slotActive (p q)) ys) = indexedMenuComparatorValue default H x labels w q ys := by
    unfold weightedSlotComparatorValue indexedMenuComparatorValue
    congr 1
    apply congrArg (fun f => f '' H)
    funext f
    unfold finiteMenuScore
    apply Finset.sum_congr rfl
    intro i _
    change (((ys i).filter (slotActive (p q) i)).elim 0 (fun a =>
      if f (x q i) = labels q i a then slotPenalty γ ((p q i).mass a) else 0)) =
      if booleanLoss f (x q i,labels q i ((ys i).getD default)) then 0 else (ys i).elim 0 (w q i)
    cases hi : ys i with
    | none => simp
    | some a =>
      by_cases ha : 0 < (p q i).mass a <;> by_cases hh : f (x q i) = labels q i a <;>
        simp [slotActive,ha,hh,booleanLoss,w,Option.filter_some]
  simp_rw [he]
  exact measurable_indexedMenuComparatorValue_of_measurableMenuValue hValue default x labels w hx hl hw ys

/-- Quantitative measurable causal play for any jointly measurable
precomputed finite-menu distribution. The regret bound uses the original
logarithm-free Natarajan factor, independent of menu width. -/
theorem exists_measurable_quantitativeMenuForward_of_measurableMenuValue {H : Set (X → Y)}
    (hH : H.Nonempty) (hValue : HasMeasurableFiniteMenuValue H)
    {m v : ℕ} (hN : natarajanAtMost H v) (hv : 0 < v) (hvm : v < m)
    (default : A) (defaultLabel : Y) (x : Q → Fin m → X)
    (labels : Q → Fin m → A → Y) (p : Q → Fin m → Law A)
    (hx : ∀ i, Measurable (fun q => x q i)) (hl : ∀ i a, Measurable (fun q => labels q i a))
    (hp : ∀ i a, Measurable (fun q => (p q i).mass a))
    (hd : ∀ q i, 0 < (p q i).mass default) (hLabel : ∀ q i, labels q i default = defaultLabel)
    (hInj : ∀ q i, Set.InjOn (labels q i) {a | 0 < (p q i).mass a}) :
    let γ := Real.sqrt ((v : ℝ)/m)
    ∃ predict : Q → (Fin m → Y) → Fin m → Law A,
      (∀ i a, Measurable (fun qy : Q × (Fin m → Y) => (predict qy.1 qy.2 i).mass a)) ∧
      (∀ q y y' i, (∀ j < i, y j = y' j) → predict q y i = predict q y' i) ∧
      ∀ q y f, f ∈ H →
        (∑ i, retainedSlotHit γ (labels q i) (p q i) (f (x q i)) (y i)) -
          (∑ i, decodedMenuMass (labels q i) (predict q y i) (y i)) ≤
          Real.sqrt ((v : ℝ)*m)*poolGameRegretConstant := by
  let γ := Real.sqrt ((v : ℝ)/m)
  let V (q : Q) (ys : Fin m → Option A) := weightedSlotComparatorValue H γ (x q) (labels q) (p q)
    (neutralizePath (slotActive (p q)) ys)
  have hV : ∀ ys, Measurable (fun q => V q ys) :=
    measurable_maskedSlotValue hValue default γ x labels p hx hl hp
  obtain ⟨_,P,hPM,hPC,hR⟩ := exists_measurable_optimal_fixedAlphabetRule default m V hV
  let path (q : Q) (ys : Fin m → Y) (i : Fin m) := encodeActiveSlot (labels q i) (p q i) (ys i)
  letI : MeasurableSpace (Option A) := ⊤
  letI : MeasurableSingletonClass (Option A) := ⟨fun _ => trivial⟩
  have hPath : Measurable (fun qy : Q × (Fin m → Y) => path qy.1 qy.2) := by
    apply measurable_pi_iff.mpr
    intro i
    apply (measurable_of_finite (chooseActiveSlot (A := A))).comp
    exact measurable_pi_iff.mpr (fun a => Measurable.ite
      ((measurableSet_lt measurable_const ((hp i a).comp measurable_fst)).inter
        (measurableSet_eq_fun ((hl i a).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)))
      measurable_const measurable_const)
  refine ⟨fun q y i => P q (path q y) i,fun i a => ?_,fun q y y' i h => ?_,fun q y f hf => ?_⟩
  · have hEval : Measurable (fun qp : Q × (Fin m → Option A) => (P qp.1 qp.2 i).mass a) :=
      measurable_from_prod_countable_left (fun path => hPM path i a)
    exact hEval.comp (measurable_fst.prodMk hPath)
  · exact hPC q _ _ i (fun j hj => congrArg (encodeActiveSlot (labels q j) (p q j)) (h j hj))
  · have hMasked : neutralizePath (slotActive (p q)) (path q y) = path q y := by
      funext i
      change (path q y i).filter (slotActive (p q) i) = _
      cases h : path q y i with
      | none => rfl
      | some a => exact Option.filter_some_pos (decide_eq_true (encodeActiveSlot_sound h).1)
    have hComp : (∑ i, retainedSlotHit γ (labels q i) (p q i) (f (x q i)) (y i)) ≤ V q (path q y) := by
      unfold V weightedSlotComparatorValue
      rw [hMasked]
      refine le_csSup ?_ ?_
      · refine ⟨(m : ℝ),?_⟩
        rintro _ ⟨g,_,rfl⟩
        calc
          _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
            cases h : path q y i with
            | none => norm_num
            | some a =>
              simp only [Option.elim_some]
              split
              · exact max_le (by norm_num) (sub_le_self _ (mul_nonneg (Real.sqrt_nonneg _)
                  (Real.rpow_nonneg ((p q i).mass_nonneg a) _)))
              · norm_num)
          _ = _ := by simp
      · exact ⟨f,hf,rfl⟩
    have hCharge : ∑ i, stageCharge (P q (path q y) i) (path q y i) ≤
        ∑ i, decodedMenuMass (labels q i) (P q (path q y) i) (y i) := by
      apply Finset.sum_le_sum
      intro i _
      let w := P q (path q y) i
      change stageCharge w (path q y i) ≤ decodedMenuMass (labels q i) w (y i)
      cases he : path q y i with
      | none =>
        apply Finset.sum_nonneg
        intro a _
        change 0 ≤ if labels q i a = y i then w.mass a else 0
        split <;> simp [w.mass_nonneg]
      | some a =>
        have heq := (encodeActiveSlot_sound he).2
        change w.mass a ≤ _
        calc
          _ = (if labels q i a = y i then w.mass a else 0) := (if_pos heq).symm
          _ ≤ _ := Finset.single_le_sum (f := fun b => if labels q i b = y i then w.mass b else 0)
            (fun b _ => by
              change 0 ≤ if labels q i b = y i then w.mass b else 0
              split <;> simp [w.mass_nonneg]) (Finset.mem_univ a)
    exact (sub_le_sub hComp hCharge).trans ((hR q (path q y)).trans
      (maskedSlotGame_value_le_sqrt hH hN hv hvm (x q) (labels q) (p q) default defaultLabel
        (hd q) (hLabel q) (hInj q)))

/-- Countable pointwise loss cores give the same quantitative measurable
forward rule through their measurable finite-menu trace tables. -/
theorem exists_measurable_quantitativeMenuForward {H : Set (X → Y)} (hH : H.Nonempty)
    (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {m v : ℕ} (hN : natarajanAtMost H v) (hv : 0 < v) (hvm : v < m)
    (default : A) (defaultLabel : Y) (x : Q → Fin m → X)
    (labels : Q → Fin m → A → Y) (p : Q → Fin m → Law A)
    (hx : ∀ i, Measurable (fun q => x q i)) (hl : ∀ i a, Measurable (fun q => labels q i a))
    (hp : ∀ i a, Measurable (fun q => (p q i).mass a))
    (hd : ∀ q i, 0 < (p q i).mass default) (hLabel : ∀ q i, labels q i default = defaultLabel)
    (hInj : ∀ q i, Set.InjOn (labels q i) {a | 0 < (p q i).mass a}) :
    let γ := Real.sqrt ((v : ℝ)/m)
    ∃ predict : Q → (Fin m → Y) → Fin m → Law A,
      (∀ i a, Measurable (fun qy : Q × (Fin m → Y) => (predict qy.1 qy.2 i).mass a)) ∧
      (∀ q y y' i, (∀ j < i, y j = y' j) → predict q y i = predict q y' i) ∧
      ∀ q y f, f ∈ H →
        (∑ i, retainedSlotHit γ (labels q i) (p q i) (f (x q i)) (y i)) -
          (∑ i, decodedMenuMass (labels q i) (predict q y i) (y i)) ≤
          Real.sqrt ((v : ℝ)*m)*poolGameRegretConstant :=
  exists_measurable_quantitativeMenuForward_of_measurableMenuValue hH
    ((hCore.hasMeasurableFiniteMenuTrace hMeas).hasMeasurableFiniteMenuValue hH) hN hv hvm
    default defaultLabel x labels p hx hl hp hd hLabel hInj

end LeanPapers.DirectSums.Risk
