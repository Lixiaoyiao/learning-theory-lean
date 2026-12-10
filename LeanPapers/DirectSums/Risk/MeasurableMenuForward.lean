import LeanPapers.DirectSums.Risk.MeasurableForwardGame
import LeanPapers.DirectSums.Risk.MeasurableFiniteMenuValue

/-! Measurable causal play with real labels and finite menu slots. -/

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {Q X Y A : Type*} [MeasurableSpace Q] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] [Fintype A] [Nonempty A]

private def chooseMenuIndex (b : A → Bool) : Option A :=
  if h : ∃ a, b a = true then some (Classical.choose h) else none

/-- Encode a label by a fixed selection from its matching slots, and send
all labels outside the menu to the neutral outcome. -/
def encodeMenuOutcome (labels : A → Y) (y : Y) : Option A :=
  chooseMenuIndex (fun a => decide (labels a = y))

omit [MeasurableSpace Y] [MeasurableEq Y] [Nonempty A] in
private theorem encodeMenuOutcome_sound {labels : A → Y} {y : Y} {a : A}
    (h : encodeMenuOutcome labels y = some a) : labels a = y := by
  unfold encodeMenuOutcome chooseMenuIndex at h
  split at h
  · rename_i hE
    rw [← Option.some.inj h]
    exact of_decide_eq_true (Classical.choose_spec hE)
  · cases h

/-- True-label mass after summing all menu slots with the same label. -/
def decodedMenuMass (labels : A → Y) (p : Law A) (y : Y) : ℝ :=
  ∑ a, if labels a = y then p.mass a else 0

omit [MeasurableSpace Y] [MeasurableEq Y] [Nonempty A] in
private theorem stageCharge_encode_le_decodedMass (labels : A → Y) (p : Law A) (y : Y) :
    stageCharge p (encodeMenuOutcome labels y) ≤ decodedMenuMass labels p y := by
  cases he : encodeMenuOutcome labels y with
  | none =>
    simp only [stageCharge,Option.elim_none,decodedMenuMass]
    exact Finset.sum_nonneg (fun a _ => by split <;> simp [p.mass_nonneg])
  | some a =>
    have hEq := encodeMenuOutcome_sound he
    change p.mass a ≤ _
    calc
      _ = (if labels a = y then p.mass a else 0) := (if_pos hEq).symm
      _ ≤ _ := Finset.single_le_sum (f := fun b => if labels b = y then p.mass b else 0)
        (fun b _ => by
          change 0 ≤ if labels b = y then p.mass b else 0
          split <;> simp [p.mass_nonneg]) (Finset.mem_univ a)

private def menuQueries {m : ℕ} (default : A) (x : Q → Fin m → X)
    (labels : Q → Fin m → A → Y) (q : Q) (path : Fin m → Option A) : Fin m → X×Y :=
  fun i => (x q i,labels q i ((path i).getD default))

private def menuWeights {m : ℕ} (weight : Q → Fin m → A → ℝ)
    (q : Q) (path : Fin m → Option A) : Fin m → ℝ :=
  fun i => (path i).elim 0 (weight q i)

/-- Realizable terminal comparator score, with neutral outcomes scoring zero. -/
def indexedMenuComparatorValue {m : ℕ} (default : A) (H : Set (X → Y))
    (x : Q → Fin m → X) (labels : Q → Fin m → A → Y) (weight : Q → Fin m → A → ℝ)
    (q : Q) (path : Fin m → Option A) : ℝ :=
  sSup ((finiteMenuScore (menuQueries default x labels q path) (menuWeights weight q path)) '' H)

omit [Fintype A] [Nonempty A] [MeasurableEq Y] in
theorem measurable_indexedMenuComparatorValue_of_measurableMenuValue {H : Set (X → Y)}
    (hValue : HasMeasurableFiniteMenuValue H)
    {m : ℕ} (default : A) (x : Q → Fin m → X) (labels : Q → Fin m → A → Y) (weight : Q → Fin m → A → ℝ)
    (hx : ∀ i, Measurable (fun q => x q i)) (hl : ∀ i a, Measurable (fun q => labels q i a))
    (hw : ∀ i a, Measurable (fun q => weight q i a)) (path : Fin m → Option A) :
    Measurable (fun q => indexedMenuComparatorValue default H x labels weight q path) := by
  let z (q : Q) := menuQueries default x labels q path
  let w (q : Q) := menuWeights weight q path
  have hz (i : Fin m) : Measurable (fun q => z q i) :=
    (hx i).prodMk (hl i ((path i).getD default))
  have hW (i : Fin m) : Measurable (fun q => w q i) := by
    cases h : path i <;> simp only [w,menuWeights,h,Option.elim_none,Option.elim_some]
    · exact measurable_const
    · exact hw _ _
  let value (zw : (Fin m → X×Y) × (Fin m → ℝ)) := finiteMenuValue H zw.1 zw.2
  have hV : Measurable value := hValue m
  have hArgs : Measurable (fun q : Q => (z q,w q)) :=
    (measurable_pi_iff.mpr hz).prodMk (measurable_pi_iff.mpr hW)
  change Measurable (value ∘ (fun q : Q => (z q,w q)))
  exact hV.comp hArgs

omit [Fintype A] [Nonempty A] in
theorem measurable_indexedMenuComparatorValue {H : Set (X → Y)} (hH : H.Nonempty)
    (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {m : ℕ} (default : A) (x : Q → Fin m → X) (labels : Q → Fin m → A → Y) (weight : Q → Fin m → A → ℝ)
    (hx : ∀ i, Measurable (fun q => x q i)) (hl : ∀ i a, Measurable (fun q => labels q i a))
    (hw : ∀ i a, Measurable (fun q => weight q i a)) (path : Fin m → Option A) :
    Measurable (fun q => indexedMenuComparatorValue default H x labels weight q path) :=
  measurable_indexedMenuComparatorValue_of_measurableMenuValue
    ((hCore.hasMeasurableFiniteMenuTrace hMeas).hasMeasurableFiniteMenuValue hH)
    default x labels weight hx hl hw path

/-- A finite menu with measurable labels and weights admits exact causal
play, with prediction probabilities jointly measurable in setup data and
label history. The charge is true-label mass after decoding the slots. -/
theorem exists_measurable_indexedMenuForwardRule_of_measurableMenuValue {H : Set (X → Y)}
    (hValue : HasMeasurableFiniteMenuValue H)
    {m : ℕ} (default : A) (x : Q → Fin m → X) (labels : Q → Fin m → A → Y) (weight : Q → Fin m → A → ℝ)
    (hx : ∀ i, Measurable (fun q => x q i)) (hl : ∀ i a, Measurable (fun q => labels q i a))
    (hw : ∀ i a, Measurable (fun q => weight q i a)) :
    let V := indexedMenuComparatorValue default H x labels weight
    ∃ predict : Q → (Fin m → Y) → Fin m → Law A,
      (∀ i a, Measurable (fun qy : Q × (Fin m → Y) => (predict qy.1 qy.2 i).mass a)) ∧
      (∀ q y y' i, (∀ j < i, y j = y' j) → predict q y i = predict q y' i) ∧
      ∀ q y, V q (fun i => encodeMenuOutcome (labels q i) (y i)) -
        (∑ i, decodedMenuMass (labels q i) (predict q y i) (y i)) ≤ (fixedAlphabetGame A m (V q)).value := by
  let V := indexedMenuComparatorValue default H x labels weight
  obtain ⟨_,P,hPM,hPC,hR⟩ := exists_measurable_optimal_fixedAlphabetRule default m V
    (measurable_indexedMenuComparatorValue_of_measurableMenuValue hValue default x labels weight hx hl hw)
  let path (qy : Q × (Fin m → Y)) : Fin m → Option A :=
    fun i => encodeMenuOutcome (labels qy.1 i) (qy.2 i)
  letI : MeasurableSpace (Option A) := ⊤
  letI : MeasurableSingletonClass (Option A) := ⟨fun _ => trivial⟩
  have hPath : Measurable path := by
    apply measurable_pi_iff.mpr
    intro i
    apply (measurable_of_finite (chooseMenuIndex (A := A))).comp
    exact measurable_pi_iff.mpr (fun a => Measurable.ite
      (measurableSet_eq_fun ((hl i a).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd))
      measurable_const measurable_const)
  refine ⟨fun q y i => P q (path (q,y)) i,fun i a => ?_,fun q y y' i he => ?_,fun q y => ?_⟩
  · have hEval : Measurable (fun qp : Q × (Fin m → Option A) => (P qp.1 qp.2 i).mass a) :=
      measurable_from_prod_countable_left (fun p => hPM p i a)
    exact hEval.comp (measurable_fst.prodMk hPath)
  · exact hPC q _ _ i (fun j hj => congrArg (encodeMenuOutcome (labels q j)) (he j hj))
  · apply le_trans _ (hR q (path (q,y)))
    apply sub_le_sub_left
    exact Finset.sum_le_sum (fun i _ => stageCharge_encode_le_decodedMass (labels q i) _ (y i))

/-- A countable pointwise loss core supplies the measurable comparator values
used in the exact finite-menu forward rule. -/
theorem exists_measurable_indexedMenuForwardRule {H : Set (X → Y)} (hH : H.Nonempty)
    (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {m : ℕ} (default : A) (x : Q → Fin m → X) (labels : Q → Fin m → A → Y) (weight : Q → Fin m → A → ℝ)
    (hx : ∀ i, Measurable (fun q => x q i)) (hl : ∀ i a, Measurable (fun q => labels q i a))
    (hw : ∀ i a, Measurable (fun q => weight q i a)) :
    let V := indexedMenuComparatorValue default H x labels weight
    ∃ predict : Q → (Fin m → Y) → Fin m → Law A,
      (∀ i a, Measurable (fun qy : Q × (Fin m → Y) => (predict qy.1 qy.2 i).mass a)) ∧
      (∀ q y y' i, (∀ j < i, y j = y' j) → predict q y i = predict q y' i) ∧
      ∀ q y, V q (fun i => encodeMenuOutcome (labels q i) (y i)) -
        (∑ i, decodedMenuMass (labels q i) (predict q y i) (y i)) ≤ (fixedAlphabetGame A m (V q)).value :=
  exists_measurable_indexedMenuForwardRule_of_measurableMenuValue
    ((hCore.hasMeasurableFiniteMenuTrace hMeas).hasMeasurableFiniteMenuValue hH)
    default x labels weight hx hl hw

end LeanPapers.DirectSums.Risk
