import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-! The cardinality bound on Borel prediction rules used in Theorem A.4. -/

open MeasureTheory MeasurableSpace
open scoped Cardinal Classical

universe u v

noncomputable section
namespace LeanPapers.DirectSums

private inductive MeasurableSetCode : Type
  | basic (index : ℕ)
  | empty
  | complement (code : MeasurableSetCode)
  | countableUnion (codes : ℕ → MeasurableSetCode)

namespace MeasurableSetCode

/-- Reading the node marker at one address gives a countably indexed
encoding of the full well-founded syntax tree. -/
private def node : MeasurableSetCode → List ℕ → ℕ
  | .basic i, [] => i+4
  | .empty, [] => 1
  | .complement _, [] => 2
  | .countableUnion _, [] => 3
  | .complement p, 0 :: rest => node p rest
  | .countableUnion p, i :: rest => node (p i) rest
  | _, _ :: _ => 0

private theorem node_injective : Function.Injective node := by
  intro a b he
  induction a generalizing b with
  | basic i =>
    have hr := congrFun he []
    cases b <;> simp [node] at hr
    exact congrArg MeasurableSetCode.basic hr
  | empty =>
    have hr := congrFun he []
    cases b <;> simp [node] at hr
    rfl
  | complement c ih =>
    have hr := congrFun he []
    cases b <;> simp [node] at hr
    congr 1
    apply ih
    funext p
    exact congrFun he (0 :: p)
  | countableUnion f ih =>
    have hr := congrFun he []
    cases b <;> simp [node] at hr
    congr 1
    funext i
    apply ih i
    funext p
    exact congrFun he (i :: p)

private theorem cardinal_le_continuum : #MeasurableSetCode ≤ 𝔠 := by
  calc
    #MeasurableSetCode ≤ #(List ℕ → ℕ) := Cardinal.mk_le_of_injective node_injective
    _ = ℵ₀ ^ #(List ℕ) := by rw [Cardinal.mk_arrow]; simp
    _ ≤ ℵ₀ ^ ℵ₀ :=
      Cardinal.power_le_power_left Cardinal.aleph0_ne_zero (Cardinal.mk_le_aleph0 (α := List ℕ))
    _ = 𝔠 := Cardinal.aleph0_power_aleph0

private def eval {A : Type u} (gen : ℕ → Set A) : MeasurableSetCode → Set A
  | .basic i => gen i
  | .empty => ∅
  | .complement c => (eval gen c)ᶜ
  | .countableUnion f => ⋃ i, eval gen (f i)

private theorem eval_measurable {A : Type u} [MeasurableSpace A] (gen : ℕ → Set A)
    (hGen : ∀ i, MeasurableSet (gen i)) (c : MeasurableSetCode) : MeasurableSet (eval gen c) := by
  induction c with
  | basic i => exact hGen i
  | empty => exact MeasurableSet.empty
  | complement c ih => exact ih.compl
  | countableUnion f ih => exact MeasurableSet.iUnion ih

private theorem exists_code_of_measurableSet {A : Type u} [MeasurableSpace A] [CountablyGenerated A]
    {s : Set A} (hs : MeasurableSet s) :
    ∃ c, eval (natGeneratingSequence A) c = s := by
  rw [← generateFrom_natGeneratingSequence A] at hs
  induction s,hs using generateFrom_induction (Set.range (natGeneratingSequence A)) with
  | hC t ht _ =>
    obtain ⟨i,rfl⟩ := ht
    exact ⟨.basic i,rfl⟩
  | empty => exact ⟨.empty,rfl⟩
  | compl t _ ih =>
    obtain ⟨c,rfl⟩ := ih
    exact ⟨.complement c,rfl⟩
  | iUnion t _ ih =>
    choose c hc using ih
    exact ⟨.countableUnion c,by simp only [eval,hc]⟩

end MeasurableSetCode

/-- A countably generated sigma algebra has at most continuum many events. -/
theorem measurableSet_card_le_continuum (A : Type u) [MeasurableSpace A] [CountablyGenerated A] :
    #({s : Set A // MeasurableSet s}) ≤ 𝔠 := by
  let eval (c : ULift.{u} MeasurableSetCode) : {s : Set A // MeasurableSet s} :=
    ⟨MeasurableSetCode.eval (natGeneratingSequence A) c.down,
      MeasurableSetCode.eval_measurable _ (measurableSet_natGeneratingSequence (α := A)) c.down⟩
  have hSurj : Function.Surjective eval := by
    intro s
    obtain ⟨c,hc⟩ := MeasurableSetCode.exists_code_of_measurableSet s.property
    exact ⟨⟨c⟩,Subtype.ext hc⟩
  calc
    _ ≤ #(ULift.{u} MeasurableSetCode) := Cardinal.mk_le_of_surjective hSurj
    _ = Cardinal.lift.{u} #MeasurableSetCode := Cardinal.mk_uLift _
    _ ≤ Cardinal.lift.{u} 𝔠 := Cardinal.lift_le.mpr MeasurableSetCode.cardinal_le_continuum
    _ = 𝔠 := Cardinal.lift_continuum

/-- Measurable functions are determined by their countably many measurable
Boolean coordinate preimages. -/
theorem measurableFunction_card_le_continuum (A : Type u) (B : Type v)
    [MeasurableSpace A] [CountablyGenerated A] [MeasurableSpace B] [CountablySeparated B] :
    #({f : A → B // Measurable f}) ≤ 𝔠 := by
  obtain ⟨inject,hMeas,hInj⟩ := measurable_injection_nat_bool_of_countablySeparated B
  let S := {s : Set A // MeasurableSet s}
  let code (f : {f : A → B // Measurable f}) (i : ℕ) : ULift.{v} S :=
    ⟨⟨{a | inject (f.val a) i = true},
      ((measurable_pi_apply i).comp (hMeas.comp f.property)) (MeasurableSet.singleton true)⟩⟩
  have hCode : Function.Injective code := by
    intro f g he
    apply Subtype.ext
    funext a
    apply hInj
    funext i
    have hSet : {a | inject (f.val a) i = true} = {a | inject (g.val a) i = true} :=
      congrArg (fun s : ULift.{v} S => s.down.val) (congrFun he i)
    have hEq : inject (f.val a) i = true ↔ inject (g.val a) i = true := by
      change a ∈ {a | inject (f.val a) i = true} ↔ a ∈ {a | inject (g.val a) i = true}
      rw [hSet]
    cases hf : inject (f.val a) i <;> cases hg : inject (g.val a) i <;> simp [hf,hg] at hEq ⊢
  have hS : #(ULift.{v} S) ≤ 𝔠 := by
    rw [Cardinal.mk_uLift,← Cardinal.lift_continuum.{v,u},Cardinal.lift_le]
    exact measurableSet_card_le_continuum A
  calc
    _ ≤ #(ℕ → ULift.{v} S) := Cardinal.mk_le_of_injective hCode
    _ = #(ULift.{v} S) ^ ℵ₀ := by rw [Cardinal.mk_arrow]; simp
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hS
    _ = 𝔠 := Cardinal.continuum_power_aleph0

/-- The CH cardinality step of Theorem A.4 for genuine standard Borel spaces. -/
theorem standardBorelFunction_card_le_aleph_one_of_CH (A : Type u) (B : Type v)
    [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁) : #({f : A → B // Measurable f}) ≤ ℵ₁ := by
  rw [← hCH]
  exact measurableFunction_card_le_continuum A B

/-- Under CH, the Borel functions can be assigned distinct positions in the
first uncountable ordinal. Every proper predecessor family is countable. -/
theorem standardBorelFunction_countable_prefix_index_of_CH (A : Type u) (B : Type v)
    [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁) :
    ∃ index : {f : A → B // Measurable f} ↪ (ℵ₁ : Cardinal.{max u v}).ord.ToType,
      ∀ f, Countable {g // index g < index f} := by
  let F := {f : A → B // Measurable f}
  let C := (ℵ₁ : Cardinal.{max u v})
  have hC : #F ≤ #C.ord.ToType := by
    rw [Cardinal.mk_toType,Cardinal.card_ord]
    exact standardBorelFunction_card_le_aleph_one_of_CH A B hCH
  have hIndex : Nonempty (F ↪ C.ord.ToType) :=
    Cardinal.lift_mk_le'.mp (by simpa only [Cardinal.lift_id] using hC)
  obtain ⟨index⟩ := hIndex
  refine ⟨index,fun f => ?_⟩
  have hc : #(Set.Iio (index f)) < C := Cardinal.mk_Iio_toType_ord_lt (c := C) _
  have hcnt : Countable (Set.Iio (index f)) := Cardinal.mk_le_aleph0_iff.mp
    (le_of_not_gt (fun h => not_le_of_gt hc (Cardinal.aleph0_lt_iff_aleph_one_le.mp h)))
  letI := hcnt
  let pull (g : {g // index g < index f}) : Set.Iio (index f) := ⟨index g.val,g.property⟩
  have hPull : Function.Injective pull := fun g g' h =>
    Subtype.ext (index.injective (congrArg (fun g : Set.Iio (index f) => g.val) h))
  exact hPull.countable

end LeanPapers.DirectSums
