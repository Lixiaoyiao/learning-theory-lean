import A4NamedEvaluationCurrying
import A4NamedCircleLabelReadings

/-! The marked-circle experiment's indexed target evaluations, as
actual function graphs, with faithful recovery of the original indices. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers A4CH
open MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def evaluatedAtEmpty {I : Type} (T t x y : Name I) : B I :=
  bSet.pair (bSet.pair t (bSet.pair ∅ x)) y ∈ᴮ markedCircleLabelGraph T ({∅} : Name I)

private def markedEvaluationValue {I : Type} (T k y : Name I) : B I :=
  ⨆ t : Name I, ⨆ x : Name I, (k =ᴮ bSet.pair t x) ⊓ evaluatedAtEmpty T t x y

private theorem markedEvaluationValue_key_ext {I : Type} (T y : Name I) :
    bSet.B_ext (fun k => markedEvaluationValue T k y) := by
  unfold markedEvaluationValue
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const))

private theorem markedEvaluationValue_out_ext {I : Type} (T k : Name I) :
    bSet.B_ext (markedEvaluationValue T k) := by
  unfold markedEvaluationValue evaluatedAtEmpty
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right))

private theorem markedEvaluationValue_pair {I : Type} (T t x y : Name I) :
    markedEvaluationValue T (bSet.pair t x) y = evaluatedAtEmpty T t x y := by
  apply le_antisymm _ (le_iSup_of_le t (le_iSup_of_le x (le_inf bSet.bv_refl le_rfl)))
  apply iSup_le
  intro u
  apply iSup_le
  intro z
  have he := bSet.pair_eq_pair_iff.mp
    (inf_le_left : ((bSet.pair t x =ᴮ bSet.pair u z) ⊓ evaluatedAtEmpty T u z y) ≤ _)
  exact bSet.mem_congr (bSet.bv_symm (bSet.pair_congr (bSet.pair_congr he.1
    (bSet.pair_congr bSet.bv_refl he.2)) bSet.bv_refl)) bSet.bv_refl inf_le_right

/-- Evaluate a tagged target and an input without a training coordinate. -/
def markedCircleEvaluationGraph {I : Type} (T : Name I) : Name I :=
  namedGraphOfValues (bSet.prod (markedCircleTargetCarrier T) (markedCircleInputCarrier I))
    (markedCircleLabelCarrier I) (markedEvaluationValue T)

theorem markedCircleEvaluationGraph_lookup {I : Type} (T t x y : Name I) :
    (bSet.pair (bSet.pair t x) y ∈ᴮ markedCircleEvaluationGraph T) =
      (((t ∈ᴮ markedCircleTargetCarrier T) ⊓ (x ∈ᴮ markedCircleInputCarrier I)) ⊓
        (y ∈ᴮ markedCircleLabelCarrier I)) ⊓ evaluatedAtEmpty T t x y := by
  unfold markedCircleEvaluationGraph
  rw [namedGraphOfValues_mem _ _ _ (markedEvaluationValue_key_ext T) (markedEvaluationValue_out_ext T),
    markedEvaluationValue_pair]
  have he : (bSet.pair t x ∈ᴮ bSet.prod (markedCircleTargetCarrier T) (markedCircleInputCarrier I)) =
      ((t ∈ᴮ markedCircleTargetCarrier T) ⊓ (x ∈ᴮ markedCircleInputCarrier I)) :=
    le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
      (bSet.prod_mem inf_le_left inf_le_right)
  rw [he]

theorem markedCircleEvaluationGraph_is_function {I : Type} (T : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    (⊤ : B I) ≤ bSet.is_function
      (bSet.prod (markedCircleTargetCarrier T) (markedCircleInputCarrier I)) (markedCircleLabelCarrier I)
      (markedCircleEvaluationGraph T) := by
  unfold markedCircleEvaluationGraph
  apply namedGraphOfValues_is_function _ _ _ (markedEvaluationValue_key_ext T) (markedEvaluationValue_out_ext T)
  · intro k
    let D := (⊤ : B I) ⊓ (k ∈ᴮ bSet.prod (markedCircleTargetCarrier T) (markedCircleInputCarrier I))
    obtain ⟨t,ht,x,hx,he⟩ := bSet.mem_prod_iff₂.mp (inf_le_right : D ≤ _)
    have h := markedCircleLabelGraph_total T ({∅} : Name I) hT t ∅ x ht
      (bSet.mem_singleton_of_eq bSet.bv_refl) hx
    refine (le_inf he h).trans ?_
    rw [inf_iSup_eq']
    exact iSup_le fun y => le_iSup_of_le y (le_inf (inf_le_right.trans inf_le_left)
      (le_iSup_of_le t (le_iSup_of_le x (le_inf inf_le_left (inf_le_right.trans inf_le_right)))))
  · intro D k y z hD hk hy hz
    obtain ⟨t,_,x,_,he⟩ := bSet.mem_prod_iff₂.mp hk
    have transfer (w : Name I) (hw : D ≤ markedEvaluationValue T k w) : D ≤ evaluatedAtEmpty T t x w :=
      ((le_inf he hw).trans (markedEvaluationValue_key_ext T w k (bSet.pair t x))).trans_eq
        (markedEvaluationValue_pair T t x w)
    exact bSet.eq_of_is_func_of_eq (hD.trans (markedCircleLabelGraph_is_func T ({∅} : Name I))) bSet.bv_refl
      (transfer y hy) (transfer z hz)

/-- Currying the marked evaluation graph gives actual concepts, with the
same value on each test input as the original tagged experiment. -/
def markedCircleFunctionalTargets {I : Type} (T : Name I) : Name I :=
  namedCurriedEvaluationTargets (markedCircleTargetCarrier T) (markedCircleInputCarrier I)
    (markedCircleLabelCarrier I) (markedCircleEvaluationGraph T)

def markedCircleTargetFunction {I : Type} (T t : Name I) : Name I :=
  namedEvaluationFiber (markedCircleInputCarrier I) (markedCircleLabelCarrier I)
    (markedCircleEvaluationGraph T) t

theorem markedCircleTargetFunction_mem {I : Type} {Γ : B I} (T t : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T) :
    Γ ≤ markedCircleTargetFunction T t ∈ᴮ markedCircleFunctionalTargets T :=
  namedCurriedEvaluationTargets_mem _ _ _ _ _ (le_top.trans (markedCircleEvaluationGraph_is_function T hT)) ht

theorem markedCircleFunctionalTargets_exists_index {I : Type} {Γ : B I} (T f : Name I)
    (hf : Γ ≤ f ∈ᴮ markedCircleFunctionalTargets T) :
    ∃ t, (Γ ≤ t ∈ᴮ markedCircleTargetCarrier T) ∧ Γ ≤ f =ᴮ markedCircleTargetFunction T t :=
  namedCurriedEvaluationTargets_exists_index _ _ _ _ _ hf

theorem markedCircleFunctionalTargets_nonempty {I : Type} (T : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    (⊤ : B I) ≤ bSet.exists_mem (markedCircleFunctionalTargets T) := by
  let t : Name I := tagged 1 (namedCircleParam (fun _ : Sample I => (0 : G)) measurable_const)
  have h : (⊤ : B I) ≤ t ∈ᴮ markedCircleTargetCarrier T := translationTarget_mem T _ (namedCircleParam_mem _ _)
  exact le_iSup_of_le (markedCircleTargetFunction T t) (markedCircleTargetFunction_mem T t hT h)

theorem markedCircleFunctionalTargets_subset {I : Type} {Γ : B I} (T : Name I) :
    Γ ≤ markedCircleFunctionalTargets T ⊆ᴮ bSet.functions (markedCircleInputCarrier I) (markedCircleLabelCarrier I) :=
  namedCurriedEvaluationTargets_subset_functions _ _ _ _

theorem markedCircleTargetFunction_eval {I : Type} {Γ : B I} (T S t s x y : Name I)
    (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T) (hs : Γ ≤ s ∈ᴮ S)
    (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I) (hy : Γ ≤ y ∈ᴮ markedCircleLabelCarrier I) :
    Γ ⊓ (bSet.pair x y ∈ᴮ markedCircleTargetFunction T t) =
      Γ ⊓ (bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ markedCircleLabelGraph T S) := by
  unfold markedCircleTargetFunction
  rw [namedCurriedEvaluationTargets_eval _ _ _ _ _ _ _ hx hy bSet.bv_refl,markedCircleEvaluationGraph_lookup]
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    exact markedCircleLabelGraph_changeContext T ({∅} : Name I) T S t ∅ x y s
      (inf_le_right.trans inf_le_right) (inf_le_left.trans ht) (inf_le_left.trans hs)
  · refine le_inf inf_le_left (le_inf (le_inf (le_inf (inf_le_left.trans ht) (inf_le_left.trans hx))
      (inf_le_left.trans hy)) ?_)
    exact markedCircleLabelGraph_changeContext T S T ({∅} : Name I) t s x y ∅
      inf_le_right (inf_le_left.trans ht) (bSet.mem_singleton_of_eq bSet.bv_refl)

private def markerReadout : Fin 2 × G → Label := fun a => nativeCircleLabel (a,(1,0))

private theorem markerReadout_injective : Function.Injective markerReadout := by
  rintro ⟨k,p⟩ ⟨j,q⟩ h
  have hp : p = q := by
    simpa [markerReadout,nativeCircleLabel,labelPoint] using congrArg Prod.snd h
  have hk : k = j := by
    fin_cases k <;> fin_cases j <;> first | rfl |
      simpa [markerReadout,nativeCircleLabel,labelTag] using congrArg Prod.fst h
  exact Prod.ext hk hp

set_option maxHeartbeats 1600000 in
/-- The marker query identifies the original target even in the internal
model, so currying loses no targets and adds no new ones. -/
theorem markedCircleTargetFunction_injective {I : Type} {Γ : B I} (T t u : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T) (hu : Γ ≤ u ∈ᴮ markedCircleTargetCarrier T)
    (he : Γ ≤ markedCircleTargetFunction T t =ᴮ markedCircleTargetFunction T u) :
    Γ ≤ t =ᴮ u := by
  obtain ⟨f,hf,hft⟩ := namedCircleTarget_reading T t hT ht
  obtain ⟨g,hg,hgu⟩ := namedCircleTarget_reading T u hT hu
  let x := namedCircleDatum (fun _ : Sample I => ((1,0) : Input)) measurable_const
  let S : Name I := {∅}
  have hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I := le_top.trans (namedCircleDatum_mem _ _)
  have hs : Γ ≤ (∅ : Name I) ∈ᴮ S := bSet.mem_singleton_of_eq bSet.bv_refl
  have hM (d : Sample I → Fin 2 × G) (hd : Measurable d) : Measurable (markerReadout ∘ d) :=
    nativeCircleLabel_measurable.comp (hd.prodMk measurable_const)
  let a := namedCircleDatum (markerReadout ∘ f) (hM f hf)
  let b := namedCircleDatum (markerReadout ∘ g) (hM g hg)
  have hRow (v : Name I) (d : Sample I → Fin 2 × G) (hd : Measurable d)
      (hv : Γ ≤ v ∈ᴮ markedCircleTargetCarrier T) (hv' : Γ ≤ v =ᴮ namedCircleDatum d hd) :
      Γ ≤ bSet.pair x (namedCircleDatum (markerReadout ∘ d) (hM d hd)) ∈ᴮ markedCircleTargetFunction T v := by
    have hOut := (le_top.trans (namedCircleDatum_mem (markerReadout ∘ d) (hM d hd)) :
      Γ ≤ namedCircleDatum (markerReadout ∘ d) (hM d hd) ∈ᴮ markedCircleLabelCarrier I)
    have hm := markedCircleLabelGraph_measured_value T S ∅ d (fun _ => (1,0)) hd measurable_const
      (bSet.mem_congr hv' bSet.bv_refl hv) hs
    have hEval := markedCircleTargetFunction_eval T S v ∅ x
      (namedCircleDatum (markerReadout ∘ d) (hM d hd)) hv hs hx hOut
    exact ((le_inf le_rfl (bSet.mem_congr
      (bSet.pair_congr (bSet.pair_congr (bSet.bv_symm hv') bSet.bv_refl) bSet.bv_refl) bSet.bv_refl hm)).trans_eq
      hEval.symm).trans inf_le_right
  have hA : Γ ≤ bSet.pair x a ∈ᴮ markedCircleTargetFunction T u :=
    bSet.mem_congr bSet.bv_refl he (hRow t f hf ht hft)
  have hFun := namedEvaluationFiber_is_function (markedCircleTargetCarrier T) (markedCircleInputCarrier I)
    (markedCircleLabelCarrier I) (markedCircleEvaluationGraph T) u
    (le_top.trans (markedCircleEvaluationGraph_is_function T hT)) hu
  have hEq : Γ ≤ a =ᴮ b :=
    bSet.eq_of_is_func_of_eq (hFun.trans (inf_le_left.trans inf_le_left)) bSet.bv_refl hA (hRow u g hg hu hgu)
  have heq : Γ ≤ namedCircleDatum f hf =ᴮ namedCircleDatum g hg := by
    unfold a b at hEq
    rw [namedCircleDatum_equality] at hEq ⊢
    apply hEq.trans
    exact (ofSet_le_iff _ _).mpr (ae_of_all _ fun ω h => markerReadout_injective h)
  exact bSet.bv_trans hft (bSet.bv_trans heq (bSet.bv_symm hgu))

#print axioms markedCircleEvaluationGraph_is_function
#print axioms markedCircleTargetFunction_eval
#print axioms markedCircleTargetFunction_injective

end A4MarkedCircle

