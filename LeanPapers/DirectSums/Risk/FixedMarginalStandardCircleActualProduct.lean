import LeanPapers.DirectSums.Risk.FixedMarginalStandardCirclePrefixProduct
import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleRecoveryLaw

/-! Implement the shared-prefix rule on actual iid labeled samples. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
local instance {n : ℕ} (xs : Fin (n+1) → Input) : Decidable (identifies xs) := Classical.propDecidable _

private def observedCircle {n : ℕ} (S : Records n) : Option (G × G) := by
  classical
  exact if h : ∃ i, (S i).1.1 = 2 then some ((S h.choose).1.2,(S h.choose).2.2) else none

private def recognizedCircle {n : ℕ} (T : Set G) (S : Records n) : Option (Target T) := by
  classical
  exact if identifies (fun i => (S i).1) then
    if h : ∃ t : Target T, markerLabel t = recoveryPrediction T S marker then some h.choose else none
  else none

def circleSignal {n : ℕ} (T : Set G) (S : Records n) : Signal T :=
  ⟨recognizedCircle T S,observedCircle S⟩

abbrev ProductTrain (r n : ℕ) := Fin r → Fin (n+1) → Input

def productRecords {r n : ℕ} {T : Set G} (h : Fin r → Target T)
    (xs : ProductTrain r n) (i : Fin r) (j : Fin (n+1)) : Input × Label :=
  (xs i j,targetLabel (h i) (xs i j))

def productPrediction {r n : ℕ} {T : Set G} (e : PrefixOrder T)
    (S : Fin r → Records n) (test : Fin r → Input) (i : Fin r) : Label :=
  prefixPrediction e (fun j => circleSignal T (S j)) i (test i)

theorem circleSignal_labeled_identified {T : Set G} {n : ℕ}
    (h : Target T) (xs : Fin (n+1) → Input) :
    (circleSignal T (fun i => (xs i,targetLabel h (xs i)))).identified =
      (if identifies xs then some h else none) := by
  classical
  change recognizedCircle T (fun i => (xs i,targetLabel h (xs i))) = _
  by_cases hi : identifies xs
  · have hp : recoveryPrediction T (fun i => (xs i,targetLabel h (xs i))) marker = markerLabel h := by
      simp [recoveryPrediction_labeled,hi]
    have he : ∃ t : Target T, markerLabel t =
        recoveryPrediction T (fun i => (xs i,targetLabel h (xs i))) marker := ⟨h,hp.symm⟩
    have hc : he.choose = h := markerLabel_injective (he.choose_spec.trans hp)
    simp only [recognizedCircle,if_pos hi,dif_pos he,hc]
  · simp only [recognizedCircle,if_neg hi]

theorem circleSignal_labeled_record {T : Set G} {n : ℕ}
    (h : Target T) (xs : Fin (n+1) → Input) {x y : G}
    (hr : (circleSignal T (fun i => (xs i,targetLabel h (xs i)))).record = some (x,y)) :
    ∃ j, (xs j).1 = 2 ∧ x = (xs j).2 ∧ y = ordinaryLabel h x := by
  classical
  by_cases he : ∃ j, (xs j).1 = 2
  · have hm := he.choose_spec
    have hp : ((xs he.choose).2,ordinaryLabel h (xs he.choose).2) = (x,y) := by
      simpa only [circleSignal,observedCircle,dif_pos he,targetLabel,hm,
        show ¬ (2 : Fin 3) = 0 by decide,show ¬ (2 : Fin 3) = 1 by decide,if_false,Option.some.injEq] using hr
    exact ⟨he.choose,hm,(congrArg Prod.fst hp).symm,
      (congrArg Prod.snd hp).symm.trans (congrArg (ordinaryLabel h) (congrArg Prod.fst hp))⟩
  · simp only [circleSignal,observedCircle,dif_neg he,reduceCtorEq] at hr

theorem circleSignal_labeled_record_none_iff {T : Set G} {n : ℕ}
    (h : Target T) (xs : Fin (n+1) → Input) :
    (circleSignal T (fun i => (xs i,targetLabel h (xs i)))).record = none ↔
      ¬ ∃ i, (xs i).1 = 2 := by
  classical
  by_cases he : ∃ i, (xs i).1 = 2 <;> simp [circleSignal,observedCircle,he]

theorem circleSignal_realizes {T : Set G} {n : ℕ} (h : Target T) (xs : Fin (n+1) → Input) :
    (circleSignal T (fun i => (xs i,targetLabel h (xs i)))).Realizes h := by
  classical
  constructor
  · intro k hk
    rw [circleSignal_labeled_identified] at hk
    by_cases hi : identifies xs <;> simp_all
  · intro x y hr
    obtain ⟨_,_,_,hy⟩ := circleSignal_labeled_record h xs hr
    exact hy

private theorem circleSignal_has_record {T : Set G} {n : ℕ} (h : Target T) (xs : Fin (n+1) → Input)
    (hs : ∀ j, xs j = anchor ∨ (xs j).1 = 1 ∨ (xs j).1 = 2)
    (ha : xs ∉ allAnchors n) :
    let o := circleSignal T (fun i => (xs i,targetLabel h (xs i)))
    o.identified.isSome ∨ o.record.isSome := by
  classical
  by_cases hi : identifies xs
  · exact Or.inl (by simp only [circleSignal_labeled_identified,if_pos hi,Option.isSome_some])
  · apply Or.inr
    have he : ∃ j, (xs j).1 = 2 := by
      by_contra! hz
      apply ha
      apply allAnchors_mem.mpr
      intro j
      exact (hs j).resolve_right (fun hOther =>
        hOther.elim (fun hm => hi (Or.inl ⟨j,hm⟩)) (hz j))
    simp only [circleSignal,observedCircle,dif_pos he,Option.isSome_some]

private theorem translated_label_avoids_measure (a : Weights) {T : Set G} {r : ℕ}
    (e : PrefixOrder T) (he : ∀ t : T, haar (orderedPrefix e t) = 0)
    (h : Fin r → Target T) (s : G) :
    ∀ᵐ x ∂inputLaw a, x.1 = 2 → x.2+s ∉ truePrefix e h := by
  classical
  apply ae_iff.mpr
  let E : Set Input := {x | x.1 = 2 ∧ x.2+s ∈ truePrefix e h}
  have hNull : haar (ordinary ⁻¹' E) = 0 := by
    have hh := ae_iff.mp (truePrefix_translation_ae_avoid e he h s)
    have hEq : ordinary ⁻¹' E = {x : G | ¬x+s ∉ truePrefix e h} := by
      ext x
      simp [ordinary,E]
    rwa [hEq]
  have heq : {x : Input | ¬(x.1 = 2 → x.2+s ∉ truePrefix e h)} = E := by
    ext x
    simp [E]
  rw [heq,inputLaw,Measure.add_apply,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.smul_apply,ordinary_embedding.map_apply,hNull]
  simp [Measure.dirac_apply,E,anchor,marker]

abbrev productTrainLaw (a : Weights) (r n : ℕ) : Measure (ProductTrain r n) :=
  Measure.pi (fun _ : Fin r => Measure.pi (fun _ : Fin (n+1) => inputLaw a))

theorem fixed_translation_avoid_ae (a : Weights) {T : Set G} {r n : ℕ}
    (e : PrefixOrder T) (he : ∀ t : T, haar (orderedPrefix e t) = 0)
    (h : Fin r → Target T) :
    ∀ᵐ xs ∂productTrainLaw a r n, ∀ i j s, h i = .inr s →
      (xs i j).1 = 2 → (xs i j).2+s ∉ truePrefix e h := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  cases hi : h i with
  | inl t =>
    filter_upwards with xs
    intro s hs
    cases hs
  | inr s =>
    have hMP : MeasurePreserving (fun xs : ProductTrain r n => xs i j)
        (productTrainLaw a r n) (inputLaw a) :=
      (measurePreserving_eval (μ := fun _ : Fin (n+1) => inputLaw a) j).comp
        (measurePreserving_eval (μ := fun _ : Fin r => Measure.pi fun _ : Fin (n+1) => inputLaw a) i)
    have hz := hMP.quasiMeasurePreserving.ae (translated_label_avoids_measure a e he h s)
    filter_upwards [hz] with xs hx s' hs
    exact (Sum.inr.inj hs) ▸ hx

set_option maxHeartbeats 400000 in
/-- Almost sure success on the good training event, as a statement about
the actual product-rule prediction on every possible test tuple. -/
theorem productPrediction_ae_good_input (a : Weights) {T : Set G} {r n : ℕ}
    (e : PrefixOrder T) (he : ∀ t : T, haar (orderedPrefix e t) = 0)
    (h : Fin r → Target T) :
    ∀ᵐ xs ∂productTrainLaw a r n,
      (∀ i j, xs i j = anchor ∨ (xs i j).1 = 1 ∨ (xs i j).1 = 2) →
      (∀ i, xs i ∉ allAnchors n) →
      (∀ i t, h i = .inl t →
        t.val ∈ sharedPrefix e (fun j => circleSignal T (productRecords h xs j))) →
      ∀ z, productPrediction e (productRecords h xs) z = fun i => targetLabel (h i) (z i) := by
  filter_upwards [fixed_translation_avoid_ae a (n := n) e he h] with xs hx hs ha hc z
  let o (i : Fin r) := circleSignal T (productRecords h xs i)
  apply prefixPrediction_correct_of_coverage e o h
    (fun i => circleSignal_realizes (h i) (xs i))
    (fun i => circleSignal_has_record (h i) (xs i) (hs i) (ha i)) hc
  intro i s x y hi hr
  obtain ⟨j,hj,hxj,hy⟩ := circleSignal_labeled_record (h i) (xs i) hr
  simpa only [hy,hi,ordinaryLabel,hxj] using hx i j s hi hj

end

end LeanPapers.DirectSums.Risk.StandardCircle

