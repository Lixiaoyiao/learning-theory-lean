import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleLower

/-! The shared-prefix recovery rule for the standard Borel product experiment. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- A task's identified target or an ordinary record that may leave it
ambiguous. -/
structure Signal (T : Set G) where
  identified : Option (Target T)
  record : Option (G × G)

def Signal.Realizes {T : Set G} (o : Signal T) (h : Target T) : Prop :=
  (∀ k, o.identified = some k → k = h) ∧
  ∀ x y, o.record = some (x,y) → y = ordinaryLabel h x

abbrev PrefixOrder (T : Set G) := T ≃ (nullIdealUniformity haar).ord.ToType

private def targetPrefix {T : Set G} (e : PrefixOrder T) : Option (Target T) → Set G
  | some (.inl t) => orderedPrefix e t
  | _ => ∅

def sharedPrefix {T : Set G} {r : ℕ} (e : PrefixOrder T) (o : Fin r → Signal T) : Set G :=
  ⋃ i, targetPrefix e (o i).identified

/-- An upper envelope of the possible shared prefixes under fixed targets. -/
def truePrefix {T : Set G} {r : ℕ} (e : PrefixOrder T) (h : Fin r → Target T) : Set G :=
  sharedPrefix e (fun i => ⟨some (h i),none⟩)

private theorem targetPrefix_subset {T : Set G} (e : PrefixOrder T) (t : Option (Target T)) :
    targetPrefix e t ⊆ T := by
  cases t with
  | none => exact empty_subset _
  | some k =>
    cases k with
    | inl a =>
      rintro _ ⟨u,_,rfl⟩
      exact (e.symm u).property
    | inr s => exact empty_subset _

theorem sharedPrefix_subset {T : Set G} {r : ℕ} (e : PrefixOrder T) (o : Fin r → Signal T) :
    sharedPrefix e o ⊆ T :=
  Set.iUnion_subset (fun i => targetPrefix_subset e (o i).identified)

theorem sharedPrefix_subset_truePrefix {T : Set G} {r : ℕ}
    (e : PrefixOrder T) (o : Fin r → Signal T) (h : Fin r → Target T)
    (hFit : ∀ i, (o i).Realizes (h i)) : sharedPrefix e o ⊆ truePrefix e h := by
  apply Set.iUnion_mono
  intro i
  change targetPrefix e (o i).identified ⊆ targetPrefix e (some (h i))
  cases hi : (o i).identified with
  | none => exact empty_subset _
  | some t =>
    rw [(hFit i).1 _ hi]

theorem sharedPrefix_null {T : Set G} {r : ℕ} (e : PrefixOrder T)
    (he : ∀ t : T, haar (orderedPrefix e t) = 0) (o : Fin r → Signal T) :
    haar (sharedPrefix e o) = 0 := by
  apply measure_iUnion_null
  intro i
  cases hi : (o i).identified with
  | none => simp [targetPrefix]
  | some t =>
    cases t with
    | inl t => exact he t
    | inr s => simp [targetPrefix]

/-- If a largest true constant target was identified, the signal prefix
contains every true constant target. -/
theorem sharedPrefix_contains_of_identified_maximum {T : Set G} {r : ℕ} (e : PrefixOrder T)
    {o : Fin r → Signal T} {h : Fin r → Target T} {t : T}
    (hId : ∃ i, (o i).identified = some (.inl t))
    (hMax : ∀ i u, h i = .inl u → e u ≤ e t) :
    ∀ i u, h i = .inl u → u.val ∈ sharedPrefix e o := by
  obtain ⟨j,hj⟩ := hId
  intro i u hu
  apply mem_iUnion.mpr
  refine ⟨j,?_⟩
  rw [hj]
  exact ⟨e u,hMax i u hu,congrArg Subtype.val (e.symm_apply_apply u)⟩

/-- Haar almost every ordinary translated label avoids the fixed true
prefix envelope. -/
theorem truePrefix_translation_ae_avoid {T : Set G} {r : ℕ} (e : PrefixOrder T)
    (he : ∀ t : T, haar (orderedPrefix e t) = 0) (h : Fin r → Target T) (s : G) :
    ∀ᵐ x ∂haar, x+s ∉ truePrefix e h := by
  have hZero : haar (truePrefix e h) = 0 :=
    sharedPrefix_null e he (fun i => ⟨some (h i),none⟩)
  have hMP : MeasurePreserving (fun x : G => x-(-s)) haar haar :=
    measurePreserving_sub_right haar (-s)
  apply ae_iff.mpr
  have hEq : {x : G | ¬ x+s ∉ truePrefix e h} =
      (fun x : G => x-(-s)) ⁻¹' truePrefix e h := by
    ext x
    simp only [Set.mem_setOf_eq,not_not,Set.mem_preimage,sub_neg_eq_add]
  rw [hEq,hMP.measure_preimage (NullMeasurableSet.of_null hZero),hZero]

/-- Identified columns use their identified target. Other columns use a
translation unless their observed label falls within a shared prefix. -/
def prefixPrediction {T : Set G} {r : ℕ} (e : PrefixOrder T) (o : Fin r → Signal T)
    (i : Fin r) (z : Input) : Label := by
  classical
  exact match (o i).identified with
    | some h => targetLabel h z
    | none => match (o i).record with
      | none => (0,0)
      | some (x,y) => if hy : y ∈ sharedPrefix e o then
          targetLabel (.inl ⟨y,sharedPrefix_subset e o hy⟩) z
        else targetLabel (T := T) (.inr (y-x)) z

/-- Pointwise simultaneous recovery on the good event of Appendix A.4. -/
theorem prefixPrediction_correct_of_coverage {T : Set G} {r : ℕ} (e : PrefixOrder T)
    (o : Fin r → Signal T) (h : Fin r → Target T) (hFit : ∀ i, (o i).Realizes (h i))
    (hRecord : ∀ i, (o i).identified.isSome ∨ (o i).record.isSome)
    (hConst : ∀ i (t : T), h i = .inl t → t.val ∈ sharedPrefix e o)
    (hTrans : ∀ i s x y, h i = .inr s → (o i).record = some (x,y) → y ∉ truePrefix e h)
    (test : Fin r → Input) :
    (fun i => prefixPrediction e o i (test i)) = fun i => targetLabel (h i) (test i) := by
  classical
  funext i
  cases hi : (o i).identified with
  | some k => simp [prefixPrediction,hi,(hFit i).1 _ hi]
  | none =>
    cases hr : (o i).record with
    | none => simpa [hi,hr] using hRecord i
    | some p =>
      obtain ⟨x,y⟩ := p
      have hY := (hFit i).2 x y hr
      cases hh : h i with
      | inl t =>
        have hyt : y = t.val := by simpa only [hh,ordinaryLabel] using hY
        have hMem := hConst i t hh
        rw [hyt] at hr
        simp [prefixPrediction,hi,hr,hMem]
      | inr s =>
        have hOutside : y ∉ sharedPrefix e o := fun hy =>
          hTrans i s x y hh hr (sharedPrefix_subset_truePrefix e o h hFit hy)
        have hys : y-x = s := by
          simpa [hh,ordinaryLabel] using congrArg (fun z : G => z-x) hY
        simp [prefixPrediction,hi,hr,hOutside,hys]

end

end LeanPapers.DirectSums.Risk.StandardCircle

