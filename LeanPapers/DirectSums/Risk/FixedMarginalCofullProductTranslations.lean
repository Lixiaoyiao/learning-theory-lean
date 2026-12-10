import LeanPapers.DirectSums.Risk.FixedMarginalCofullProductUpper

/-! The prefix learner when every target is a translation. -/

namespace LeanPapers.DirectSums.Risk.CofullMarker

open Set MeasureTheory
open scoped ENNReal

noncomputable section

local instance : MeasurableSpace G := fixedMarginalCofullIdeal.space

/-- For a vector of translations, every marker or first ordinary record
identifies its own coordinate, so the prefix learner is always correct. -/
theorem prefixProductPrediction_all_translations {r n : ℕ}
    (targets : Fin r → Target) (x : Fin r × Fin (n+1) → Point)
    (hTr : ∀ j, ∃ s, targets j = .inr s) :
    ∀ j q, prefixProductPrediction (trainingColumns targets (fun j i => x (j,i))) j q =
      targetLabel (targets j) q := by
  classical
  let S := trainingColumns targets (fun j i => x (j,i))
  let Found (j : Fin r) : Option Target :=
    if h : ∃ i t, (S j i).2 = .inr t then some h.choose_spec.choose else none
  have hNamed (j : Fin r) (t : Target) (h : Found j = some t) : t = targets j := by
    unfold Found at h
    split at h
    · rename_i e
      have hEq := Option.some.inj h
      have he : targetLabel (targets j) (x (j,e.choose)) = Sum.inr t :=
        e.choose_spec.choose_spec.trans (congrArg Sum.inr hEq)
      cases hx : x (j,e.choose) with
      | inl u =>
        have h' := (congrArg (targetLabel (targets j)) hx).symm.trans he
        exact False.elim (Sum.inl_ne_inr h')
      | inr a =>
        have h' := (congrArg (targetLabel (targets j)) hx).symm.trans he
        exact (Sum.inr.inj h').symm
    · cases h
  have hEmpty : observedConstantPrefixes S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨j,t,hm,_⟩
    obtain ⟨s,hs⟩ := hTr j
    exact Sum.inl_ne_inr ((hNamed j (.inl t) hm).trans hs)
  intro j q
  change prefixProductPrediction S j q = targetLabel (targets j) q
  unfold prefixProductPrediction
  change (match Found j with
    | some t => targetLabel t
    | none =>
      match S j 0 with
      | (.inl x,.inl y) =>
        if h : y ∈ cofullConstantTargets CofullK CofullL ∧ y ∈ observedConstantPrefixes S then
          targetLabel (.inl ⟨y,h.1⟩)
        else targetLabel (.inr (y-x))
      | _ => targetLabel (.inr 0)) q = targetLabel (targets j) q
  cases hm : Found j with
  | some t =>
    change targetLabel t q = _
    rw [hNamed j t hm]
  | none =>
    obtain ⟨s,hs⟩ := hTr j
    have hOrd : ∃ u, x (j,0) = .inl u := by
      cases hq : x (j,0) with
      | inl u => exact ⟨u,rfl⟩
      | inr a =>
        have hMarker : ∃ i t, (S j i).2 = .inr t := by
          refine ⟨0,targets j,?_⟩
          simp [S,trainingColumns,trainingRecord,hq,targetLabel]
        unfold Found at hm
        rw [dif_pos hMarker] at hm
        cases hm
    obtain ⟨u,hu⟩ := hOrd
    have hFirst : S j 0 = (.inl u,.inl (u+s)) := by
      simp [S,trainingColumns,trainingRecord,hs,hu,targetLabel,ordinaryLabel]
    rw [hFirst]
    have hSub : u+s-u = s := by rw [add_comm u s,add_sub_cancel_right]
    simp [hEmpty,hSub,hs]

/-- The integrated product risk is zero when all targets are translations. -/
theorem prefixProduct_error_all_translations {r n : ℕ}
    (targets : Fin r → Target) (hTr : ∀ j, ∃ s, targets j = .inr s) :
    ∫⁻ x, prefixProductTestError targets x ∂markedProductTrain r (n+1) = 0 := by
  have leaf (x : Fin r × Fin (n+1) → Point) : prefixProductTestError targets x = 0 := by
    have he := prefixProductPrediction_all_translations targets x hTr
    have hSame : {q : Fin r → Point |
        (fun j => prefixProductPrediction (trainingColumns targets (fun j i => x (j,i))) j (q j)) ≠
          (fun j => targetLabel (targets j) (q j))} = ∅ := by
      ext q
      simp [funext (fun j => he j (q j))]
    rw [prefixProductTestError,hSame,measure_empty]
  simp_rw [leaf,lintegral_zero]

private theorem constantPrecedes_total (a b : ConstantTarget) :
    constantPrecedes a b ∨ constantPrecedes b a := by
  unfold constantPrecedes
  exact le_total _ _

private theorem constantPrecedes_trans {a b c : ConstantTarget}
    (hab : constantPrecedes a b) (hbc : constantPrecedes b c) : constantPrecedes a c := by
  unfold constantPrecedes at *
  exact le_trans hab hbc

private theorem finite_constant_maximum (S : Finset ConstantTarget) (hS : S.Nonempty) :
    ∃ t ∈ S, ∀ u ∈ S, constantPrecedes u t := by
  classical
  induction S using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert a S ha ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨t,ht,hMax⟩ := ih hne
      rcases constantPrecedes_total a t with hat | hta
      · refine ⟨t,Finset.mem_insert_of_mem ht,fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hat
        · exact hMax u hu
      · refine ⟨a,Finset.mem_insert_self _ _,fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact le_rfl
        · exact constantPrecedes_trans (hMax u hu) hta
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst S
      refine ⟨a,Finset.mem_insert_self _ _,fun u hu => ?_⟩
      obtain rfl : u = a := Finset.mem_singleton.mp hu
      exact le_rfl

/-- The prefix rule has whole-vector expected test error at most
(2^{-n}) under the actual marked iid law for every target vector. -/
theorem prefixProduct_upper {r n : ℕ} (targets : Fin r → Target) :
    ∫⁻ x, prefixProductTestError targets x ∂markedProductTrain r (n+1) ≤
      (1/2 : ℝ≥0∞)^(n+1) := by
  classical
  let S := (Finset.univ : Finset (Fin r)).biUnion (fun j => match targets j with
    | .inl t => {t}
    | .inr _ => ∅)
  have hMem (t : ConstantTarget) : t ∈ S ↔ ∃ j, targets j = .inl t := by
    constructor
    · intro ht
      obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp ht
      refine ⟨j,?_⟩
      cases he : targets j with
      | inl u =>
        rw [he] at h
        rw [Finset.mem_singleton.mp h]
      | inr s =>
        rw [he] at h
        simp at h
    · rintro ⟨j,h⟩
      refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩
      rw [h]
      exact Finset.mem_singleton_self _
  by_cases h : S.Nonempty
  · obtain ⟨t₀,ht₀,hMax⟩ := finite_constant_maximum S h
    obtain ⟨j₀,h₀⟩ := (hMem t₀).mp ht₀
    exact prefixProduct_upper_of_dominant targets h₀
      (fun j t hj => hMax t ((hMem t).mpr ⟨j,hj⟩))
  · have hTr (j : Fin r) : ∃ s, targets j = .inr s := by
      cases he : targets j with
      | inl t => exact False.elim (h ⟨t,(hMem t).mpr ⟨j,he⟩⟩)
      | inr s => exact ⟨s,rfl⟩
    rw [prefixProduct_error_all_translations targets hTr]
    exact zero_le _


end

end LeanPapers.DirectSums.Risk.CofullMarker
