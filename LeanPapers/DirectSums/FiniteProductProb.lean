import LeanPapers.DirectSums.ListPAC
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp

/-! Rectangular events in a finite product of uniformly distributed entries. -/

namespace LeanPapers.DirectSums

open scoped BigOperators

noncomputable def finiteProb {X : Type} [Fintype X] (P : X → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card X : ℝ)

theorem finiteProb_nonneg {X : Type} [Fintype X] (P : X → Prop) :
    0 ≤ finiteProb P := by unfold finiteProb; positivity

theorem finiteProb_mono {X : Type} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    finiteProb P ≤ finiteProb Q := by
  classical
  unfold finiteProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card from by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h _ (Finset.mem_filter.mp hx).2⟩)

theorem finiteProb_union_bound {X I : Type} [Fintype X] [Fintype I] (E : I → X → Prop) :
    finiteProb (fun x => ∃ i, E i x) ≤ ∑ i, finiteProb (E i) := by
  classical
  letI : DecidablePred (fun x : X => ∃ i, E i x) := Classical.decPred _
  letI (i : I) : DecidablePred (E i) := Classical.decPred _
  simp only [finiteProb,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_sum]
  exact_mod_cast (show (Finset.univ.filter (fun x => ∃ i, E i x)).card ≤
      ∑ i, (Finset.univ.filter (E i)).card from by
    calc
      _ ≤ (Finset.univ.biUnion (fun i => Finset.univ.filter (E i))).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hi⟩⟩
      _ ≤ _ := Finset.card_biUnion_le)

private noncomputable def splitArray {I J K : Type} (e : J ↪ I) :
    (I → K) ≃ (J → K) × ({i : I // i ∉ Set.range e} → K) := by
  classical
  let other := {i : I // i ∉ Set.range e}
  let restore (p : (J → K) × (other → K)) (i : I) :=
    if h : i ∈ Set.range e then p.1 (Classical.choose h) else p.2 ⟨i,h⟩
  have hfirst (p : (J → K) × (other → K)) (j : J) : restore p (e j) = p.1 j := by
    have h : e j ∈ Set.range e := ⟨j,rfl⟩
    unfold restore
    rw [dif_pos h,e.injective (Classical.choose_spec h)]
  have hsecond (p : (J → K) × (other → K)) (i : other) :
      restore p i.val = p.2 i := by unfold restore; rw [dif_neg i.property]
  refine ⟨fun f => (f ∘ e,fun i => f i.val),restore,fun f => ?_,fun p => ?_⟩
  · funext i
    change restore (f ∘ e,fun j => f j.val) i = f i
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      exact hfirst _ j
    · exact hsecond _ ⟨i,h⟩
  · exact Prod.ext (funext (hfirst p)) (funext (hsecond p))

/-- Specifying arbitrary allowed entries on distinct coordinates gives the
product of their fractions of allowed values. -/
theorem finiteProb_rectangular {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [Nonempty K] (e : J ↪ I) (allowed : J → Finset K) :
    finiteProb (fun f : I → K => ∀ j, f (e j) ∈ allowed j) =
      (∏ j, ((allowed j).card : ℝ)) / (Fintype.card K : ℝ) ^ Fintype.card J := by
  classical
  let other := {i : I // i ∉ Set.range e}
  let R := {f : I → K // ∀ j, f (e j) ∈ allowed j}
  let split := splitArray (K := K) e
  let equiv : R ≃ (∀ j, ↑(allowed j)) × (other → K) := by
    refine ⟨fun x => (fun j => ⟨x.val (e j),x.property j⟩,fun i => x.val i.val),
      fun y => ⟨split.symm (fun j => (y.1 j).val,y.2),?_⟩,?_,?_⟩
    · intro j
      have h := congrFun (congrArg Prod.fst (split.apply_symm_apply
        ((fun j => (y.1 j).val),y.2))) j
      change split.symm (fun j => (y.1 j).val,y.2) (e j) = (y.1 j).val at h
      exact h ▸ (y.1 j).property
    · intro x
      apply Subtype.ext
      exact split.symm_apply_apply x.val
    · intro y
      have h := split.apply_symm_apply ((fun j => (y.1 j).val),y.2)
      exact Prod.ext (funext (fun j => Subtype.ext (congrFun (congrArg Prod.fst h) j)))
        (congrArg (fun t : (J → K) × (other → K) => t.2) h)
  letI : DecidablePred (fun f : I → K => ∀ j, f (e j) ∈ allowed j) := Classical.decPred _
  have ha : ((Finset.univ.filter (fun f : I → K => ∀ j, f (e j) ∈ allowed j)).card : ℝ) =
      (∏ j, ((allowed j).card : ℝ)) * (Fintype.card (other → K) : ℝ) := by
    have h := Fintype.card_congr equiv
    rw [Fintype.card_prod,Fintype.card_pi] at h
    simp only [Fintype.card_coe] at h
    rw [show (Finset.univ.filter (fun f : I → K => ∀ j, f (e j) ∈ allowed j)).card =
      Fintype.card R by
      apply Eq.symm
      apply Fintype.card_of_subtype
      intro f
      simp]
    exact_mod_cast h
  have hb : (Fintype.card (I → K) : ℝ) =
      (Fintype.card K : ℝ) ^ Fintype.card J * (Fintype.card (other → K) : ℝ) := by
    have h := Fintype.card_congr split
    rw [Fintype.card_prod] at h
    rw [Fintype.card_fun (α := J)] at h
    exact_mod_cast h
  have hbpos : (0 : ℝ) < Fintype.card (other → K) := by
    have : Nonempty (other → K) := ⟨fun _ => Classical.arbitrary K⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (other → K))
  unfold finiteProb
  rw [ha,hb,mul_div_mul_right _ _ hbpos.ne']


private theorem sum_finiteProb_mem {X I : Type} [Fintype X] [Fintype I]
    (selected : X → Finset I) :
    ∑ i, finiteProb (fun x => i ∈ selected x) =
      (∑ x, ((selected x).card : ℝ)) / (Fintype.card X : ℝ) := by
  classical
  letI (i : I) : DecidablePred (fun x : X => i ∈ selected x) := Classical.decPred _
  simp only [finiteProb,← Finset.sum_div]
  congr 1
  simp only [Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ext i
  simp

private theorem finiteProb_eq_sum {X : Type} [Fintype X] (P : X → Prop) :
    letI := Classical.decPred P
    finiteProb P = (∑ x, if P x then (1 : ℝ) else 0) / (Fintype.card X : ℝ) := by
  classical
  simp only [finiteProb,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

theorem exists_good_large_selection {X I : Type} [Fintype X] [Nonempty X] [Fintype I]
    (selected : X → Finset I) (bad : X → Prop) {p q : ℝ} {threshold : ℕ}
    (hlarge : ∀ i, p ≤ finiteProb (fun x => i ∈ selected x))
    (hbad : finiteProb bad ≤ q)
    (hnum : (threshold : ℝ) + (Fintype.card I : ℝ)*q < (Fintype.card I : ℝ)*p) :
    ∃ x, ¬bad x ∧ threshold < (selected x).card := by
  classical
  have hn : (0 : ℝ) < Fintype.card X := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  letI : DecidablePred bad := Classical.decPred _
  by_contra! hnGood
  have hpoint (x : X) :
      ((selected x).card : ℝ) ≤ (threshold : ℝ) +
        (Fintype.card I : ℝ) * (if bad x then 1 else 0) := by
    by_cases h : bad x
    · have := Finset.card_le_univ (selected x)
      simp only [if_pos h,mul_one]
      have hc : ((selected x).card : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast this
      linarith [show 0 ≤ (threshold : ℝ) by positivity]
    · simp only [if_neg h,mul_zero,add_zero]
      exact_mod_cast hnGood x h
  have hmean : (∑ x, (selected x).card : ℝ) / (Fintype.card X : ℝ) ≤
      (threshold : ℝ) + (Fintype.card I : ℝ) * q := by
    have hu := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ => hpoint x)) hn.le
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum,add_div,mul_div_cancel_left₀ _ hn.ne',mul_div_assoc,
      ← finiteProb_eq_sum] at hu
    exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left hbad (by positivity)) _)
  have hl := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hlarge i)
  rw [sum_finiteProb_mem,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hl
  exact (not_lt_of_ge (hl.trans hmean)) hnum

end LeanPapers.DirectSums
