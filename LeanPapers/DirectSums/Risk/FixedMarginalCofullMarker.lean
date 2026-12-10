import LeanPapers.DirectSums.Risk.FixedMarginalCofullLoss
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The marked fixed marginal, true concepts and the single-task
prediction rule from Appendix A.1. -/

namespace LeanPapers.DirectSums.Risk.CofullMarker

open Set MeasureTheory
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 600000

abbrev G := CofullK × CofullL
abbrev Point := G ⊕ Unit
abbrev Target := cofullConstantTargets CofullK CofullL ⊕ G
abbrev Label := G ⊕ Target
abbrev Record := Point × Label

local instance : MeasurableSpace G := fixedMarginalCofullIdeal.space
local instance : MeasurableSpace Target := ⊤

/-- A label on the ordinary part of the input space. -/
def ordinaryLabel (t : Target) (x : G) : G :=
  match t with
  | .inl t => t.val
  | .inr s => x+s

/-- The marker label names the entire target. -/
def targetLabel (t : Target) : Point → Label
  | .inl x => .inl (ordinaryLabel t x)
  | .inr _ => .inr t

theorem targetLabel_measurable (t : Target) : Measurable (targetLabel t) := by
  apply Measurable.sumElim
  · cases t with
    | inl t =>
      change Measurable (fun _ : G => (Sum.inl t.val : Label))
      exact measurable_const
    | inr s => exact measurable_inl.comp (cofullSection_measurable_translate cofullL_large s)
  · exact measurable_const

/-- The fixed input marginal assigns half its mass to the ordinary
cofull distribution and half to the marker. -/
noncomputable def marginal : Measure Point :=
  ((1/2 : ℝ≥0∞) • Measure.map Sum.inl fixedMarginalCofullIdeal.measure) +
    ((1/2 : ℝ≥0∞) • Measure.dirac (.inr ()))

instance marginal_isProbability : IsProbabilityMeasure marginal where
  measure_univ := by
    simp [marginal,Measure.add_apply,Measure.smul_apply,Measure.map_apply measurable_inl,
      ENNReal.inv_two_add_inv_two]

theorem marginal_ordinary_image {s : Set G} (hs : MeasurableSet s) :
    marginal (Sum.inl '' s) = (1/2 : ℝ≥0∞) * fixedMarginalCofullIdeal.measure s := by
  unfold marginal
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply measurable_inl hs.inl_image,Sum.inl_injective.preimage_image,
    Measure.dirac_apply' _ hs.inl_image]
  simp

theorem marginal_marker : marginal ({Sum.inr ()} : Set Point) = 1/2 := by
  have hS : MeasurableSet ({Sum.inr ()} : Set Point) := by
    simpa using (MeasurableSet.singleton ()).inr_image (α := G)
  unfold marginal
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply measurable_inl hS,Measure.dirac_apply_of_mem (mem_singleton _)]
  have he : Sum.inl ⁻¹' ({Sum.inr ()} : Set Point) = (∅ : Set G) := by ext a; simp
  simp [he]

/-- The event that every training input is ordinary. -/
def markerFree (n : ℕ) : Set (Fin n → Point) :=
  univ.pi (fun _ => Set.range Sum.inl)

theorem markerFree_measurable (n : ℕ) : MeasurableSet (markerFree n) := by
  apply MeasurableSet.univ_pi
  intro i
  rw [← image_univ]
  exact MeasurableSet.univ.inl_image

/-- Under the actual iid marginal, the probability of no marker is
exactly (2^{-n}). -/
theorem markerFree_probability (n : ℕ) :
    Measure.pi (fun _ : Fin n => marginal) (markerFree n) = (1/2 : ℝ≥0∞)^n := by
  have hSide : marginal (Set.range Sum.inl) = 1/2 := by
    rw [← image_univ,marginal_ordinary_image MeasurableSet.univ]
    simp
  simp [markerFree,Measure.pi_pi,hSide]

/-- An ordinary record is decoded as a constant on ordinary inputs and
as the matching translation at the marker. -/
def guessFromOrdinary (x y : G) : Point → Label
  | .inl _ => .inl y
  | .inr _ => .inr (.inr (y-x))

/-- Read a known target from any marker; otherwise use the first
ordinary record. The default handles invalid transcripts. -/
noncomputable def singlePrediction {n : ℕ} (S : Fin (n+1) → Record) : Point → Label := by
  classical
  exact if h : ∃ i t, (S i).2 = .inr t then targetLabel h.choose_spec.choose else
    match S 0 with
    | (.inl x,.inl y) => guessFromOrdinary x y
    | _ => targetLabel (.inr 0)

def trainingRecord (t : Target) (x : Point) : Record := (x,targetLabel t x)

/-- Any observed marker makes the single-task prediction correct at every
input. -/
theorem singlePrediction_of_marker {n : ℕ} {x : Fin (n+1) → Point} (t : Target)
    (h : ∃ i, x i = .inr ()) :
    singlePrediction (fun i => trainingRecord t (x i)) = targetLabel t := by
  classical
  have he : ∃ i p, (trainingRecord t (x i)).2 = .inr p := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,t,by simp [trainingRecord,hi,targetLabel]⟩
  unfold singlePrediction
  rw [dif_pos he]
  have hh : targetLabel t (x he.choose) = Sum.inr he.choose_spec.choose :=
    he.choose_spec.choose_spec
  cases hx : x he.choose with
  | inl a =>
    have hp := (congrArg (targetLabel t) hx).symm.trans hh
    exact False.elim (Sum.inl_ne_inr hp)
  | inr a =>
    have hp := (congrArg (targetLabel t) hx).symm.trans hh
    exact congrArg targetLabel (Sum.inr.inj hp).symm

/-- With no observed marker, the single-task rule takes its ordinary
prediction and marker guess from the first sample. -/
theorem singlePrediction_of_markerFree {n : ℕ} {x : Fin (n+1) → Point} (t : Target)
    (h : x ∈ markerFree (n+1)) :
    ∃ u, x 0 = .inl u ∧
      singlePrediction (fun i => trainingRecord t (x i)) =
        guessFromOrdinary u (ordinaryLabel t u) := by
  classical
  have hn : ¬∃ i p, (trainingRecord t (x i)).2 = .inr p := by
    rintro ⟨i,p,hi⟩
    obtain ⟨u,hu⟩ := h i (Set.mem_univ i)
    simp [trainingRecord,← hu,targetLabel] at hi
  obtain ⟨u,hu⟩ := h 0 (Set.mem_univ _)
  refine ⟨u,hu.symm,?_⟩
  unfold singlePrediction
  rw [dif_neg hn]
  dsimp only
  rw [← hu]
  rfl

/-- The ordinary-record guess has test error one half for either target
type on the actual marked marginal. -/
theorem guessFromOrdinary_error (t : Target) (u : G) :
    marginal {x | guessFromOrdinary u (ordinaryLabel t u) x ≠ targetLabel t x} = 1/2 := by
  cases t with
  | inl t =>
    have he : {x | guessFromOrdinary u (ordinaryLabel (.inl t) u) x ≠ targetLabel (.inl t) x} =
        ({.inr ()} : Set Point) := by
      ext x
      cases x with
      | inl x => simp [targetLabel,guessFromOrdinary,ordinaryLabel]
      | inr k => cases k; simp [targetLabel,guessFromOrdinary,ordinaryLabel]
    rw [he,marginal_marker]
  | inr s =>
    have he : {x | guessFromOrdinary u (ordinaryLabel (.inr s) u) x ≠ targetLabel (.inr s) x} =
        Sum.inl '' ({u} : Set G)ᶜ := by
      ext x
      cases x with
      | inl x =>
        change Sum.inl (u+s) ≠ (Sum.inl (x+s) : Label) ↔ Sum.inl x ∈ Sum.inl '' ({u} : Set G)ᶜ
        simp only [Sum.inl.injEq,mem_image,exists_eq_right,mem_compl_iff,mem_singleton_iff]
        exact ⟨fun h hx => h (congrArg (fun y : G => (Sum.inl (y+s) : Label)) hx.symm),
          fun h hx => h (add_right_cancel (Sum.inl.inj hx)).symm⟩
      | inr k =>
        cases k
        have hAdd : u+s-u = s := by rw [add_comm u s,add_sub_cancel_right]
        change Sum.inr (Sum.inr (u+s-u)) ≠ (Sum.inr (Sum.inr s) : Label) ↔
          Sum.inr () ∈ Sum.inl '' ({u} : Set G)ᶜ
        rw [hAdd]
        simp
    have hsmall : fixedMarginalCofullIdeal.null ({u} : Set G) := cofullSmall_singleton u
    have hs : MeasurableSet ({u} : Set G) :=
      (fixedMarginalCofullIdeal.measurable_space_iff _).mpr (Or.inl hsmall)
    rw [he,marginal_ordinary_image hs.compl,
      fixedMarginalCofullIdeal.measure_eq_one_of_compl_null (by simpa using hsmall),mul_one]

/-- The expected test error of the single-task rule is exactly
(2^{-n-1}) for each target and each positive sample size. -/
theorem singlePrediction_expected_error {n : ℕ} (t : Target) :
    ∫ x : Fin (n+1) → Point,
      (marginal {q | singlePrediction (fun i => trainingRecord t (x i)) q ≠ targetLabel t q}).toReal
        ∂Measure.pi (fun _ : Fin (n+1) => marginal) =
      (1/2 : ℝ)^(n+1) * (1/2) := by
  classical
  have he (x : Fin (n+1) → Point) :
      (marginal {q | singlePrediction (fun i => trainingRecord t (x i)) q ≠ targetLabel t q}).toReal =
        (markerFree (n+1)).indicator (fun _ => (1/2 : ℝ)) x := by
    by_cases hx : x ∈ markerFree (n+1)
    · obtain ⟨u,_,he⟩ := singlePrediction_of_markerFree t hx
      rw [he,guessFromOrdinary_error,indicator_of_mem hx,ENNReal.toReal_div]
      norm_num
    · have hm : ∃ i, x i = .inr () := by
        by_contra! hm
        apply hx
        intro i _
        cases he : x i with
        | inl u => exact ⟨u,rfl⟩
        | inr y => cases y; exact False.elim (hm i he)
      rw [singlePrediction_of_marker t hm,indicator_of_notMem hx]
      simp
  simp_rw [he]
  rw [integral_indicator (markerFree_measurable _),integral_const,Measure.real,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,markerFree_probability,
    ENNReal.toReal_pow,ENNReal.toReal_div]
  norm_num

end

end LeanPapers.DirectSums.Risk.CofullMarker
