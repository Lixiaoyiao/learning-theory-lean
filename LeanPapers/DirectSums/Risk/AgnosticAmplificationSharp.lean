import LeanPapers.DirectSums.Risk.AgnosticAmplificationUpper
import Mathlib.Data.Nat.Sqrt

/-! From finite Natarajan-one pseudocubes to the lower bound for the
supremum of the actual agnostic amplification ratios. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- The finite pseudocube input to the lower bound in Corollary 3.3.
The finite label set can depend on the requested dimension. -/
def FiniteNatOneCubes : Prop :=
  ∀ s : ℕ, 0 < s → ∃ (t : ℕ) (C : Finset (Fin s → Fin t)),
    DS.Cube 1 C ∧ natarajanAtMost (↑C : Set (Fin s → Fin t)) 1

private def withAnchor {s t : ℕ} (y : Fin t) (C : Finset (Fin s → Fin t)) :
    Set (Option (Fin s) → Fin t) :=
  Set.range (fun a : ↥C => fun x => x.elim y a.val)

private theorem withAnchor_value {s t : ℕ} {y : Fin t} {C : Finset (Fin s → Fin t)}
    {f : Option (Fin s) → Fin t} (hf : f ∈ withAnchor y C) : f none = y := by
  obtain ⟨a,rfl⟩ := hf
  rfl

private theorem withAnchor_exactDS {s t : ℕ} (y : Fin t)
    {C : Finset (Fin s → Fin t)} (hC : DS.Cube 1 C) :
    DS.Exact (withAnchor y C) 1 s := by
  refine ⟨⟨⟨some,Option.some_injective _⟩,C,hC,?_⟩,?_⟩
  · intro a ha
    exact ⟨_,⟨⟨a,ha⟩,rfl⟩,fun _ => rfl⟩
  · intro m h
    obtain ⟨x,W,hW,hFit⟩ := h
    obtain ⟨a,ha⟩ := hW.nonempty
    have hSome (i : Fin m) : ∃ j, x i = some j := by
      cases he : x i with
      | some j => exact ⟨j,rfl⟩
      | none =>
        obtain ⟨b,hb,hne,hOff⟩ := (DS.cube_one_iff.mp hW).2 a ha i
        obtain ⟨f,hf,ha'⟩ := hFit a ha
        obtain ⟨g,hg,hb'⟩ := hFit b hb
        exact (hne (DS.eq_of_sameOff_of_eq hOff (by
          rw [hb' i,ha' i,he,withAnchor_value hf,withAnchor_value hg]))).elim
    choose z hz using hSome
    have hI : Function.Injective z := by
      intro i j h
      exact x.injective (by rw [hz i,hz j,h])
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective z hI

private theorem withAnchor_natarajanAtMost {s t : ℕ} (y : Fin t)
    {C : Finset (Fin s → Fin t)} (hN : natarajanAtMost (↑C : Set (Fin s → Fin t)) 1) :
    natarajanAtMost (withAnchor y C) 1 := by
  intro m x hx
  obtain ⟨lab,hne,hfit⟩ := hx
  have hSome (i : Fin m) : ∃ j, x i = some j := by
    cases he : x i with
    | some j => exact ⟨j,rfl⟩
    | none =>
      obtain ⟨a,ha,ha'⟩ := hfit (fun _ => false)
      obtain ⟨b,hb,hb'⟩ := hfit (fun _ => true)
      exact (hne i (by
        rw [← ha' i,← hb' i,he,withAnchor_value ha,withAnchor_value hb])).elim
  choose z hz using hSome
  apply hN m z
  refine ⟨lab,hne,?_⟩
  intro bits
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hfit bits
  exact ⟨a.val,a.property,fun i => by simpa only [hz i] using ha i⟩

private theorem sqrt_size {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n:ℝ)/2 ≤ (Nat.sqrt n:ℝ) ∧ (Nat.sqrt n:ℝ) ≤ Real.sqrt (n:ℝ) := by
  have hnon : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hc : (Nat.sqrt n:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have hu : (n:ℝ) < ((Nat.sqrt n:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have hs : (1:ℝ) ≤ Nat.sqrt n := by exact_mod_cast (Nat.sqrt_pos.2 hn)
  have hroot := Real.sq_sqrt hnon
  have hpositive := Real.sqrt_nonneg (n:ℝ)
  constructor
  · have h : Real.sqrt (n:ℝ) ≤ (Nat.sqrt n:ℝ)+1 := by
      by_contra! h
      nlinarith
    linarith
  · by_contra! h
    nlinarith

private theorem agnosticRisk_le_measured_of_finite {U V : Type*} [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty V] [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace V] [MeasurableSingletonClass V] {H : Set (U → V)} (hH : H.Nonempty) (n : ℕ) :
    agnosticRisk H n ≤ measuredAgnosticRisk H n := by
  apply le_csInf
  · exact ⟨1,fun _ _ => Classical.choice inferInstance,measurable_const,
      constantLearner_measuredAgnosticExcess_le_one H n _⟩
  · rintro e ⟨A,_,hA⟩
    exact finite_agnosticRisk_le_countable_bound (Function.Embedding.refl U) (Function.Embedding.refl V)
      hH (fun t ht => ⟨t,ht,fun _ => rfl⟩) A hA

/-- The actual ratios in the stated measurable model, including arbitrary
standard Borel inputs and labels in the delivery universe. -/
def agnosticAmplificationRatios (n r : ℕ) : Set ℝ :=
  { u | ∃ (X Y : Type) (mX : MeasurableSpace X) (mY : MeasurableSpace Y),
    letI := mX
    letI := mY
    ∃ (_ : StandardBorelSpace X) (_ : StandardBorelSpace Y) (_ : MeasurableEq Y)
      (H : Set (X → Y)) (f g : X → Y),
      f ∈ H ∧ g ∈ H ∧ f ≠ g ∧ (∀ h ∈ H, Measurable h) ∧
      AgnosticPACChoices H ∧ AgnosticPACChoices (conceptPower H r) ∧
      0 < measuredAgnosticRisk H n ∧
      u = measuredAgnosticRisk (conceptPower H r) n / measuredAgnosticRisk H n }

theorem agnosticAmplificationRatios_upper {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    ∀ u ∈ agnosticAmplificationRatios n r,
      u ≤ max 8 (max (2*measuredAgnosticUpperConstant/(1/64)) 64) *
        min (r:ℝ) (Real.sqrt n) := by
  rintro u ⟨X,Y,mX,mY,bX,bY,eY,H,f,g,hf,hg,hne,hMeas,_,hA,_,rfl⟩
  exact (measuredAgnosticAmplification_upper hf hg hne hMeas hn hr hA).2

set_option maxHeartbeats 500000 in
theorem agnosticAmplificationRatios_lower_of_finiteNatOneCubes (hCubes : FiniteNatOneCubes)
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    ∃ u ∈ agnosticAmplificationRatios n r,
      ((1/16 : ℝ)/(2*measuredAgnosticUpperConstant)) *
        min (r:ℝ) (Real.sqrt n) ≤ u := by
  let s := Nat.sqrt n
  have hs : 0 < s := Nat.sqrt_pos.mpr hn
  obtain ⟨t,C,hC,hN⟩ := hCubes s hs
  obtain ⟨a,ha⟩ := hC.nonempty
  let y : Fin t := a ⟨0,hs⟩
  letI : Nonempty (Fin t) := ⟨y⟩
  let X := Option (Fin s)
  let Y := Fin t
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  letI : StandardBorelSpace X := inferInstance
  letI : StandardBorelSpace Y := inferInstance
  letI : MeasurableEq Y := inferInstance
  let H : Set (X → Y) := withAnchor y C
  obtain ⟨b,hb,hab,_⟩ := (DS.cube_one_iff.mp hC).2 a ha ⟨0,hs⟩
  let f : X → Y := fun x => x.elim y a
  let g : X → Y := fun x => x.elim y b
  have hf : f ∈ H := ⟨⟨a,ha⟩,rfl⟩
  have hg : g ∈ H := ⟨⟨b,hb⟩,rfl⟩
  have hfg : f ≠ g := by
    intro e
    exact hab (funext fun i => (congrFun e (some i)).symm)
  obtain ⟨_,x,hV⟩ := singlePoint_witnesses_of_ne hf hg hfg
  have hExact : HasNatarajanDim H 1 := ⟨⟨x,hV⟩,withAnchor_natarajanAtMost y hN⟩
  obtain ⟨hBase,hUp⟩ := measuredAgnosticRisk_logFree_two_sided_countableMulticlass
    (withAnchor_exactDS y hC) hExact hf hg hfg hn
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hroot : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hnR
  have hsq := Real.sq_sqrt hnR.le
  have hInv : Real.sqrt (1/(n:ℝ)) = 1/Real.sqrt n := by
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one]
  have hCPos : 0 < measuredAgnosticUpperConstant := by
    unfold measuredAgnosticUpperConstant finiteAgnosticUpperConstant
    positivity
  have hpos : 0 < measuredAgnosticRisk H n := by
    apply lt_of_lt_of_le _ hBase
    unfold agnosticEnvelope
    positivity
  have he : measuredAgnosticRisk H n ≤ 2*measuredAgnosticUpperConstant/Real.sqrt n := by
    have hx : (s:ℝ)/(n:ℝ) ≤ 1/Real.sqrt n := (div_le_div_of_nonneg_right (sqrt_size hn).2 hnR.le).trans_eq (by
      field_simp
      nlinarith)
    refine hUp.trans ?_
    unfold agnosticEnvelope
    rw [Nat.cast_one,hInv]
    calc
      _ ≤ measuredAgnosticUpperConstant*((s:ℝ)/(n:ℝ)+1/Real.sqrt n) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hCPos.le
      _ ≤ measuredAgnosticUpperConstant*(1/Real.sqrt n+1/Real.sqrt n) :=
        mul_le_mul_of_nonneg_left (add_le_add hx le_rfl) hCPos.le
      _ = _ := by ring
  have hF := conceptPower_nonempty ⟨f,hf⟩ r
  have hRL := distributionFreeRealizableRisk_power_anchored_cube_lower hC hs hr
    (fun p : Option (Fin s) => p) y (H := H) (n := n) (by
      intro w hw
      exact ⟨_,⟨⟨w,hw⟩,rfl⟩,rfl,fun _ => rfl⟩)
  have hM := hRL.trans ((distributionFreeRealizableRisk_le_agnosticRisk hF n).trans (agnosticRisk_le_measured_of_finite hF n))
  have hrs : 0 < ((r*s : ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hr hs
  have hz : (r:ℝ)/Real.sqrt n/2 ≤ ((r*s:ℕ):ℝ)/(n:ℝ) := by
    have h : (r:ℝ)*(Real.sqrt (n:ℝ)/2) ≤ (r:ℝ)*(s:ℝ) :=
      mul_le_mul_of_nonneg_left (sqrt_size hn).1 (by positivity)
    rw [Nat.cast_mul]
    apply (le_div_iff₀ hnR).mpr
    convert h using 1
    field_simp
    nlinarith [mul_left_cancel₀ hroot.ne' (show Real.sqrt (n:ℝ)*(n:ℝ) = Real.sqrt n*Real.sqrt n^2 by rw [hsq])]
  have hcut : (1/2 : ℝ)*min 1 ((r:ℝ)/Real.sqrt n) ≤
      min 1 (((r*s:ℕ):ℝ)/(n:ℝ)) := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans (by norm_num)
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans (by linarith)
  have heProduct : (1/16 : ℝ)*min 1 ((r:ℝ)/Real.sqrt n) ≤ measuredAgnosticRisk (conceptPower H r) n := by
    have hcast : ((max (r*s) n : ℕ):ℝ) = max ((r*s:ℕ):ℝ) (n:ℝ) := by
      exact Nat.cast_max (α := ℝ) (r*s) n
    rw [hcast] at hM
    have hmin : ((r*s:ℕ):ℝ) / (8*max ((r*s:ℕ):ℝ) (n:ℝ)) =
        (1/8 : ℝ)*min 1 (((r*s:ℕ):ℝ)/(n:ℝ)) := by
      by_cases hh : ((r*s:ℕ):ℝ) ≤ (n:ℝ)
      · rw [max_eq_right hh,min_eq_right ((div_le_one₀ hnR).mpr hh)]
        ring
      · have hh' := le_of_lt (lt_of_not_ge hh)
        rw [max_eq_left hh',min_eq_left ((one_le_div₀ hnR).mpr hh')]
        field_simp
    rw [hmin] at hM
    exact (show _ ≤ (1/8:ℝ)*min 1 (((r*s:ℕ):ℝ)/(n:ℝ)) by
      linarith only [mul_le_mul_of_nonneg_left hcut (by norm_num : (0:ℝ) ≤ 1/8)]).trans hM
  refine ⟨_,⟨X,Y,⊤,⊤,inferInstance,inferInstance,inferInstance,H,f,g,hf,hg,hfg,
    fun _ _ => measurable_of_countable _,AgnosticPACChoices.of_countable ⟨f,hf⟩,
    AgnosticPACChoices.of_countable hF,hpos,rfl⟩,?_⟩
  exact agnosticAmplification_lower_of_estimates hnR (by positivity) hpos (by norm_num)
    (by positivity) he heProduct

/-- Sharp supremum comparison once the family of finite Natarajan-one
pseudocubes is supplied. The upper estimate itself has no such assumption. -/
theorem agnosticAmplification_sharp_of_finiteNatOneCubes (hCubes : FiniteNatOneCubes)
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    ((1/16 : ℝ)/(2*measuredAgnosticUpperConstant))*min (r:ℝ) (Real.sqrt n) ≤
        sSup (agnosticAmplificationRatios n r) ∧
    sSup (agnosticAmplificationRatios n r) ≤
        max 8 (max (2*measuredAgnosticUpperConstant/(1/64)) 64)*min (r:ℝ) (Real.sqrt n) := by
  obtain ⟨u,hu,hle⟩ := agnosticAmplificationRatios_lower_of_finiteNatOneCubes hCubes hn hr
  have hU := agnosticAmplificationRatios_upper hn hr
  exact ⟨hle.trans (le_csSup ⟨_,hU⟩ hu),csSup_le ⟨u,hu⟩ hU⟩

end LeanPapers.DirectSums.Risk
