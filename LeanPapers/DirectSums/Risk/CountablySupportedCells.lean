import LeanPapers.DirectSums.Risk.CountablySupportedRows
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Countably supported partitions, measurable evaluation, and vanishing tails. -/

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.CountablySupported

variable {I X A Y P : Type*} [MeasurableSpace X]

/-- A function whose values lie in a countable set almost surely. -/
def HasCountableSupport (μ : Measure X) (path : X → P) : Prop :=
  ∃ S : Set P, S.Countable ∧ ∀ᵐ x ∂μ, path x ∈ S

/-- The realized train-and-label pair is countably supported if both
coordinates are countably supported. -/
theorem HasCountableSupport.prod {μ : Measure X} {f : X → A} {g : X → Y}
    (hf : HasCountableSupport μ f) (hg : HasCountableSupport μ g) :
    HasCountableSupport μ (fun x => (f x,g x)) := by
  obtain ⟨S,hS,hf⟩ := hf
  obtain ⟨T,hT,hg⟩ := hg
  exact ⟨S ×ˢ T,hS.prod hT,hf.and hg⟩

def cell (path : I → X → P) (h : ∀ i p, MeasurableSet {x | path i x = p})
    (i : I) (p : P) : MeasurableEvent X :=
  ⟨{x | path i x = p},h i p⟩

theorem cells_pairwiseDisjoint (path : I → X → P)
    (h : ∀ i p, MeasurableSet {x | path i x = p}) (i : I) {F : Set P} :
    F.PairwiseDisjoint (fun p => (cell path h i p).val) := by
  intro p _ q _ hpq
  exact Set.disjoint_left.mpr (fun _ hp hq => hpq (hp.symm.trans hq))

theorem measurable_union_cells (path : I → X → P)
    (h : ∀ i p, MeasurableSet {x | path i x = p}) (i : I) (F : Finset P) :
    MeasurableSet (⋃ p ∈ F, (cell path h i p).val) :=
  MeasurableSet.biUnion F.countable_toSet (fun p _ => h i p)

/-- A family of measurable row values can be evaluated on an a.s. countable
training-and-label path, without jointly measurable dependence on the cell. -/
theorem aemeasurable_evaluate {μ : Measure X} {path : X → P}
    (hFiber : ∀ p, MeasurableSet {x | path x = p}) (hSupport : HasCountableSupport μ path)
    (f : P → X → ℝ≥0∞) (hF : ∀ p, AEMeasurable (f p) μ) :
    AEMeasurable (fun x => f (path x) x) μ := by
  obtain ⟨S,hS,hs⟩ := hSupport
  letI : Countable S := hS
  let term (p : S) := ({x | path x = p.val} : Set X).indicator (f p.val)
  have hm : AEMeasurable (fun x => ∑' p : S, term p x) μ :=
    AEMeasurable.ennreal_tsum (fun p => (hF p.val).indicator (hFiber p.val))
  apply hm.congr
  filter_upwards [hs] with x hx
  let p : S := ⟨path x,hx⟩
  rw [tsum_eq_single p]
  · simp [term,p]
  · intro q hq
    have he : path x ≠ q.val := fun he => hq (Subtype.ext he.symm)
    simp [term,he]

/-- Finite subcollections of the supported cells exhaust the measure. -/
theorem exists_cell_tails_tendsto_zero (μ : Measure X) [IsProbabilityMeasure μ]
    (path : I → X → P) (h : ∀ i p, MeasurableSet {x | path i x = p}) (i : I)
    (hSupport : HasCountableSupport μ (path i)) :
    ∃ F : ℕ → Finset P,
      Tendsto (fun n => μ (⋃ p ∈ F n, (cell path h i p).val)ᶜ) atTop (𝓝 0) := by
  obtain ⟨S,hS,hSupp⟩ := hSupport
  letI : Countable S := hS
  have hNE : S.Nonempty := by
    obtain ⟨x,hx⟩ := hSupp.exists
    exact ⟨path i x,hx⟩
  letI : Nonempty S := hNE.coe_sort
  obtain ⟨e,he⟩ := exists_surjective_nat S
  let F (n : ℕ) := (Finset.range n).image (fun j => (e j).val)
  let U (n : ℕ) := (⋃ p ∈ F n, (cell path h i p).val)ᶜ
  have hU (n : ℕ) : MeasurableSet (U n) := (measurable_union_cells path h i (F n)).compl
  have hAnti : Antitone U := by
    intro n m hnm
    apply Set.compl_subset_compl.mpr
    intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨p,hp,hx⟩ := hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(e j).val,Finset.mem_image_of_mem _ (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hnm)),hx⟩
  have hZero : μ (⋂ n, U n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hSupp] with x hx
    obtain ⟨n,hn⟩ := he ⟨path i x,hx⟩
    intro hMem
    have hN := Set.mem_iInter.mp hMem (n+1)
    apply hN
    exact Set.mem_iUnion.mpr ⟨(e n).val,Set.mem_iUnion.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n)),
        congrArg Subtype.val hn.symm⟩⟩
  refine ⟨F,?_⟩
  simpa only [Function.comp_def,hZero] using tendsto_measure_iInter_atTop
    (fun n => (hU n).nullMeasurableSet) hAnti ⟨0,measure_ne_top μ _⟩

/-- Finite cell score constraints imply the true integrated score bound
when the target's observed-and-desired label pair is countably supported. -/
theorem score_le_lintegral_of_cells (μ : Measure X) [IsProbabilityMeasure μ]
    (path : I → X → A × Y) (h : ∀ i p, MeasurableSet {x | path i x = p})
    (level : I → ℝ≥0∞) (ν : A × Y → Measure X) (i : I)
    (hSupport : HasCountableSupport μ (path i))
    (hScore : ScoreConstraints μ (cell path h) level ν i) (f : X → ℝ≥0∞)
    (hCell : ∀ p, ν p (cell path h i p).val ≤ ∫⁻ x in (cell path h i p).val, f x ∂μ) :
    level i ≤ ∫⁻ x, f x ∂μ := by
  obtain ⟨F,hlim⟩ := exists_cell_tails_tendsto_zero μ path h i hSupport
  have hPay (n : ℕ) : (∑ p ∈ F n, ν p (cell path h i p).val) ≤ ∫⁻ x, f x ∂μ := by
    calc
      _ ≤ ∑ p ∈ F n, ∫⁻ x in (cell path h i p).val, f x ∂μ := Finset.sum_le_sum (fun p _ => hCell p)
      _ = ∫⁻ x in (⋃ p ∈ F n, (cell path h i p).val), f x ∂μ :=
        (lintegral_biUnion_finset (cells_pairwiseDisjoint path h i) (fun p _ => h i p) f).symm
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hLim' : Tendsto
      (fun n => (∫⁻ x, f x ∂μ) + μ (⋃ p ∈ F n, (cell path h i p).val)ᶜ)
      atTop (𝓝 (∫⁻ x, f x ∂μ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hlim
  exact ge_of_tendsto' hLim' (fun n => (hScore (F n)).trans (add_le_add (hPay n) le_rfl))

end LeanPapers.DirectSums.Risk.CountablySupported
