import LeanPapers.DirectSums.Risk.CountablySupportedCells
import LeanPapers.DirectSums.Risk.TargetwiseMinimaxTensorization

/-! Per-target countable-range modifications preserve targetwise risk. -/

open Set Filter MeasureTheory
open scoped ENNReal Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.CountablySupported

open FinitePrior

variable {I X A Y P : Type*} [MeasurableSpace X]

/-- Measurable singleton fibers and a countable range yield measurable
pairwise equality events without assuming a measurable diagonal. -/
theorem measurableAgreement_of_countable_range {f : X → I → P}
    (hf : ∀ i p, MeasurableSet {x | f x i = p})
    (hRange : ∀ i, (Set.range (fun x => f x i)).Countable) :
    MeasurableAgreement f := by
  intro i j
  let S := Set.range (fun x => f x i)
  have he : {x | f x i = f x j} =
      ⋃ p ∈ S, ({x | f x i = p} ∩ {x | f x j = p}) := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro hx
      exact ⟨f x i,⟨x,rfl⟩,rfl,hx.symm⟩
    · rintro ⟨p,_,hi,hj⟩
      exact hi.trans hj.symm
  rw [he]
  exact MeasurableSet.biUnion (hRange i) (fun p _ => (hf i p).inter (hf j p))

/-- Truncate each target outside its own conull countable set. No common
conull set is required when the target family is uncountable. -/
theorem exists_countableRange_modification (μ : Measure X) (default : P) (f : X → I → P)
    (hFiber : ∀ i p, MeasurableSet {x | f x i = p})
    (hSupp : ∀ i, HasCountableSupport μ (fun x => f x i)) :
    ∃ g : X → I → P, (∀ i, (fun x => f x i) =ᵐ[μ] (fun x => g x i)) ∧
      (∀ i p, MeasurableSet {x | g x i = p}) ∧
      ∀ i, (Set.range (fun x => g x i)).Countable := by
  choose S hSc hSe using hSupp
  let g (x : X) (i : I) := if f x i ∈ S i then f x i else default
  have hGood (i : I) : MeasurableSet {x | f x i ∈ S i} := by
    have he : {x | f x i ∈ S i} = ⋃ p ∈ S i, {x | f x i = p} := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_iUnion]
      exact ⟨fun hx => ⟨_,hx,rfl⟩,fun ⟨p,hp,hx⟩ => hx.symm ▸ hp⟩
    rw [he]
    exact MeasurableSet.biUnion (hSc i) (fun p _ => hFiber i p)
  refine ⟨g,fun i => (hSe i).mono (fun x hx => (if_pos hx).symm),?_,?_⟩
  · intro i p
    let U := {x | f x i ∈ S i}
    have hU : MeasurableSet U := hGood i
    by_cases hp : p = default
    · have he : {x | g x i = p} = ({x | f x i = p} ∩ U) ∪ Uᶜ := by
        ext x
        by_cases hx : f x i ∈ S i <;> simp [g,U,hx,hp]
      rw [he]
      exact ((hFiber i p).inter hU).union hU.compl
    · have he : {x | g x i = p} = {x | f x i = p} ∩ U := by
        ext x
        by_cases hx : f x i ∈ S i <;> simp [g,U,hx,Ne.symm hp]
      rw [he]
      exact (hFiber i p).inter hU
  · intro i
    apply ((hSc i).insert default).mono
    rintro _ ⟨x,rfl⟩
    by_cases hx : f x i ∈ S i <;> simp [g,hx]

variable [MeasurableSpace Y]

theorem achievable_congr_ae (μ : Measure X)
    {obs obs' : X → I → A} {label label' : X → I → Y}
    (hT : ∀ i, (fun x => obs x i) =ᵐ[μ] (fun x => obs' x i))
    (hL : ∀ i, (fun x => label x i) =ᵐ[μ] (fun x => label' x i)) :
    achievable μ obs label = achievable μ obs' label' := by
  have he (K : X → A → Measure Y) (i : I) :
      (fun x => (K x (obs x i)).real {label x i}) =ᵐ[μ]
        (fun x => (K x (obs' x i)).real {label' x i}) := by
    filter_upwards [hT i,hL i] with x hx hy
    rw [hx,hy]
  have hd (K : X → A → Measure Y) :
      Admissible μ obs label K ↔ Admissible μ obs' label' K := by
    constructor
    · intro hk
      exact ⟨hk.1,fun i => (hk.2 i).congr (he K i)⟩
    · intro hk
      exact ⟨hk.1,fun i => (hk.2 i).congr (he K i).symm⟩
  have hAcc (K : X → A → Measure Y) (i : I) :
      targetAccuracy μ obs label K i = targetAccuracy μ obs' label' K i :=
    integral_congr_ae (he K i)
  ext a
  simp only [achievable,Set.mem_setOf_eq,hd,hAcc]

omit [MeasurableSpace Y] in
theorem finitePriorValues_congr_ae (μ : Measure X)
    {obs obs' : X → I → A} {label label' : X → I → Y}
    (hT : ∀ i, (fun x => obs x i) =ᵐ[μ] (fun x => obs' x i))
    (hL : ∀ i, (fun x => label x i) =ᵐ[μ] (fun x => label' x i)) :
    finitePriorValues μ obs label = finitePriorValues μ obs' label' := by
  have hInt (m : ℕ) (t : Fin (m+1) → I) (π : Law (Fin (m+1))) :
      (∫ x, value π (fun x j => obs x (t j)) (fun x j => label x (t j)) x ∂μ) =
        ∫ x, value π (fun x j => obs' x (t j)) (fun x j => label' x (t j)) x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun j : Fin (m+1) => hT (t j)),
      ae_all_iff.mpr (fun j : Fin (m+1) => hL (t j))] with x hx h'x
    have hobs : matrix (fun x j => obs x (t j)) x = matrix (fun x j => obs' x (t j)) x :=
      congrArg (fun f : Fin (m+1) → A => fun j => matchCode f (f j)) (funext hx)
    have hlab : matrix (fun x j => label x (t j)) x = matrix (fun x j => label' x (t j)) x :=
      congrArg (fun f : Fin (m+1) → Y => fun j => matchCode f (f j)) (funext h'x)
    simp only [value,experiment,hobs,hlab]
  ext a
  simp only [finitePriorValues,Set.mem_setOf_eq,hInt]

omit [MeasurableSpace Y] in
theorem productPath_congr_ae (μ : Measure X) [IsProbabilityMeasure μ] (r : ℕ)
    {f g : X → I → P} (h : ∀ i, (fun x => f x i) =ᵐ[μ] (fun x => g x i))
    (t : Fin r → I) :
    (fun x => productPath r f x t) =ᵐ[Measure.pi (fun _ : Fin r => μ)]
      (fun x => productPath r g x t) := by
  have hi (i : Fin r) : ∀ᵐ x ∂Measure.pi (fun _ : Fin r => μ), f (x i) (t i) = g (x i) (t i) :=
    (measurePreserving_eval (fun _ : Fin r => μ) i).quasiMeasurePreserving.ae (h (t i))
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact funext hx

end LeanPapers.DirectSums.Risk.CountablySupported
