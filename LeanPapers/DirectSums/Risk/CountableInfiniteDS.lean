import LeanPapers.DirectSums.Risk.CountableLogFreeLower

/-! The infinite-DS branch of the measured log-free agnostic risk theorem. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- A single DS witness on `n+1` points already forces constant agnostic excess at
sample size `n`, including against measurable learners on standard Borel spaces. -/
theorem measuredAgnosticRisk_of_dsWitness {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {H : Set (X → Y)} {n : ℕ}
    (hn : 0 < n) (hD : DS.HasDim H 1 (n+1)) :
    (1/8 : ℝ) ≤ measuredAgnosticRisk H n ∧ measuredAgnosticRisk H n ≤ 1 := by
  obtain ⟨x,C,hC,hReal⟩ := hD
  obtain ⟨a,ha⟩ := hC.nonempty
  let V := C.biUnion (fun r => Finset.univ.image r)
  have hV (r : ↥C) (i : Fin (n+1)) : r.val i ∈ V :=
    Finset.mem_biUnion.mpr ⟨r.val,r.property,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  letI : Nonempty ↥V := ⟨⟨a 0,hV ⟨a,ha⟩ 0⟩⟩
  let row (r : ↥C) (i : Fin (n+1)) : ↥V := ⟨r.val i,hV r i⟩
  let T := Set.range row
  let rows := Finset.univ.image row
  have hT : T.Nonempty := ⟨row ⟨a,ha⟩, ⟨⟨a,ha⟩,rfl⟩⟩
  have hrow (c : ↥C) : row c ∈ rows := Finset.mem_image_of_mem _ (Finset.mem_univ c)
  have hrow_inj : Function.Injective row := fun a b he =>
    Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun he i)))
  have hfit (t : Fin (n+1) → ↥V) (ht : t ∈ T) : ∃ h ∈ H, ∀ j, (t j).val = h (x j) := by
    obtain ⟨r,rfl⟩ := ht
    exact hReal r.val r.property
  have hDT : DS.HasDim T 1 (n+1) := by
    refine ⟨Function.Embedding.refl _, rows, ⟨⟨row ⟨a,ha⟩,hrow _⟩,?_⟩,?_⟩
    · intro r hr i
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨e,hinj,he⟩ := hC.fiber c.val c.property i
      let lift (j : Fin 2) : ↥C := ⟨e j,(he j).1⟩
      exact ⟨row ∘ lift,hrow_inj.comp (fun a b he => hinj (congrArg Subtype.val he)),
        fun j => ⟨hrow _,fun k hk => Subtype.ext ((he j).2 k hk)⟩⟩
    · intro r hr
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨row c,⟨c,rfl⟩,fun _ => rfl⟩
  obtain ⟨x₀,y₀,e,D,hDcube,hDreal⟩ := hDT.pin
  let point (a : Option (Fin n)) := a.elim x₀ e
  have hlower := distributionFreeRealizableRisk_anchored_cube_lower hDcube hn point y₀ (n := n) (by
    intro r hr
    obtain ⟨h,⟨hh,he⟩,hfit⟩ := hDreal r hr
    exact ⟨h,hh,he,fun i => (hfit i).symm⟩)
  have he : (n : ℝ)/(8*(max n n : ℕ)) = 1/8 := by
    rw [max_self]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  rw [he] at hlower
  have hLower : (1/8 : ℝ) ≤ agnosticRisk T n := hlower.trans (distributionFreeRealizableRisk_le_agnosticRisk hT n)
  have hTransport (r : ℝ) (h : ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ r) : (1/8 : ℝ) ≤ r := by
    obtain ⟨A,_,hA⟩ := h
    exact hLower.trans (finite_agnosticRisk_le_countable_bound x ⟨Subtype.val,Subtype.val_injective⟩ hT hfit A hA)
  have hUpper : ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ 1 := by
    exact ⟨fun _ _ => a 0,measurable_const,constantLearner_measuredAgnosticExcess_le_one H n (a 0)⟩
  unfold measuredAgnosticRisk
  exact ⟨le_csInf ⟨1,hUpper⟩ hTransport, csInf_le ⟨1/8,hTransport⟩ hUpper⟩

/-- Infinite DS dimension saturates the iid risk envelope. -/
theorem measuredAgnosticRisk_infiniteDS {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {H : Set (X → Y)} {n : ℕ}
    (hn : 0 < n) (hD : ∀ k, DS.HasDim H 1 k) :
    (1/8 : ℝ) ≤ measuredAgnosticRisk H n ∧ measuredAgnosticRisk H n ≤ 1 :=
  measuredAgnosticRisk_of_dsWitness hn (hD (n+1))

end LeanPapers.DirectSums.Risk
