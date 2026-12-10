import LeanPapers.DirectSums.Risk.DiffuseFiniteClassAgnostic

/-! Both directions of the agnostic theorem for finite measurable hypothesis classes. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem positive_dimensions_of_ne {X Y : Type*} {H : Set (X → Y)} {d v : ℕ}
    (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v)
    {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) : 0 < d ∧ 0 < v := by
  have hx : ∃ x, f x ≠ g x := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨x,hx⟩ := hx
  constructor
  · let point : Fin 1 ↪ X := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
    let row (j : Fin 2) (_ : Fin 1) := if j = 0 then f x else g x
    let rows := Finset.univ.image row
    have hr (j : Fin 2) : row j ∈ rows := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hi : Function.Injective row := by
      intro a b he
      have hh := congrFun he 0
      fin_cases a <;> fin_cases b <;> simp_all [row]
    refine hD 1 ⟨point,rows,⟨⟨row 0,hr 0⟩,fun _ _ i =>
      ⟨row,hi,fun j => ⟨hr j,fun k hk => (hk (Subsingleton.elim k i)).elim⟩⟩⟩,?_⟩
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    by_cases hj : j = 0
    · exact ⟨f,hf,fun _ => if_pos hj⟩
    · exact ⟨g,hg,fun _ => if_neg hj⟩
  · let lab (_ : Fin 1) (b : Bool) := if b then g x else f x
    refine hN 1 (fun _ => x) ⟨lab,fun _ => by simpa [lab] using hx,fun b => ?_⟩
    cases hb : b 0 with
    | false => exact ⟨f,hf,fun i => by rw [Subsingleton.elim i 0]; simp [lab,hb]⟩
    | true => exact ⟨g,hg,fun i => by rw [Subsingleton.elim i 0]; simp [lab,hb]⟩

/-- Theorem 3.2 for a finite nonsingleton class of measurable concepts on
arbitrary measurable-singleton spaces with measurable label equality. -/
theorem measuredAgnosticRisk_logFree_two_sided_finiteClass {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableEq Y] {H : Set (X → Y)} [Finite ↥H] (hMeas : ∀ f ∈ H, Measurable f)
    {d v n : ℕ} (hD : DS.Exact H 1 d) (hN : HasNatarajanDim H v)
    {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) (hn : 0 < n) :
    (1/64 : ℝ)*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) ≤ measuredAgnosticRisk H n ∧
      measuredAgnosticRisk H n ≤ diffuseFiniteClassUpperConstant*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
  obtain ⟨hd,hv⟩ := positive_dimensions_of_ne hD.2 hN.2 hf hg hne
  have hLow := measuredAgnosticRisk_logFree_lower_of_singletons hD hN hf hg hne hn
  refine ⟨hLow,?_⟩
  have hUp := exists_measurable_finiteClass_agnosticUpper ⟨f,hf⟩ hMeas hd hD.2 hN.2 hv hn
  let S := {r : ℝ | ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
    ∀ μ : Measure (X×Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ r}
  have hB : BddBelow S := by
    by_contra hb
    change _ ≤ sInf S at hLow
    rw [Real.sInf_of_not_bddBelow hb] at hLow
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
      unfold agnosticEnvelope
      positivity
    linarith
  exact csInf_le hB hUp

end LeanPapers.DirectSums.Risk
