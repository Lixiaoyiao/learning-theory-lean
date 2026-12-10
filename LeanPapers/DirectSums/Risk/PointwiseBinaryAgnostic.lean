import LeanPapers.DirectSums.Risk.PointwiseCoreAgnostic

/-! The log-free agnostic theorem for pointwise measurable binary classes,
including infinite classes under arbitrary diffuse input laws. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

theorem graphShatters_iff_natarajanShatters_bool {X I : Type*}
    {H : Set (X → Bool)} {x : I → X} : GraphShatters H x ↔ NatarajanShatters H x := by
  constructor
  · rintro ⟨y,h⟩
    refine ⟨fun i b => if b then y i else !(y i),fun i => ?_,fun b => ?_⟩
    · cases hy : y i <;> simp [hy]
    · obtain ⟨f,hf,he⟩ := h b
      refine ⟨f,hf,fun i => ?_⟩
      specialize he i
      cases hb : b i <;> cases hy : y i <;> cases hfi : f (x i) <;> simp_all
  · rintro ⟨y,hy,h⟩
    refine ⟨fun i => y i true,fun b => ?_⟩
    obtain ⟨f,hf,he⟩ := h b
    refine ⟨f,hf,fun i => ?_⟩
    rw [he i]
    cases b i <;> simp [hy i]

theorem hasGraphDim_of_bool_natarajan {X : Type*} {H : Set (X → Bool)} {v : ℕ}
    (hN : HasNatarajanDim H v) : HasGraphDim H v := by
  obtain ⟨⟨x,hx⟩,hUp⟩ := hN
  exact ⟨⟨x,graphShatters_iff_natarajanShatters_bool.mpr hx⟩,
    fun m u h => hUp m u (graphShatters_iff_natarajanShatters_bool.mp h)⟩

private theorem natarajan_pos_of_ne {X : Type*} {H : Set (X → Bool)} {v : ℕ}
    (hN : HasNatarajanDim H v) {f g : X → Bool} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) :
    0 < v := by
  have hx : ∃ x, f x ≠ g x := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨x,hx⟩ := hx
  apply hN.2 1 (fun _ => x)
  let label (_ : Fin 1) (b : Bool) := if b then g x else f x
  refine ⟨label,fun _ => by simpa [label] using hx,fun b => ?_⟩
  cases hb : b 0 with
  | false => exact ⟨f,hf,fun i => by rw [Subsingleton.elim i 0]; simp [label,hb]⟩
  | true => exact ⟨g,hg,fun i => by rw [Subsingleton.elim i 0]; simp [label,hb]⟩

/-- Theorem 3.2 in the genuinely diffuse binary model for infinite or
finite classes with a countable pointwise loss core. -/
theorem measuredAgnosticRisk_logFree_two_sided_binary_pointwiseCore {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {H : Set (X → Bool)} (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {d v n : ℕ} (hD : DS.Exact H 1 d) (hN : HasNatarajanDim H v)
    {f g : X → Bool} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) (hn : 0 < n) :
    (1/64 : ℝ)*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) ≤ measuredAgnosticRisk H n ∧
      measuredAgnosticRisk H n ≤
        4*finiteRademacherChainConstant*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
  have hv := natarajan_pos_of_ne hN hf hg hne
  have hLow := measuredAgnosticRisk_logFree_lower_of_singletons hD hN hf hg hne hn
  obtain ⟨A,hA,hBound⟩ := exists_measurable_pointwiseCore_agnosticUpper_graph hMeas hCore hv hn
    (hasGraphDim_of_bool_natarajan hN)
  refine ⟨hLow,?_⟩
  let S := {r : ℝ | ∃ D : Learner X Bool n,
    Measurable (fun sx : LabeledSample X Bool n × X => D sx.1 sx.2) ∧
      ∀ μ : Measure (X×Bool), IsProbabilityMeasure μ → measuredAgnosticExcess H μ D ≤ r}
  have hB : BddBelow S := by
    by_contra hb
    change _ ≤ sInf S at hLow
    rw [Real.sInf_of_not_bddBelow hb] at hLow
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
    have hpos : 0 < agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
      unfold agnosticEnvelope
      positivity
    linarith
  apply csInf_le hB
  refine ⟨A,hA,fun μ hμ => (hBound μ hμ).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by linarith [one_le_finiteRademacherChainConstant])
  unfold agnosticEnvelope
  exact min_le_min le_rfl (le_add_of_nonneg_left (by positivity))

end LeanPapers.DirectSums.Risk
