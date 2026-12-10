import LeanPapers.DirectSums.Risk.CountableGraphDeviation

/-! Uniform deviation on general probability spaces by finite loss signatures. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private def probabilityLaw {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ : Measure Z) [IsProbabilityMeasure μ] : Law Z where
  mass z := μ.real {z}
  mass_nonneg _ := ENNReal.toReal_nonneg
  sum_mass := by
    simpa only [integral_const,probReal_univ,one_smul,smul_eq_mul,mul_one] using
      (integral_fintype (integrable_const (μ := μ) (1 : ℝ))).symm

private theorem probabilityLaw_integral {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → ℝ) :
    (∫ z, f z ∂μ) = (probabilityLaw μ).expect f := by
  rw [integral_fintype .of_finite]
  rfl

private theorem probabilityLaw_iid_integral {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (n : ℕ) (f : (Fin n → Z) → ℝ) :
    (∫ s, f s ∂Measure.pi (fun _ : Fin n => μ)) =
      (Law.pi (fun _ : Fin n => probabilityLaw μ)).expect f := by
  rw [integral_fintype .of_finite]
  unfold Law.expect
  apply Finset.sum_congr rfl
  intro a _
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
    smul_eq_mul, Law.pi, probabilityLaw]

set_option maxHeartbeats 1000000 in
/-- For finitely many measurable loss functions, pushing forward any data law
to the finite loss signatures preserves both deviations and graph dimension.
The data distribution may be diffuse. -/
theorem measured_graph_expectedDeviation_upper_finiteClass {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {H : Set (X → Y)} [Finite ↥H]
    {d n : ℕ} (hd : 0 < d) (hG : HasGraphDim H d)
    (hLoss : ∀ f ∈ H, Measurable (booleanLoss f))
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
    (∫ s : Fin (n+1) → X × Y,
      sSup ((fun f => |empiricalLoss s f-(∫ z, error (f z.1) z.2 ∂μ)|) '' H)
      ∂Measure.pi (fun _ => μ)) ≤
        2*finiteRademacherChainConstant*Real.sqrt ((d : ℝ)/((n : ℝ)+1)) := by
  letI : Fintype ↥H := Fintype.ofFinite _
  let signature (z : X × Y) (f : ↥H) := booleanLoss f.val z
  let K := ↥(Set.range signature)
  letI : Fintype K := Fintype.ofFinite _
  let point (z : X × Y) : K := ⟨signature z,⟨z,rfl⟩⟩
  let coord (f : ↥H) (k : K) := k.val f
  let T : Set (K → Bool) := Set.range coord
  have hBool (f : X → Y) (z : X × Y) :
      booleanLoss f z = false ↔ f z.1 = z.2 := by simp [booleanLoss]
  have hExact : HasGraphDim T d := by
    constructor
    · obtain ⟨x,lab,hReal⟩ := hG.1
      refine ⟨fun i => point (x i,lab i),fun _ => false,fun b => ?_⟩
      obtain ⟨f,hf,he⟩ := hReal b
      refine ⟨coord ⟨f,hf⟩,⟨⟨f,hf⟩,rfl⟩,fun i => ?_⟩
      exact (hBool f (x i,lab i)).trans (he i)
    · intro m x hW
      let pull (i : Fin m) : X × Y := (x i).property.choose
      have hp (i : Fin m) : signature (pull i) = (x i).val := (x i).property.choose_spec
      apply hG.2 m (fun i => (pull i).1)
      obtain ⟨lab,hW⟩ := hW
      refine ⟨fun i => (pull i).2,fun b => ?_⟩
      obtain ⟨_,⟨f,rfl⟩,he⟩ := hW (fun i => if lab i then !(b i) else b i)
      refine ⟨f.val,f.property,fun i => ?_⟩
      have hi := he i
      change ((x i).val f = lab i ↔ _) at hi
      rw [← hp i] at hi
      change (booleanLoss f.val (pull i) = lab i ↔ _) at hi
      have hEq := hBool f.val (pull i)
      cases hLabel : lab i <;> cases hbit : b i <;>
        cases herr : booleanLoss f.val (pull i) <;> simp_all
  let lift (z : X × Y) : K × Bool := (point z,false)
  have hLift : Measurable lift :=
    ((measurable_pi_iff.mpr (fun f : ↥H => hLoss f.val f.property)).subtype_mk).prodMk measurable_const
  let ν := μ.map lift
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hLift.aemeasurable
  let p := probabilityLaw ν
  have hE (f : ↥H) (z : X × Y) :
      error (coord f (lift z).1) (lift z).2 = error (f.val z.1) z.2 := by
    change error (booleanLoss f.val z) false = error (f.val z.1) z.2
    by_cases he : f.val z.1 = z.2 <;> simp [booleanLoss,error,he]
  let liftPath (s : Fin (n+1) → X × Y) := fun i => lift (s i)
  have hMap : (Measure.pi (fun _ : Fin (n+1) => μ)).map liftPath =
      Measure.pi (fun _ : Fin (n+1) => ν) :=
    Measure.pi_map_pi (fun _ => hLift.aemeasurable)
  have hLiftPath : Measurable liftPath :=
    measurable_pi_iff.mpr (fun i => hLift.comp (measurable_pi_apply i))
  have hEmp (s : Fin (n+1) → X × Y) (f : ↥H) :
      empiricalLoss (liftPath s) (coord f) = empiricalLoss s f.val := by
    unfold empiricalLoss
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hE f (s i))
  have hPop (f : ↥H) :
      populationLoss p (coord f) = ∫ z, error (f.val z.1) z.2 ∂μ := by
    unfold populationLoss
    rw [← probabilityLaw_integral ν _,show ν = μ.map lift from rfl,integral_map hLift.aemeasurable
      (measurable_of_countable (fun z : K × Bool => error (coord f z.1) z.2)).aestronglyMeasurable]
    exact congrArg (fun g : X × Y → ℝ => ∫ z, g z ∂μ) (funext (hE f))
  let dev (s : Fin (n+1) → K × Bool) :=
    sSup ((fun g => |empiricalLoss s g-populationLoss p g|) '' T)
  have hDev (s : Fin (n+1) → X × Y) :
      sSup ((fun f => |empiricalLoss s f-(∫ z, error (f z.1) z.2 ∂μ)|) '' H) =
        dev (liftPath s) := by
    unfold dev
    congr 1
    ext r
    constructor
    · rintro ⟨f,hf,rfl⟩
      refine ⟨coord ⟨f,hf⟩,⟨⟨f,hf⟩,rfl⟩,?_⟩
      change |empiricalLoss (liftPath s) (coord ⟨f,hf⟩)-populationLoss p (coord ⟨f,hf⟩)| = _
      rw [hEmp,hPop]
    · rintro ⟨_,⟨f,rfl⟩,rfl⟩
      refine ⟨f.val,f.property,?_⟩
      change _ = |empiricalLoss (liftPath s) (coord f)-populationLoss p (coord f)|
      rw [hEmp,hPop]
  simp only [hDev]
  rw [← integral_map hLiftPath.aemeasurable (measurable_of_countable dev).aestronglyMeasurable,
    hMap,probabilityLaw_iid_integral ν]
  exact expected_graph_uniformDeviation_upper hd hExact p n

end LeanPapers.DirectSums.Risk
