import LeanPapers.DirectSums.Risk.GraphDeviationUpper
import LeanPapers.DirectSums.Risk.SingletonUniformDeviation
import LeanPapers.DirectSums.Risk.CountableIIDMeasure

/-! Uniform deviation for countable atomic laws by finite error-trace transport. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem atom_empiricalLoss_bounds {X Y : Type*} {n : ℕ} (hn : 0 < n)
    (f : X → Y) (s : Fin n → X×Y) : 0 ≤ empiricalLoss s f ∧ empiricalLoss s f ≤ 1 := by
  unfold empiricalLoss
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨div_nonneg (Finset.sum_nonneg (fun _ _ => error_nonneg _ _)) hn'.le, (div_le_one₀ hn').mpr ?_⟩
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => error_le_one _ _)
    _ = _ := by simp [nsmul_eq_mul]

private theorem boundedSup_deviation {X Y : Type*} {n : ℕ} {H : Set (X → Y)} (hH : H.Nonempty)
    (hn : 0 < n) (s : Fin n → X × Y) (pop : (X → Y) → ℝ)
    (hpop : ∀ f ∈ H, 0 ≤ pop f ∧ pop f ≤ 1) :
    0 ≤ sSup ((fun f => |empiricalLoss s f-pop f|) '' H) ∧ sSup ((fun f => |empiricalLoss s f-pop f|) '' H) ≤ 1 := by
  have hub (b : ℝ) (hb : b ∈ ((fun f => |empiricalLoss s f-pop f|) '' H)) : b ≤ 1 := by
    obtain ⟨f,hf,rfl⟩ := hb
    have he := atom_empiricalLoss_bounds hn f s
    have hp := hpop f hf
    exact abs_le.mpr ⟨by linarith [he.1,hp.2],by linarith [he.2,hp.1]⟩
  obtain ⟨f,hf⟩ := hH
  have h₀ := (abs_nonneg (empiricalLoss s f-pop f)).trans
    (le_csSup (show BddAbove ((fun f => |empiricalLoss s f-pop f|) '' H) from ⟨1,hub⟩) ⟨f,hf,rfl⟩)
  exact ⟨h₀,csSup_le ((show H.Nonempty from ⟨f,hf⟩).image _) hub⟩

/- Restrict the original losses to the exact atom type. The graph dimension of a
Boolean class equals its shattering dimension, allowing a sign flip at each atom. -/
private theorem restricted_error_graph_atMost {X Y : Type*} {H : Set (X → Y)} {d : ℕ}
    (h : ∀ m (x : Fin m → X), GraphShatters H x → m ≤ d) (p : FiniteAtomLaw (X × Y)) :
    ∀ m (x : Fin m → ↥p.atoms), GraphShatters ((fun f z => booleanLoss f z.val) '' H) x → m ≤ d := by
  intro m x hs
  obtain ⟨label,hSel⟩ := hs
  apply h m (fun i => (x i).val.1)
  refine ⟨fun i => (x i).val.2, fun b => ?_⟩
  obtain ⟨_,⟨f,hf,rfl⟩,he⟩ := hSel (fun i => if label i then !(b i) else b i)
  refine ⟨f,hf,fun i => ?_⟩
  have hi := he i
  cases hl : label i <;> cases hb : b i <;> by_cases hEq : f (x i).val.1 = (x i).val.2 <;>
    simp_all [booleanLoss]

/-- A finitely supported law on arbitrary types satisfies the finite graph-dimension
bound. The artificial binary classifier lives on the finite atom set only. -/
theorem finiteAtom_graph_expectedDeviation_upper {X Y : Type*} {H : Set (X → Y)} {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hG : HasGraphDim H d) (p : FiniteAtomLaw (X × Y)) :
    (Law.pi (fun _ : Fin n => p.law)).expect
      (fun s => sSup ((fun f => |empiricalLoss (fun i => (s i).val) f-p.populationLoss f|) '' H)) ≤
      2*finiteRademacherChainConstant*Real.sqrt ((d : ℝ)/(n : ℝ)) := by
  have hH : H.Nonempty := by
    obtain ⟨_,_,hSel⟩ := hG.1
    obtain ⟨f,hf,_⟩ := hSel (fun _ => false)
    exact ⟨f,hf⟩
  let F : Set (↥p.atoms → Bool) := (fun f z => booleanLoss f z.val) '' H
  have hF : F.Nonempty := hH.image _
  have hUpper : ∀ m (x : Fin m → ↥p.atoms), GraphShatters F x → m ≤ d := restricted_error_graph_atMost hG.2 p
  let K := (Finset.range (d+1)).filter (fun k => ∃ (x : Fin k → ↥p.atoms), GraphShatters F x)
  have hK₀ : 0 ∈ K := by
    obtain ⟨f,hf⟩ := hF
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Fin.elim0,Fin.elim0,fun _ => ⟨f,hf,fun i => i.elim0⟩⟩
  let k := K.max' ⟨0,hK₀⟩
  have hk := Finset.mem_filter.mp (Finset.max'_mem K ⟨0,hK₀⟩)
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk.1)
  have hkF : HasGraphDim F k := ⟨hk.2,fun m x hs =>
    Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hUpper m x hs)),x,hs⟩)⟩
  let zi (a : ↥p.atoms) : ↥p.atoms × Bool := (a,false)
  let q := p.law.map zi
  let obs (s : Fin n → ↥p.atoms × Bool) := sSup ((fun f => |empiricalLoss s f-populationLoss q f|) '' F)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hC : 1 ≤ 2*finiteRademacherChainConstant := by linarith [one_le_finiteRademacherChainConstant]
  have hExpected : (Law.pi (fun _ : Fin n => q)).expect obs ≤
      2*finiteRademacherChainConstant*Real.sqrt ((d : ℝ)/(n : ℝ)) := by
    have hb (r : Law (↥p.atoms × Bool)) : (Law.pi (fun _ : Fin n => r)).expect
        (fun s => sSup ((fun f => |empiricalLoss s f-populationLoss r f|) '' F)) ≤ 1 := by
      apply (Law.pi _).expect_le_one
      intro s
      exact (boundedSup_deviation hF hn s _ (fun g _ => ⟨r.expect_nonneg _ (fun _ => error_nonneg _ _),
        r.expect_le_one _ (fun _ => error_le_one _ _)⟩)).2
    have hu : (Law.pi (fun _ : Fin n => q)).expect obs ≤ uniformDeviation F n := by
      unfold uniformDeviation
      have hbound : BddAbove (Set.range fun r : Law (↥p.atoms × Bool) => (Law.pi (fun _ : Fin n => r)).expect
          (fun s => sSup ((fun f => |empiricalLoss s f-populationLoss r f|) '' F))) := by
        refine ⟨1,?_⟩
        rintro _ ⟨r,rfl⟩
        exact hb r
      exact le_csSup hbound (Set.mem_range_self q)
    by_cases hzero : k = 0
    · rw [hzero] at hkF
      letI : Nonempty ↥p.atoms := by
        by_contra! hE
        haveI : IsEmpty ↥p.atoms := hE
        have hmass := p.law.sum_mass
        simp [Finset.univ_eq_empty] at hmass
      have hS := (uniformDeviation_graphZero_sqrt hkF ⟨false,true,by decide⟩ hn).2
      refine hu.trans (hS.trans ?_)
      have he : 1/Real.sqrt (n : ℝ) = Real.sqrt (1/(n : ℝ)) := by rw [Real.sqrt_div (by norm_num),Real.sqrt_one]
      rw [he]
      have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hle := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hd₁ hn'.le)
      exact hle.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hC)
    · have hu' := uniformDeviation_logFree_upper (Nat.pos_of_ne_zero hzero) hkF hn
      apply hu.trans (hu'.trans _)
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
      exact (min_le_right _ _).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hkd' hn'.le))
  apply le_trans _ hExpected
  have hp : (Law.pi (fun _ : Fin n => p.law)).map (fun s i => zi (s i)) = Law.pi (fun _ : Fin n => q) := Law.map_pi _ _
  rw [← hp,Law.expect_map]
  apply (congrArg (Law.pi (fun _ : Fin n => p.law)).expect ?_).le
  funext s
  have hpop (f : X → Y) : populationLoss q (fun a => booleanLoss f a.val) = p.populationLoss f := by
    unfold populationLoss FiniteAtomLaw.populationLoss q
    rw [Law.expect_map]
    apply congrArg p.law.expect
    funext a
    change error (booleanLoss f a.val) false = error (f a.val.1) a.val.2
    by_cases he : f a.val.1 = a.val.2 <;> simp [booleanLoss,error,he]
  have hemp (f : X → Y) : empiricalLoss (fun i => zi (s i)) (fun a => booleanLoss f a.val) =
      empiricalLoss (fun i => (s i).val) f := by
    unfold empiricalLoss
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change error (booleanLoss f (s i).val) false = error (f (s i).val.1) (s i).val.2
    by_cases he : f (s i).val.1 = (s i).val.2 <;> simp [booleanLoss,error,he]
  change sSup ((fun f => |empiricalLoss (fun i => (s i).val) f-p.populationLoss f|) '' H) =
    sSup ((fun f => |empiricalLoss (fun i => zi (s i)) f-populationLoss q f|) '' F)
  congr 1
  unfold F
  rw [Set.image_image]
  have hfun : (fun f => |empiricalLoss (fun i => (s i).val) f-p.populationLoss f|) =
      (fun f => |empiricalLoss (fun i => zi (s i)) (fun a => booleanLoss f a.val)-populationLoss q (fun a => booleanLoss f a.val)|) := by
    funext f
    rw [hemp,hpop]
  exact congrArg (fun g => g '' H) hfun

private def atomicGraphDeviationAt {X Y : Type*} {n : ℕ} (H : Set (X → Y)) (p : PMF (X×Y)) (s : Fin n → X×Y) : ℝ :=
  sSup ((fun f => |empiricalLoss s f-atomicPopulationLoss p f|) '' H)

/-- The same upper rate holds under an arbitrary countably supported labeled law;
truncation controls the error of all empirical loss traces at once. -/
theorem atomic_graph_expectedDeviation_upper {X Y : Type*} {H : Set (X → Y)} {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hG : HasGraphDim H d) (p : PMF (X × Y)) :
    atomicIIDExpect p n (atomicGraphDeviationAt H p) ≤ 2*finiteRademacherChainConstant*Real.sqrt ((d : ℝ)/(n : ℝ)) := by
  have hH : H.Nonempty := by
    obtain ⟨_,_,hSel⟩ := hG.1
    obtain ⟨f,hf,_⟩ := hSel (fun _ => false)
    exact ⟨f,hf⟩
  have hbounded (s : Fin n → X×Y) : 0 ≤ atomicGraphDeviationAt H p s ∧ atomicGraphDeviationAt H p s ≤ 1 :=
    boundedSup_deviation hH hn s _ (fun f _ => atomicExpect_bounds p _ (fun z => ⟨error_nonneg _ _,error_le_one _ _⟩))
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := min (1/2 : ℝ) (ε/((n : ℝ)+1))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη₁ : η ≤ 1/2 := min_le_left _ _
  have hη₂ : η ≤ ε/((n : ℝ)+1) := min_le_right _ _
  obtain ⟨S,hS⟩ := exists_retainedAtomicMass_gt p hη
  have hS₀ : 0 < retainedAtomicMass p S := by linarith
  let q := atomicTruncate p S hS₀
  let δ := 1-retainedAtomicMass p S
  let z (s : Fin n → ↥q.atoms) := sSup ((fun f => |empiricalLoss (fun i => (s i).val) f-q.populationLoss f|) '' H)
  have hpoint (s : Fin n → ↥q.atoms) : atomicGraphDeviationAt H p (fun i => (s i).val) ≤ z s + δ := by
    unfold atomicGraphDeviationAt
    apply csSup_le (hH.image _)
    rintro _ ⟨f,hf,rfl⟩
    have hP : |atomicPopulationLoss p f-q.populationLoss f| ≤ δ := atomicPopulationLoss_truncate_abs p S hS₀ f
    have hQ : |empiricalLoss (fun i => (s i).val) f-q.populationLoss f| ≤ z s := by
      unfold z
      have hb : BddAbove ((fun g => |empiricalLoss (fun i => (s i).val) g-q.populationLoss g|) '' H) := by
        refine ⟨1,?_⟩
        rintro _ ⟨g,_,rfl⟩
        have he := atom_empiricalLoss_bounds hn g (fun i => (s i).val)
        have hp₀ : 0 ≤ q.populationLoss g := q.law.expect_nonneg _ (fun _ => error_nonneg _ _)
        have hp₁ : q.populationLoss g ≤ 1 := q.law.expect_le_one _ (fun _ => error_le_one _ _)
        exact abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
      exact le_csSup hb ⟨f,hf,rfl⟩
    let e := empiricalLoss (fun i => (s i).val) f
    calc
      |e-atomicPopulationLoss p f| = |(e-q.populationLoss f)-(atomicPopulationLoss p f-q.populationLoss f)| := by congr 1; ring
      _ ≤ |e-q.populationLoss f|+|atomicPopulationLoss p f-q.populationLoss f| := by
        simpa only [sub_zero,zero_sub,abs_neg] using
          abs_sub_le (e-q.populationLoss f) 0 (atomicPopulationLoss p f-q.populationLoss f)
      _ ≤ _ := add_le_add hQ hP
  have ht := (abs_le.mp (atomicIIDExpect_truncate_abs p S hS₀ n (atomicGraphDeviationAt H p) hbounded)).2
  have hTrunc := (Law.pi (fun _ : Fin n => q.law)).expect_mono hpoint
  rw [Law.expect_add,Law.expect_const] at hTrunc
  have hFin := finiteAtom_graph_expectedDeviation_upper hd hn hG q
  have hdelt : δ*((n : ℝ)+1) ≤ ε := (le_div_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mp
    ((by change 1-retainedAtomicMass p S ≤ η; linarith : δ ≤ η).trans hη₂)
  change atomicIIDExpect p n (atomicGraphDeviationAt H p) - _ ≤ (n : ℝ)*δ at ht
  nlinarith only [ht,hTrunc,hFin,hdelt]

/-- Worst-distribution uniform deviation for the ordinary iid product measure. -/
def measuredUniformDeviation {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (H : Set (X → Y)) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ μ : Measure (X × Y), IsProbabilityMeasure μ ∧ r =
    ∫ s : Fin n → X × Y,
      sSup ((fun f => |empiricalLoss s f-(∫ z, error (f z.1) z.2 ∂μ)|) '' H) ∂Measure.pi (fun _ => μ)}

/-- The positive-graph-dimension log-free deviation bound in the countable discrete
PAC model, with actual probability measures and iid integration. -/
theorem measuredUniformDeviation_logFree_upper {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {H : Set (X → Y)} {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hG : HasGraphDim H d) :
    measuredUniformDeviation H n ≤ 2*finiteRademacherChainConstant*min 1 (Real.sqrt ((d : ℝ)/(n : ℝ))) := by
  have hH : H.Nonempty := by
    obtain ⟨_,_,hSel⟩ := hG.1
    obtain ⟨f,hf,_⟩ := hSel (fun _ => false)
    exact ⟨f,hf⟩
  unfold measuredUniformDeviation
  apply csSup_le
  · obtain ⟨x,y,_⟩ := hG.1
    let i : Fin d := ⟨0,hd⟩
    let μ : Measure (X × Y) := Measure.dirac (x i,y i)
    exact ⟨_,μ,inferInstance,rfl⟩
  · rintro _ ⟨μ,hμ,rfl⟩
    letI : IsProbabilityMeasure μ := hμ
    let p := μ.toPMF
    have hp : p.toMeasure = μ := μ.toPMF_toMeasure
    have hpop (f : X → Y) : atomicPopulationLoss p f = ∫ z, error (f z.1) z.2 ∂μ := by
      unfold atomicPopulationLoss
      rw [atomicExpect_eq_integral p _ (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩),hp]
    have hbounded (s : Fin n → X×Y) : 0 ≤ atomicGraphDeviationAt H p s ∧ atomicGraphDeviationAt H p s ≤ 1 :=
      boundedSup_deviation hH hn s _ (fun f _ => atomicExpect_bounds p _ (fun z => ⟨error_nonneg _ _,error_le_one _ _⟩))
    have he := atomicIIDExpect_eq_integral_pi p n (atomicGraphDeviationAt H p) hbounded
    rw [hp] at he
    unfold atomicGraphDeviationAt at he
    change atomicIIDExpect p n (atomicGraphDeviationAt H p) = _ at he
    simp only [hpop] at he
    rw [← he]
    by_cases h : Real.sqrt ((d : ℝ)/(n : ℝ)) ≤ 1
    · rw [min_eq_right h]
      exact atomic_graph_expectedDeviation_upper hd hn hG p
    · rw [min_eq_left (le_of_not_ge h),mul_one]
      exact (atomicIIDExpect_bounds p n (atomicGraphDeviationAt H p) hbounded).2.trans
        (by linarith [one_le_finiteRademacherChainConstant])

end LeanPapers.DirectSums.Risk
