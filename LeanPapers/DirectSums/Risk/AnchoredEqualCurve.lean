import LeanPapers.DirectSums.Risk.AnchoredModePadding
import LeanPapers.DirectSums.Risk.AnchoredProductRate

/-! The exact equal-curve agnostic separation on countable measurable spaces. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem atomicAnchoredMode_le_curve (p : PMF (Bool × ℕ)) (n y : ℕ) :
    atomicExpectedLoss p (anchoredModeLearner (n+1)) ≤
      atomicPopulationLoss p (fun x => if x then y else 0) + finiteConstantCurve n := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := min (1/2 : ℝ) (ε/((n : ℝ)+3))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη₁ : η ≤ 1/2 := min_le_left _ _
  have hη₂ : η ≤ ε/((n : ℝ)+3) := min_le_right _ _
  obtain ⟨S,hS⟩ := exists_retainedAtomicMass_gt p hη
  have hS' : 0 < retainedAtomicMass p S := by linarith
  let q := atomicTruncate p S hS'
  have hF := finiteAtom_anchoredMode_le_curve q n y
  have hE := (abs_le.mp (atomicExpectedLoss_truncate_abs p S hS' (anchoredModeLearner (n+1)))).2
  have hP := (abs_le.mp (atomicPopulationLoss_truncate_abs p S hS' (fun x => if x then y else 0))).1
  have hδ : (1-retainedAtomicMass p S)*((n : ℝ)+3) ≤ ε :=
    (le_div_iff₀ (show 0 < (n : ℝ)+3 by positivity)).mp ((by linarith : 1-retainedAtomicMass p S ≤ η).trans hη₂)
  push_cast at hE
  nlinarith only [hF,hE,hP,hδ]

/-- The anchored class and the all-constant class have the same exact measured curve. -/
theorem measuredAgnosticRisk_anchoredNat_eq_curve (n : ℕ) :
    measuredAgnosticRisk anchoredNatConcepts (n+1) = finiteConstantCurve n := by
  have hAnchor (y : ℕ) : ∃ h ∈ anchoredNatConcepts, h true = y := ⟨fun x => if x then y else 0,⟨y,rfl⟩,by simp⟩
  apply le_antisymm _ (finiteConstantCurve_le_measuredAgnosticRisk_of_anchor true hAnchor n)
  have hH : anchoredNatConcepts.Nonempty := ⟨fun _ => 0, ⟨0,by funext x; cases x <;> rfl⟩⟩
  unfold measuredAgnosticRisk
  apply csInf_le (measuredAgnostic_guarantee_bddBelow hH _)
  refine ⟨anchoredModeLearner (n+1), measurable_of_countable _, fun μ hμ => ?_⟩
  letI : IsProbabilityMeasure μ := hμ
  let p := μ.toPMF
  let A := anchoredModeLearner (n+1)
  have hp : p.toMeasure = μ := μ.toPMF_toMeasure
  have hExp : atomicExpectedLoss p A = ∫ s : Fin (n+2) → Bool×ℕ,
      error (A (Fin.tail s) (s 0).1) (s 0).2 ∂Measure.pi (fun _ => μ) := by
    unfold atomicExpectedLoss
    rw [atomicIIDExpect_eq_integral_pi p _ _ (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩),hp]
  have hPop (h : Bool → ℕ) : atomicPopulationLoss p h = ∫ z, error (h z.1) z.2 ∂μ := by
    unfold atomicPopulationLoss
    rw [atomicExpect_eq_integral p _ (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩),hp]
  change measuredAgnosticExcess anchoredNatConcepts μ A ≤ _
  unfold measuredAgnosticExcess
  rw [← hExp,← funext hPop]
  have hi : atomicExpectedLoss p A - finiteConstantCurve n ≤ sInf (atomicPopulationLoss p '' anchoredNatConcepts) := by
    apply le_csInf (hH.image _)
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    exact sub_le_iff_le_add.mpr (atomicAnchoredMode_le_curve p n y)
  linarith only [hi]

private theorem constantNat_ds_natarajan_one :
    DS.Exact (constantConcepts Bool ℕ) 1 1 ∧ HasNatarajanDim (constantConcepts Bool ℕ) 1 := by
  let r (k : Fin 2) (_ : Fin 1) : ℕ := k.val
  let C := Finset.univ.image r
  have hr (k : Fin 2) : r k ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hri : Function.Injective r := fun _ _ h => Fin.ext (congrFun h 0)
  have hd : DS.HasDim (constantConcepts Bool ℕ) 1 1 := by
    refine ⟨⟨fun _=>true,fun _ _ _ => Subsingleton.elim _ _⟩, C,
      ⟨⟨r 0,hr 0⟩,fun _ _ i => ⟨r,hri,fun k => ⟨hr k,fun j hj => (hj (Subsingleton.elim j i)).elim⟩⟩⟩,?_⟩
    intro a ha
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨fun _ => k.val,⟨k.val,rfl⟩,fun _ => rfl⟩
  have hu : DS.AtMost (constantConcepts Bool ℕ) 1 1 := by
    intro m hm
    by_contra! h
    let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,h⟩
    have hij : j ≠ i := by intro he; have hh := congrArg Fin.val he; contradiction
    obtain ⟨x,S,hS,hreal⟩ := hm
    obtain ⟨a,ha⟩ := hS.nonempty
    obtain ⟨e,he,hrow⟩ := hS.fiber a ha i
    obtain ⟨_,⟨y₀,rfl⟩,h₀⟩ := hreal (e 0) (hrow 0).1
    obtain ⟨_,⟨y₁,rfl⟩,h₁⟩ := hreal (e 1) (hrow 1).1
    have hy : y₀ = y₁ := (h₀ j).symm.trans (((hrow 0).2 j hij).trans (((hrow 1).2 j hij).symm.trans (h₁ j)))
    exact (by decide : (0 : Fin 2) ≠ 1) (he (funext fun k => (h₀ k).trans (hy.trans (h₁ k).symm)))
  have hW : NatarajanShatters (constantConcepts Bool ℕ) (fun _ : Fin 1 => true) := by
    refine ⟨fun _ b => b.toNat,fun _ => (by decide : (0 : ℕ) ≠ 1),fun b => ⟨fun _ => (b 0).toNat,⟨(b 0).toNat,rfl⟩,?_⟩⟩
    intro i
    rw [Subsingleton.elim i 0]
  have hU : natarajanAtMost (constantConcepts Bool ℕ) 1 := by
    intro m x hm
    by_contra! h
    let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,h⟩
    have hij : j ≠ i := by intro he; have hh := congrArg Fin.val he; contradiction
    obtain ⟨lab,hne,hsel⟩ := hm
    obtain ⟨_,⟨y₀,rfl⟩,h₀⟩ := hsel (fun _ => false)
    obtain ⟨_,⟨y₁,rfl⟩,h₁⟩ := hsel (fun k => decide (k = i))
    have hj := h₁ j
    rw [decide_eq_false hij] at hj
    have hi := h₁ i
    rw [decide_eq_true rfl] at hi
    exact hne i ((h₀ i).symm.trans (((h₀ j).trans hj.symm).trans hi))
  exact ⟨⟨hd,hu⟩,⟨⟨fun _=>true,hW⟩,hU⟩⟩

/-- The common constant-class curve has the sharp inverse-square-root rate. -/
theorem measuredAgnosticRisk_constantNat_rate (n : ℕ) (hn : 0 < n) :
    (1/64 : ℝ)*Real.sqrt (1/(n : ℝ)) ≤ measuredAgnosticRisk (constantConcepts Bool ℕ) n ∧
      measuredAgnosticRisk (constantConcepts Bool ℕ) n ≤ 2*finiteAgnosticUpperConstant*Real.sqrt (1/(n : ℝ)) := by
  have h₀ : (fun _ : Bool => (0 : ℕ)) ∈ constantConcepts Bool ℕ := ⟨0,rfl⟩
  have h₁ : (fun _ : Bool => (1 : ℕ)) ∈ constantConcepts Bool ℕ := ⟨1,rfl⟩
  have hne : (fun _ : Bool => (0 : ℕ)) ≠ (fun _ => 1) := fun h => (by decide : (0 : ℕ) ≠ 1) (congrFun h false)
  obtain ⟨hlo,hhi⟩ := measuredAgnosticRisk_logFree_two_sided constantNat_ds_natarajan_one.1
    constantNat_ds_natarajan_one.2 h₀ h₁ hne hn
  let t := 1/(n : ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht₁ : t ≤ 1 := by
    unfold t
    exact (div_le_one₀ (by positivity)).mpr (by exact_mod_cast hn)
  have hs₁ := Real.sqrt_le_one.mpr ht₁
  have he : Real.sqrt t ≤ agnosticEnvelope (n : ℝ) 1 1 :=
    le_min hs₁ (le_add_of_nonneg_left ht)
  have hlt : t ≤ Real.sqrt t := by
    nlinarith [Real.sq_sqrt ht,mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr hs₁)]
  have hu : agnosticEnvelope (n : ℝ) 1 1 ≤ 2*Real.sqrt t :=
    (min_le_right (1 : ℝ) (t+Real.sqrt t)).trans (by linarith)
  push_cast at hlo hhi
  refine ⟨(mul_le_mul_of_nonneg_left he (by norm_num)).trans hlo, hhi.trans ?_⟩
  have hC : 0 ≤ finiteAgnosticUpperConstant := by unfold finiteAgnosticUpperConstant; positivity
  nlinarith only [mul_le_mul_of_nonneg_left hu hC]

/-- The two single-task curves and the constant product curve agree exactly, while
the anchored product has the dimension-dependent square-root rate. -/
theorem measuredAgnosticRisk_equalCurve_separation (r n : ℕ) (hr : 0 < r) :
    measuredAgnosticRisk (constantConcepts Bool ℕ) (n+1) = measuredAgnosticRisk anchoredNatConcepts (n+1) ∧
    measuredAgnosticRisk (constantConcepts (Fin r → Bool) (Fin r → ℕ)) (n+1) =
      measuredAgnosticRisk (constantConcepts Bool ℕ) (n+1) ∧
    ((1/64 : ℝ)*Real.sqrt (1/((n : ℝ)+1)) ≤ measuredAgnosticRisk (constantConcepts Bool ℕ) (n+1) ∧
      measuredAgnosticRisk (constantConcepts Bool ℕ) (n+1) ≤ 2*finiteAgnosticUpperConstant*Real.sqrt (1/((n : ℝ)+1))) ∧
    ((1/64 : ℝ)*min 1 (Real.sqrt ((r : ℝ)/((n : ℝ)+1))) ≤ measuredAgnosticRisk (anchoredNatProduct r) (n+1) ∧
      measuredAgnosticRisk (anchoredNatProduct r) (n+1) ≤
        2*finiteAgnosticUpperConstant*min 1 (Real.sqrt ((r : ℝ)/((n : ℝ)+1)))) := by
  refine ⟨(measuredAgnosticRisk_constants_eq_curve n).trans (measuredAgnosticRisk_anchoredNat_eq_curve n).symm,
    measuredAgnosticRisk_natConstants_product_eq r n hr, ?_,?_⟩
  · simpa only [Nat.cast_succ] using measuredAgnosticRisk_constantNat_rate (n+1) (Nat.succ_pos _)
  · simpa only [Nat.cast_succ] using measuredAgnosticRisk_anchoredNatProduct r (n+1) hr (Nat.succ_pos _)

end LeanPapers.DirectSums.Risk
