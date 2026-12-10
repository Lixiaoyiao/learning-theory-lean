import LeanPapers.DirectSums.Risk.FiniteConstantModeRisk
import LeanPapers.DirectSums.Risk.CountableLogFreeLower

/-! The same exact constant-class curve on every infinite countable label set. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- Worst mode regret over arbitrary finite probability vectors, for `n+1` observations. -/
def finiteConstantCurve (n : ℕ) : ℝ :=
  sSup {a : ℝ | ∃ k : ℕ, ∃ p : Law (Fin (k+1)), a = finiteModalRegret p n}

private theorem finiteConstantCurve_nonempty (n : ℕ) :
    {a : ℝ | ∃ k : ℕ, ∃ p : Law (Fin (k+1)), a = finiteModalRegret p n}.Nonempty :=
  ⟨_,0,Law.point (0 : Fin 1),rfl⟩

private theorem finiteConstantCurve_bdd (n : ℕ) :
    BddAbove {a : ℝ | ∃ k : ℕ, ∃ p : Law (Fin (k+1)), a = finiteModalRegret p n} := by
  refine ⟨1,?_⟩
  rintro _ ⟨k,p,rfl⟩
  exact (finiteModalRegret_bounds p n).2

theorem finiteConstantCurve_nonneg (n : ℕ) : 0 ≤ finiteConstantCurve n := by
  exact (finiteModalRegret_bounds (Law.point (0 : Fin 1)) n).1.trans
    (le_csSup (finiteConstantCurve_bdd n) ⟨0,Law.point (0 : Fin 1),rfl⟩)

theorem finiteModalRegret_map_equiv {Y Z : Type*} [Fintype Y] [Fintype Z] (p : Law Y) (n : ℕ) (e : Y ≃ Z) :
    finiteModalRegret (p.map e) n = finiteModalRegret p n := by
  have hm : ∀ y, (p.map e).mass (e y) = p.mass y := Law.mass_map_inj p e e.injective
  have hb : finiteLabelBestMass (p.map e) = finiteLabelBestMass p := by
    unfold finiteLabelBestMass
    congr 1
    ext a
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨z,(hm z).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨e y,hm y⟩
  have hp : (Law.pi (fun _ : Fin (n+1) => p)).map (fun s i => e (s i)) = Law.pi (fun _ : Fin (n+1) => p.map e) :=
    Law.map_pi _ _
  unfold finiteModalRegret
  rw [hb, ← hp, Law.expect_map]
  congr 1
  apply congrArg (Law.pi fun _ : Fin (n+1) => p).expect
  funext s
  change (p.map e).mass (empiricalLabelMode (e ∘ s)) = _
  rw [empiricalLabelMode_comp_injective s e e.injective, hm]

theorem finiteModalRegret_le_curve {Y : Type*} [Fintype Y] [Nonempty Y] (p : Law Y) (n : ℕ) :
    finiteModalRegret p n ≤ finiteConstantCurve n := by
  let k := Fintype.card Y - 1
  have hk : Fintype.card Y = k+1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let e : Y ≃ Fin (k+1) := Fintype.equivFinOfCardEq hk
  exact le_csSup (finiteConstantCurve_bdd n) ⟨k,p.map e,(finiteModalRegret_map_equiv p n e).symm⟩

/-- An anchor realizing every label gives the exact universal mode lower bound. -/
theorem finiteConstantCurve_le_measuredAgnosticRisk_of_anchor {X Y : Type*} [Countable X] [Countable Y] [Infinite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {H : Set (X → Y)} (x : X) (hanchor : ∀ y : Y, ∃ h ∈ H, h x = y) (n : ℕ) :
    finiteConstantCurve n ≤ measuredAgnosticRisk H (n+1) := by
  let iy : ℕ ↪ Y := Infinite.natEmbedding Y
  let ix : Unit ↪ X := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
  let y₀ := iy 0
  obtain ⟨h₀,hh₀,_⟩ := hanchor y₀
  unfold measuredAgnosticRisk
  apply le_csInf
  · refine ⟨1, (fun _ _ => y₀), measurable_of_countable _, fun μ hμ => ?_⟩
    letI : IsProbabilityMeasure μ := hμ
    let p := μ.toPMF
    let f (s : Fin (n+2) → X × Y) := error y₀ (s 0).2
    have hp : p.toMeasure = μ := μ.toPMF_toMeasure
    have he := atomicIIDExpect_eq_integral_pi p (n+2) f (fun s => ⟨error_nonneg _ _,error_le_one _ _⟩)
    rw [hp] at he
    have hu := (atomicIIDExpect_bounds p (n+2) f (fun s => ⟨error_nonneg _ _,error_le_one _ _⟩)).2
    rw [he] at hu
    have hbase : 0 ≤ sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' H) := by
      apply le_csInf ((show H.Nonempty from ⟨h₀,hh₀⟩).image _)
      rintro _ ⟨h,_,rfl⟩
      exact integral_nonneg (fun z => error_nonneg _ _)
    exact (sub_le_self _ hbase).trans hu
  · rintro b ⟨A,_,hA⟩
    unfold finiteConstantCurve
    apply csSup_le (finiteConstantCurve_nonempty n)
    rintro _ ⟨k,p,rfl⟩
    let e : Fin (k+1) ↪ Y := ⟨fun i => iy i.val, fun i j h => Fin.ext (iy.injective h)⟩
    have hT : (constantConcepts Unit (Fin (k+1))).Nonempty := ⟨fun _ => 0, 0, rfl⟩
    have hfit (t : Unit → Fin (k+1)) (ht : t ∈ constantConcepts Unit (Fin (k+1))) :
        ∃ h ∈ H, ∀ a : Unit, e (t a) = h (ix a) := by
      obtain ⟨j,rfl⟩ := ht
      obtain ⟨h,hh,hx⟩ := hanchor (e j)
      exact ⟨h,hh,fun _ => hx.symm⟩
    exact (finiteModalRegret_le_agnosticRisk_constants () p n).trans
      (finite_agnosticRisk_le_countable_bound ix e hT hfit A hA)

theorem finiteMode_error_expect {Y : Type*} [Fintype Y] (p : Law Y) (n : ℕ) :
    (Law.pi (fun _ : Fin (n+2) => p)).expect (fun s => error (empiricalLabelMode (Fin.tail s)) (s 0)) =
      1-(Law.pi (fun _ : Fin (n+1) => p)).expect (fun s => p.mass (empiricalLabelMode s)) := by
  rw [Law.expect_iid_insert p 0]
  simp only [Fin.insertNth_zero',Fin.tail_cons,Fin.cons_zero,Law.expect_error_label,Law.expect_sub,Law.expect_const]

/-- Mode's atomic expected error is at most any constant's error plus the universal
finite-vector curve. The finite approximation is used only in the proof. -/
theorem atomicMode_error_le_curve {Y : Type*} (p : PMF Y) (n : ℕ) (y : Y) :
    atomicIIDExpect p (n+2) (fun s => error (empiricalLabelMode (Fin.tail s)) (s 0)) ≤
      atomicExpect p (error y) + finiteConstantCurve n := by
  let loss (s : Fin (n+2) → Y) := error (empiricalLabelMode (Fin.tail s)) (s 0)
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := min (1/2 : ℝ) (ε/((n : ℝ)+3))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  obtain ⟨S,hS⟩ := exists_retainedAtomicMass_gt p hη
  have hS' : 0 < retainedAtomicMass p S := by
    linarith [show η ≤ 1/2 from min_le_left _ _]
  have hne : S.Nonempty := by
    by_contra h
    have hs := Finset.not_nonempty_iff_eq_empty.mp h
    simp [retainedAtomicMass,hs] at hS'
  letI : Nonempty ↥S := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let q : Law ↥S := (atomicTruncate p S hS').law
  let δ := 1-retainedAtomicMass p S
  have hB := (abs_le.mp (atomicIIDExpect_truncate_abs p S hS' (n+2) loss (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩))).2
  have hC := (abs_le.mp (atomicExpect_truncate_abs p S hS' (error y) (fun z => ⟨error_nonneg _ _,error_le_one _ _⟩))).1
  have hδ : δ*((n : ℝ)+3) ≤ ε := by
    have h := (by change 1-retainedAtomicMass p S ≤ η; linarith : δ ≤ η).trans (min_le_right _ _)
    exact (le_div_iff₀ (show 0 < (n : ℝ)+3 by positivity)).mp h
  let modeErr := (Law.pi (fun _ : Fin (n+2) => q)).expect (fun s => loss (fun i => (s i).val))
  have hEq : modeErr = 1-(Law.pi (fun _ : Fin (n+1) => q)).expect (fun s => q.mass (empiricalLabelMode s)) := by
    have h := finiteMode_error_expect q n
    apply Eq.trans _ h
    unfold modeErr loss
    apply congrArg (Law.pi (fun _ : Fin (n+2) => q)).expect
    funext s
    change error (empiricalLabelMode (Subtype.val ∘ Fin.tail s)) (s 0).val =
      error (empiricalLabelMode (Fin.tail s)) (s 0)
    rw [empiricalLabelMode_comp_injective _ _ Subtype.val_injective]
    by_cases he : empiricalLabelMode (Fin.tail s) = s 0
    · simp [error,he]
    · simp [error,he,Subtype.val_injective.ne he]
  have hModeBound : modeErr ≤ q.expect (fun a => error y a.val) + finiteConstantCurve n := by
    by_cases hy : y ∈ S
    · let z : ↥S := ⟨y,hy⟩
      have he : q.expect (fun a => error y a.val) = 1-q.mass z := by
        rw [← Law.expect_error_label q z]
        apply congrArg q.expect
        funext w
        by_cases h : z = w
        · have hv : y = w.val := congrArg Subtype.val h
          simp only [error,if_pos h,if_pos hv]
        · have hv : y ≠ w.val := Subtype.val_injective.ne h
          simp only [error,if_neg h,if_neg hv]
      rw [hEq,he]
      have h := finiteModalRegret_le_curve q n
      unfold finiteModalRegret at h
      linarith [labelMass_le_finiteLabelBestMass q z]
    · have he : q.expect (fun a => error y a.val) = 1 := by
        have h (a : ↥S) : error y a.val = 1 := by
          have hh : y ≠ a.val := fun he => hy (he.symm ▸ a.property)
          simp [error,hh]
        simp only [h,Law.expect_const]
      rw [he]
      have hlo := (Law.pi (fun _ : Fin (n+2) => q)).expect_le_one (fun s => loss (fun i => (s i).val))
        (fun _ => error_le_one _ _)
      exact hlo.trans (by linarith [finiteConstantCurve_nonneg n])
  change atomicIIDExpect p (n+2) loss-modeErr ≤ ((n+2 : ℕ) : ℝ)*δ at hB
  change -δ ≤ atomicExpect p (error y)-q.expect (fun a => error y a.val) at hC
  push_cast at hB
  change atomicIIDExpect p (n+2) loss ≤ _
  nlinarith only [hB,hC,hModeBound,hδ]

/-- Lower boundedness of the feasible expected-excess guarantees for any nonempty class. -/
theorem measuredAgnostic_guarantee_bddBelow {X Y : Type*} [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {H : Set (X → Y)} (hH : H.Nonempty) (n : ℕ) :
    BddBelow {r : ℝ | ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ r} := by
  obtain ⟨f,hf⟩ := hH
  let x := Classical.choice ‹Nonempty X›
  let μ : Measure (X × Y) := Measure.dirac (x,f x)
  refine ⟨0,?_⟩
  rintro b ⟨A,_,hA⟩
  have hbase : sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' H) = 0 := by
    have hmin (a : ℝ) (ha : a ∈ ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' H)) : 0 ≤ a := by
      obtain ⟨h,_,rfl⟩ := ha
      exact integral_nonneg (fun _ => error_nonneg _ _)
    have hmem : (0 : ℝ) ∈ ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' H) :=
      ⟨f,hf,by simp [μ,integral_dirac,error]⟩
    exact le_antisymm (csInf_le ⟨0,hmin⟩ hmem) (le_csInf ⟨0,hmem⟩ hmin)
  have he := hA μ inferInstance
  rw [measuredAgnosticExcess,hbase,sub_zero] at he
  exact (integral_nonneg (fun s => error_nonneg (A (Fin.tail s) (s 0).1) (s 0).2)).trans he

/-- On any infinite countable label set, constant concepts have exactly the
finite-vector mode curve, independently of the input type. -/
theorem measuredAgnosticRisk_constants_eq_curve {X Y : Type*} [Nonempty X] [Countable X] [Countable Y] [Infinite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (n : ℕ) : measuredAgnosticRisk (constantConcepts X Y) (n+1) = finiteConstantCurve n := by
  let x := Classical.choice ‹Nonempty X›
  have hanchor (y : Y) : ∃ h ∈ constantConcepts X Y, h x = y := ⟨fun _ => y,⟨y,rfl⟩,rfl⟩
  apply le_antisymm _ (finiteConstantCurve_le_measuredAgnosticRisk_of_anchor x hanchor n)
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  let A : Learner X Y (n+1) := fun s _ => empiricalLabelMode (fun i => (s i).2)
  unfold measuredAgnosticRisk
  apply csInf_le (measuredAgnostic_guarantee_bddBelow (show (constantConcepts X Y).Nonempty from ⟨fun _ => y₀, y₀, rfl⟩) _)
  refine ⟨A,measurable_of_countable _,fun μ hμ => ?_⟩
  letI : IsProbabilityMeasure μ := hμ
  let ν := μ.map Prod.snd
  have hm : Measurable (Prod.snd : X × Y → Y) := measurable_snd
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hm.aemeasurable
  let p := ν.toPMF
  have hp : p.toMeasure = ν := ν.toPMF_toMeasure
  let loss (s : Fin (n+2) → Y) := error (empiricalLabelMode (Fin.tail s)) (s 0)
  let J (s : Fin (n+2) → X × Y) : Fin (n+2) → Y := fun i => (s i).2
  have hmap : (Measure.pi (fun _ : Fin (n+2) => μ)).map J = Measure.pi (fun _ : Fin (n+2) => ν) :=
    Measure.pi_map_pi (fun _ => hm.aemeasurable)
  have hE : (∫ s : Fin (n+2) → X × Y, error (A (Fin.tail s) (s 0).1) (s 0).2 ∂Measure.pi (fun _ => μ)) =
      atomicIIDExpect p (n+2) loss := by
    have h := atomicIIDExpect_eq_integral_pi p (n+2) loss (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩)
    rw [hp, ← hmap, integral_map (measurable_of_countable J).aemeasurable (measurable_of_countable loss).aestronglyMeasurable] at h
    exact h.symm
  unfold measuredAgnosticExcess
  rw [hE]
  have hle : atomicIIDExpect p (n+2) loss - finiteConstantCurve n ≤
      sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' constantConcepts X Y) := by
    apply le_csInf ((show (constantConcepts X Y).Nonempty from ⟨fun _ => y₀,y₀,rfl⟩).image _)
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    have he : atomicExpect p (error y) = ∫ z : X × Y, error y z.2 ∂μ := by
      rw [atomicExpect_eq_integral p _ (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩),hp]
      exact integral_map hm.aemeasurable (measurable_of_countable (error y)).aestronglyMeasurable
    exact (sub_le_iff_le_add.mpr (atomicMode_error_le_curve p n y)).trans_eq he
  linarith only [hle]

/-- Products of the constant class retain the exact single-task curve. -/
theorem measuredAgnosticRisk_natConstants_product_eq (r n : ℕ) (hr : 0 < r) :
    measuredAgnosticRisk (constantConcepts (Fin r → Bool) (Fin r → ℕ)) (n+1) =
      measuredAgnosticRisk (constantConcepts Bool ℕ) (n+1) := by
  let i : Fin r := ⟨0,hr⟩
  letI : Infinite (Fin r → ℕ) := Infinite.of_injective (fun a : ℕ => fun _ : Fin r => a)
    (fun _ _ he => congrFun he i)
  rw [measuredAgnosticRisk_constants_eq_curve, measuredAgnosticRisk_constants_eq_curve]

end LeanPapers.DirectSums.Risk
