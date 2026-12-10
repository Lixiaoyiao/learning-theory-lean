import LeanPapers.DirectSums.Risk.MeasureRiskRestriction

/-! Finite witnesses prove the matching lower bound in the countable iid model. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- A finite trace class compatible with `H` inherits both upper dimensions. -/
private theorem witnessRestriction_atMost {X Y U V : Type*} (ix : U ↪ X) (iy : V ↪ Y)
    {T : Set (U → V)} {H : Set (X → Y)} {d v : ℕ} (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v)
    (hfit : ∀ t ∈ T, ∃ h ∈ H, ∀ a, iy (t a) = h (ix a)) : DS.AtMost T 1 d ∧ natarajanAtMost T v := by
  constructor
  · rintro m ⟨x,S,hS,hT⟩
    let lift (a : Fin m → V) (i : Fin m) := iy (a i)
    have hi : Function.Injective lift := fun a b he => funext (fun i => iy.injective (congrFun he i))
    apply hD m
    refine ⟨x.trans ix,S.image lift,⟨hS.nonempty.image _,?_⟩,?_⟩
    · intro a ha i
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e,he,hrow⟩ := hS.fiber b hb i
      exact ⟨lift ∘ e, hi.comp he, fun j => ⟨Finset.mem_image.mpr ⟨e j,(hrow j).1,rfl⟩,
        fun k hk => congrArg iy ((hrow j).2 k hk)⟩⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨f,hf,hf'⟩ := hT b hb
      obtain ⟨h,hh,hhe⟩ := hfit f hf
      exact ⟨h,hh,fun i => (congrArg iy (hf' i)).trans (hhe (x i))⟩
  · rintro m x ⟨lab,hne,hsel⟩
    apply hN m (ix ∘ x)
    refine ⟨fun i b => iy (lab i b), fun i => iy.injective.ne (hne i), fun b => ?_⟩
    obtain ⟨f,hf,hf'⟩ := hsel b
    obtain ⟨h,hh,hhe⟩ := hfit f hf
    exact ⟨h,hh,fun i => (hhe (x i)).symm.trans (congrArg iy (hf' i))⟩

/-- A finite restriction containing the actual finite dimension witnesses and a
disagreement point has both original dimensions, with all labels still in `Y`. -/
private theorem exists_finite_witnessRestriction {X Y : Type*} {H : Set (X → Y)} {d v : ℕ}
    (hD : DS.Exact H 1 d) (hN : HasNatarajanDim H v) {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) :
    ∃ (U : Finset X) (V : Finset Y) (T : Set (↥U → ↥V)), U.Nonempty ∧ V.Nonempty ∧
      DS.Exact T 1 d ∧ HasNatarajanDim T v ∧
      (∀ t ∈ T, ∃ h ∈ H, ∀ a : ↥U, (t a).val = h a.val) ∧ ∃ a ∈ T, ∃ b ∈ T, a ≠ b := by
  have hx : ∃ x, f x ≠ g x := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨xD,C,hC,hDreal⟩ := hD.1
  obtain ⟨xN,lab,hNeq,hNreal⟩ := hN.1
  have hDchoose (c : ↥C) : ∃ h ∈ H, ∀ i, c.val i = h (xD i) := hDreal c.val c.property
  choose rD rDH rDfit using hDchoose
  choose rN rNH rNfit using hNreal
  let R_D := (Finset.univ : Finset ↥C).image rD
  let R_N := (Finset.univ : Finset (Fin v → Bool)).image rN
  let R := insert f (insert g (R_D ∪ R_N))
  have hrD (c : ↥C) : rD c ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
  have hrN (b : Fin v → Bool) : rN b ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))))
  have hrF : f ∈ R := Finset.mem_insert_self _ _
  have hrG : g ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hrh (h : X → Y) (hh : h ∈ R) : h ∈ H := by
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact hf
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact hg
    rcases Finset.mem_union.mp hh with hd | hn
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
      exact rDH a
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hn
      exact rNH b
  let U := insert x (((Finset.univ : Finset (Fin d)).image xD) ∪ ((Finset.univ : Finset (Fin v)).image xN))
  let V := R.biUnion (fun h => U.image h)
  let px : ↥U := ⟨x,Finset.mem_insert_self _ _⟩
  let pD (i : Fin d) : ↥U := ⟨xD i, Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  let pN (i : Fin v) : ↥U := ⟨xN i, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  have hV (h : X → Y) (hh : h ∈ R) (a : ↥U) : h a.val ∈ V :=
    Finset.mem_biUnion.mpr ⟨h,hh,Finset.mem_image_of_mem _ a.property⟩
  let restrict (h : X → Y) (hh : h ∈ R) (a : ↥U) : ↥V := ⟨h a.val,hV h hh a⟩
  let T : Set (↥U → ↥V) := {t | ∃ h ∈ R, ∀ a : ↥U, (t a).val = h a.val}
  have ht (h : X → Y) (hh : h ∈ R) : restrict h hh ∈ T := ⟨h,hh,fun _ => rfl⟩
  have hfit (t : ↥U → ↥V) (ht : t ∈ T) : ∃ h ∈ H, ∀ a : ↥U, (t a).val = h a.val := by
    obtain ⟨h,hh,hc⟩ := ht
    exact ⟨h,hrh h hh,hc⟩
  obtain ⟨hDupper,hNupper⟩ := witnessRestriction_atMost ⟨Subtype.val,Subtype.val_injective⟩
    ⟨Subtype.val,Subtype.val_injective⟩ hD.2 hN.2 hfit
  refine ⟨U,V,T,⟨x,px.property⟩,⟨f x,hV f hrF px⟩,⟨?_,hDupper⟩,⟨?_,hNupper⟩,hfit,
    restrict f hrF, ht f hrF, restrict g hrG, ht g hrG, ?_⟩
  · let row (c : ↥C) (i : Fin d) : ↥V :=
      ⟨c.val i,(rDfit c i).symm ▸ hV (rD c) (hrD c) (pD i)⟩
    let rows := Finset.univ.image row
    have hrow (c : ↥C) : row c ∈ rows := Finset.mem_image_of_mem _ (Finset.mem_univ c)
    have hrow_inj : Function.Injective row := fun a b he =>
      Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun he i)))
    obtain ⟨a,ha⟩ := hC.nonempty
    refine ⟨⟨pD, fun i j h => xD.injective (congrArg Subtype.val h)⟩, rows,
      ⟨⟨row ⟨a,ha⟩,hrow _⟩,?_⟩,?_⟩
    · intro a ha i
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e,hinj,he⟩ := hC.fiber c.val c.property i
      let lift (j : Fin 2) : ↥C := ⟨e j,(he j).1⟩
      exact ⟨row ∘ lift, hrow_inj.comp (fun a b h => hinj (congrArg Subtype.val h)),
        fun j => ⟨hrow _, fun k hk => Subtype.ext ((he j).2 k hk)⟩⟩
    · intro a ha
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨restrict (rD c) (hrD c), ht _ (hrD c), fun i => Subtype.ext (rDfit c i)⟩
  · let newlab (i : Fin v) (b : Bool) : ↥V :=
      ⟨lab i b, rNfit (fun _ => b) i ▸ hV (rN (fun _ => b)) (hrN _) (pN i)⟩
    exact ⟨pN, newlab, fun i he => hNeq i (congrArg Subtype.val he),
      fun b => ⟨restrict (rN b) (hrN b),ht _ (hrN b),fun i => Subtype.ext (rNfit b i)⟩⟩
  · intro he
    exact hx (congrArg Subtype.val (congrFun he px))

def measuredAgnosticRisk {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (H : Set (X → Y)) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
    ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ r}

theorem constantLearner_measuredAgnosticExcess_le_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (H : Set (X → Y)) (n : ℕ) (y : Y) (μ : Measure (X × Y)) (hμ : IsProbabilityMeasure μ) :
    measuredAgnosticExcess H μ (fun (_ : LabeledSample X Y n) _ => y) ≤ 1 := by
  letI : IsProbabilityMeasure μ := hμ
  have hpop : 0 ≤ sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' H) := by
    apply Real.sInf_nonneg
    rintro _ ⟨f,_,rfl⟩
    exact integral_nonneg (fun z => error_nonneg _ _)
  let p := Measure.pi (fun _ : Fin (n+1) => μ)
  let f (s : Fin (n+1) → X × Y) := error y (s 0).2
  have hLoss : (∫ s, f s ∂p) ≤ 1 := by
    by_cases hf : Integrable f p
    · have hp : (∫ _ : Fin (n+1) → X × Y, (1:ℝ) ∂p) = 1 := by simp [p]
      rw [← hp]
      exact integral_mono hf (integrable_const _) (fun s => error_le_one _ _)
    · rw [integral_undef hf]
      norm_num
  exact (sub_le_self _ hpop).trans hLoss

/-- The finite-dimensional lower bound uses only finitely supported laws. It holds
on measurable spaces with measurable singletons, including standard Borel spaces. -/
theorem measuredAgnosticRisk_logFree_lower_of_singletons {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {H : Set (X → Y)} {d v n : ℕ} (hD : DS.Exact H 1 d) (hN : HasNatarajanDim H v)
    {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) (hn : 0 < n) :
    (1/64 : ℝ)*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) ≤ measuredAgnosticRisk H n := by
  obtain ⟨U,V,T,hU,hV,hTD,hTN,hfit,a,ha,b,hb,hab⟩ := exists_finite_witnessRestriction hD hN hf hg hne
  letI : Nonempty ↥U := hU.coe_sort
  letI : Nonempty ↥V := hV.coe_sort
  let y : Y := (Classical.choice ‹Nonempty ↥V›).val
  apply (agnosticRisk_logFree_lower hTD hTN ha hb hab hn).trans
  unfold measuredAgnosticRisk
  refine le_csInf ⟨1,fun _ _ => y,measurable_const,constantLearner_measuredAgnosticExcess_le_one H n y⟩ ?_
  rintro r ⟨A,_,hA⟩
  exact finite_agnosticRisk_le_countable_bound ⟨Subtype.val,Subtype.val_injective⟩ ⟨Subtype.val,Subtype.val_injective⟩
    ⟨a,ha⟩ hfit A hA

/-- Both halves of the log-free theorem on countable discrete spaces, for its
positive finite dimensions and every positive sample size. -/
theorem measuredAgnosticRisk_logFree_two_sided {X Y : Type*}
    [Countable X] [Countable Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {H : Set (X → Y)} {d v n : ℕ}
    (hD : DS.Exact H 1 d) (hN : HasNatarajanDim H v) {f g : X → Y}
    (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) (hn : 0 < n) :
    (1/64 : ℝ)*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) ≤ measuredAgnosticRisk H n ∧
      measuredAgnosticRisk H n ≤ finiteAgnosticUpperConstant*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
  obtain ⟨U,V,T,hU,hV,hTD,hTN,hfit,a,ha,b,hb,hab⟩ := exists_finite_witnessRestriction hD hN hf hg hne
  letI : Nonempty ↥U := hU.coe_sort
  letI : Nonempty ↥V := hV.coe_sort
  letI : Nonempty Y := ⟨(Classical.choice ‹Nonempty ↥V›).val⟩
  have hpos : 0 < agnosticRisk T n :=
    (by positivity : 0 < 1 / Real.sqrt ((n : ℝ)+1)/16).trans_le (agnosticRisk_lower_of_ne ha hb hab n)
  have hd : 0 < d := by
    by_contra! hh
    obtain rfl : d = 0 := by omega
    have he := agnosticRisk_eq_zero_of_dimension_zero ⟨a,ha⟩ (Or.inl hTD.2) n
    linarith
  have hv : 0 < v := by
    by_contra! hh
    obtain rfl : v = 0 := by omega
    have he := agnosticRisk_eq_zero_of_dimension_zero ⟨a,ha⟩ (Or.inr hTN.2) n
    linarith
  let C := finiteAgnosticUpperConstant*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ)
  have hUp : ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ C :=
    exists_deterministic_countableMeasure_agnosticUpper ⟨f,hf⟩ hd hD.2 hN.2 hv hn
  have hTransport (r : ℝ) (h : ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ r) : agnosticRisk T n ≤ r := by
    obtain ⟨A,_,hA⟩ := h
    exact finite_agnosticRisk_le_countable_bound ⟨Subtype.val,Subtype.val_injective⟩ ⟨Subtype.val,Subtype.val_injective⟩
      ⟨a,ha⟩ hfit A hA
  unfold measuredAgnosticRisk
  refine ⟨(agnosticRisk_logFree_lower hTD hTN ha hb hab hn).trans ?_, ?_⟩
  · exact le_csInf ⟨C,hUp⟩ hTransport
  · exact csInf_le ⟨agnosticRisk T n, hTransport⟩ hUp

end LeanPapers.DirectSums.Risk
