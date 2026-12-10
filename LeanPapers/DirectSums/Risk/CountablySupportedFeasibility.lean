import LeanPapers.DirectSums.Risk.CountablySupportedCells
import LeanPapers.DirectSums.Risk.FinitePriorFeasibility

/-! Finite-prior feasibility for the row-and-label compactness argument. -/

open Set MeasureTheory
open scoped ENNReal BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.CountablySupported

open FinitePrior

variable {I X A Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

abbrev pairedPath (train : I → X → A) (label : I → X → Y) (i : I) (x : X) : A × Y :=
  (train i x,label i x)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem pairedPath_measurableFibers {train : I → X → A} {label : I → X → Y}
    (hTf : ∀ i a, MeasurableSet {x | train i x = a})
    (hLf : ∀ i b, MeasurableSet {x | label i x = b}) (i : I) (p : A × Y) :
    MeasurableSet {x | pairedPath train label i x = p} := by
  have he : {x | pairedPath train label i x = p} =
      {x | train i x = p.1} ∩ {x | label i x = p.2} := by
    ext x
    exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩
  rw [he]
  exact (hTf i p.1).inter (hLf i p.2)

private def constantExtension {B J : Type*} (fixed : A × Y → B) (f : J → X → B)
    (u : (A × Y) ⊕ J) (x : X) : B :=
  u.elim fixed (fun j => f j x)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private theorem measurableAgreement_constantExtension {B J : Type*} (fixed : A × Y → B)
    {f : J → X → B} (hf : ∀ j b, MeasurableSet {x | f j x = b})
    (he : ∀ j k, MeasurableSet {x | f j x = f k x}) :
    ∀ i i', MeasurableSet {x | constantExtension fixed f i x = constantExtension fixed f i' x} := by
  intro i i'
  cases i with
  | inl p =>
    cases i' with
    | inl q =>
      by_cases h : fixed p = fixed q <;> simp [constantExtension,h]
    | inr j => simpa only [constantExtension,Sum.elim_inl,Sum.elim_inr,eq_comm] using hf j (fixed p)
  | inr j =>
    cases i' with
    | inl p => exact hf j (fixed p)
    | inr k => exact he j k

set_option maxHeartbeats 1200000 in
/-- Append a constant auxiliary target for each train-and-label pair.
The finite-rule compatibility theorem then supplies the corresponding row
measures, with identical restrictions on each realized cell. -/
theorem rowMeasures_of_finite_rule {J : Type*} [Fintype J]
    (μ : Measure X) [IsProbabilityMeasure μ] (train : I → X → A) (label : I → X → Y)
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x})
    (hTf : ∀ i a, MeasurableSet {x | train i x = a})
    (hLf : ∀ i b, MeasurableSet {x | label i x = b})
    (t : J → I) (K : X → A → Measure Y)
    (hK : Admissible μ (fun x j => train (t j) x) (fun x j => label (t j) x) K) :
    ∃ ν : A × Y → Measure X, RowBounds μ ν ∧ ∀ j (F : Finset (A × Y)),
      ENNReal.ofReal (targetAccuracy μ (fun x j => train (t j) x) (fun x j => label (t j) x) K j) ≤
        (∑ p ∈ F, ν p (cell (pairedPath train label) (pairedPath_measurableFibers hTf hLf) (t j) p).val) +
          μ (⋃ p ∈ F, (cell (pairedPath train label) (pairedPath_measurableFibers hTf hLf) (t j) p).val)ᶜ := by
  let T := constantExtension (A := A) (Y := Y) Prod.fst (train ∘ t)
  let L := constantExtension (A := A) (Y := Y) Prod.snd (label ∘ t)
  have hT' := measurableAgreement_constantExtension (A := A) (Y := Y) Prod.fst
    (f := train ∘ t) (fun j => hTf (t j)) (fun j k => hT (t j) (t k))
  have hL' := measurableAgreement_constantExtension (A := A) (Y := Y) Prod.snd
    (f := label ∘ t) (fun j => hLf (t j)) (fun j k => hL (t j) (t k))
  obtain ⟨η,hη,hPay⟩ := consistent_success_measures_of_finite_rule μ T L hT' hL'
    (Sum.inr : J → (A × Y) ⊕ J) K hK
  let ν (p : A × Y) := η (Sum.inl p)
  refine ⟨ν,?_,fun i F => ?_⟩
  · intro a G s
    let e : Y ↪ ((A × Y) ⊕ J) :=
      ⟨fun b => Sum.inl (a,b),fun _ _ he => congrArg Prod.snd (Sum.inl_injective he)⟩
    let G' := G.map e
    have hEvent : (distinctTargetEvent T L hT' hL' G').val = Set.univ := by
      ext x
      refine ⟨fun _ => Set.mem_univ _,fun _ => ⟨?_,?_⟩⟩
      · intro i hi j hj
        obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hi
        obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hj
        rfl
      · intro i hi j hj hne
        obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hi
        obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hj
        exact fun h => hne (congrArg e h)
    have hCap := hη.2.2 G' s
    rw [hEvent,Set.inter_univ] at hCap
    simpa only [G',Finset.sum_map,ν,e,Function.Embedding.coeFn_mk] using hCap
  · let C := cell (pairedPath train label) (pairedPath_measurableFibers hTf hLf) (t i)
    let U := ⋃ p ∈ F, (C p).val
    have hU : MeasurableSet U :=
      measurable_union_cells (pairedPath train label) (pairedPath_measurableFibers hTf hLf) (t i) F
    have hEq (p : A × Y) : η (Sum.inr i) (C p).val = ν p (C p).val := by
      have he : (targetAgreementEvent T L hT' hL' (Sum.inr i) (Sum.inl p)).val = (C p).val := by
        ext x
        exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
      have hA := hη.2.1 (Sum.inr i) (Sum.inl p) ⟨Set.univ,MeasurableSet.univ⟩
      simpa only [he,Set.univ_inter,ν] using hA
    change _ ≤ (∑ p ∈ F, ν p (C p).val) + μ Uᶜ
    calc
      _ = η (Sum.inr i) Set.univ := hPay i
      _ = η (Sum.inr i) U + η (Sum.inr i) Uᶜ := by
        have hd : Disjoint U Uᶜ := Set.disjoint_left.mpr (fun _ hx hy => hy hx)
        have he : U ∪ Uᶜ = Set.univ := by ext x; simp
        rw [← measure_union hd hU.compl,he]
      _ = (∑ p ∈ F, ν p (C p).val) + η (Sum.inr i) Uᶜ := by
        have hU' : η (Sum.inr i) U = ∑ p ∈ F, η (Sum.inr i) (C p).val :=
          measure_biUnion_finset (cells_pairwiseDisjoint _ _ _) (fun p _ => (C p).property)
        simp only [hU',hEq]
      _ ≤ _ := add_le_add le_rfl (hη.1 (Sum.inr i) _)

set_option maxHeartbeats 1000000 in
/-- Any strict lower bound on all finite-prior Bayes accuracies yields
finite feasibility of the atomic-label row compactness constraints. -/
theorem finite_prior_row_threshold_feasible [Nonempty I]
    (μ : Measure X) [IsProbabilityMeasure μ] (train : I → X → A) (label : I → X → Y)
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x})
    (hTf : ∀ i a, MeasurableSet {x | train i x = a})
    (hLf : ∀ i b, MeasurableSet {x | label i x = b})
    {a : ℝ} (ha : a < sInf (finitePriorValues μ (fun x i => train i x) (fun x i => label i x))) :
    ∀ G : Finset I, ∃ ν : A × Y → Measure X, RowBounds μ ν ∧ ∀ i ∈ G,
      ScoreConstraints μ (cell (pairedPath train label) (pairedPath_measurableFibers hTf hLf))
        (fun _ => ENNReal.ofReal a) ν i := by
  intro G
  let d := Classical.choice ‹Nonempty I›
  let S := insert d G
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨d,Finset.mem_insert_self _ _⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
  let e : Fin (m+1) ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hm)).symm
  let t (j : Fin (m+1)) : I := (e j).val
  let obs (x : X) (j : Fin (m+1)) := train (t j) x
  let lab (x : X) (j : Fin (m+1)) := label (t j) x
  have ho : MeasurableAgreement obs := fun i j => hT (t i) (t j)
  have hl : MeasurableAgreement lab := fun i j => hL (t i) (t j)
  have hGlobal : BddBelow (finitePriorValues μ (fun x i => train i x) (fun x i => label i x)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,u,π,rfl⟩
    exact integral_nonneg (fun x => (value_nonneg_le_one π _ _ x).1)
  have hLe : sInf (finitePriorValues μ (fun x i => train i x) (fun x i => label i x)) ≤
      sInf (Set.range (fun π : Law (Fin (m+1)) => ∫ x, value π obs lab x ∂μ)) := by
    letI : Nonempty (Law (Fin (m+1))) := ⟨Law.point 0⟩
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨π,rfl⟩
    exact csInf_le hGlobal ⟨m,t,π,rfl⟩
  have hAcc : a < targetwiseMinimaxAccuracy μ obs lab :=
    (ha.trans_le hLe).trans_eq (finite_targetwise_minimax_identity μ ho hl).symm
  have hAch : (achievable μ obs lab).Nonempty := ⟨0,zero_achievable μ obs hl⟩
  obtain ⟨c,⟨K,hK,hc⟩,hca⟩ := exists_lt_of_lt_csSup hAch hAcc
  obtain ⟨ν,hν,hScore⟩ := rowMeasures_of_finite_rule μ train label hT hL hTf hLf t K hK
  refine ⟨ν,hν,fun i hi F => ?_⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨i,Finset.mem_insert_of_mem hi⟩
  have he : t j = i := congrArg (fun p : ↥S => p.val) hj
  subst i
  exact (ENNReal.ofReal_le_ofReal (hca.le.trans (hc j))).trans (hScore j F)

end LeanPapers.DirectSums.Risk.CountablySupported
