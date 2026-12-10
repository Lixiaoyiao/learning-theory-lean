import A4CompletedBinaryProbability
import A4NamedSectionBorelCantelli
import A4NamedCircleProbabilityIID

/-! Borel–Cantelli directly from the completed probability graph. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Filter Lattice A4CodedNull
open scoped bSet Flypitch ENNReal

noncomputable section

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (B I)

namespace A4Probability

private theorem limsup_coordinate_mem {I : Type} (E : ℕ → SectionData I) (j : I) :
    let F := binaryLimsupSection E
    (randomRealName j ∈ᴮ namedBinarySection F.val F.property) =
      ⨅ k : ℕ, ⨆ n : {n : ℕ // k ≤ n}, randomRealName j ∈ᴮ namedBinarySection (E n).val (E n).property := by
  let f (ω : Sample I) := ω j
  have hf : Measurable f := measurable_pi_apply j
  dsimp only
  rw [show randomRealName j = measurableBinaryName f hf from rfl]
  simp_rw [namedBinarySection_mem_measuredPoint,← ofSet_iUnion,← ofSet_iInter]
  apply ofSet_congr _ _ _
  ext ω
  simp only [mem_preimage,mem_iInter,mem_iUnion,binaryLimsupSection]

/-- With summable checked upper bounds on the probabilities in the
actual completed graph, a fresh named binary point belongs to only finitely
many bad events under the forcing condition. The same fresh coordinate
avoids all of the completion exceptions. -/
theorem completedBinaryBorelCantelli_fresh {I : Type} (A : Set (Sample I)) (hA : MeasurableSet A)
    (events p : ℕ → Name I) (q : ℕ → ℚ)
    (hProb : ∀ n, (ofSet A hA : B I) ≤ bSet.pair (events n) (p n) ∈ᴮ completedBinaryProbabilityGraph I)
    (hCap : ∀ n, (ofSet A hA : B I) ≤ (rationalNameTag (q n) ∈ᴮ p n)ᶜ)
    (hSum : (∑' n, ENNReal.ofReal (q n : ℝ)) ≠ ∞) :
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S,
      (ofSet A hA : B I) ⊓ (⨅ k : ℕ, ⨆ n : {n : ℕ // k ≤ n}, randomRealName j ∈ᴮ events n) = ⊥ := by
  let Γ : B I := ofSet A hA
  choose E N hN hOff hp using fun n => completedBinaryProbabilityGraph_represents (hProb n)
  have hMass (n : ℕ) : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A →
      fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E n).val) ≤ ENNReal.ofReal (q n : ℝ) := by
    let f : Sample I → ℝ := fun ω => fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' (E n).val)
    have hf : Measurable f := (measurable_measure_prodMk_left (E n).property).ennreal_toReal
    have hExt : bSet.B_ext (fun x : Name I => (rationalNameTag (q n) ∈ᴮ x)ᶜ) := by
      have hImp : bSet.B_ext (fun x : Name I => (rationalNameTag (q n) ∈ᴮ x) ⟹ (⊥ : B I)) :=
        bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const)
      simpa only [imp_bot] using hImp
    have hCap' : Γ ≤ (rationalNameTag (q n) ∈ᴮ measurableRationalCutName f hf)ᶜ :=
      bSet.bv_rw'' (hp n) (hCap n) hExt
    rw [measurableRationalCutName_mem_tag,← ofSet_compl] at hCap'
    filter_upwards [(ofSet_le_iff _ _).mp hCap'] with ω hω ha
    have hh : f ω ≤ (q n : ℝ) := le_of_not_gt (hω ha)
    exact (ENNReal.ofReal_toReal (measure_ne_top fairBinaryRealMeasure _)).symm.le.trans (ENNReal.ofReal_le_ofReal hh)
  have hSeries : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A →
      (∑' n, fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E n).val)) ≠ ∞ := by
    filter_upwards [ae_all_iff.mpr hMass] with ω hω ha
    exact (ENNReal.tsum_le_tsum (fun n => hω n ha)).trans_lt (lt_top_iff_ne_top.mpr hSum) |>.ne
  obtain ⟨U,hU,hFresh⟩ := namedBinaryLimsupSection_fresh E A hA hSeries
  obtain ⟨c,hValid,hCover⟩ := countable_named_union_cover N hN
  obtain ⟨V,hV,hMiss⟩ := randomNullCode_fresh c
  refine ⟨U ∪ V,hU.union hV,fun j hj => ?_⟩
  have hjU : j ∉ U := fun h => hj (Or.inl h)
  have hjV : j ∉ V := fun h => hj (Or.inr h)
  let z := randomRealName j
  have hz : (⊤ : B I) ≤ z ∈ᴮ binaryCarrier I := bSet.bv_powerset_spec.mp (randomRealName_subset_omega j)
  have hTransfer (n : ℕ) : Γ ⊓ (z ∈ᴮ events n) ≤ z ∈ᴮ namedBinarySection (E n).val (E n).property := by
    have hBot : Γ ⊓ (z ∈ᴮ N n) ≤ ⊥ := (le_inf (inf_le_left.trans hValid) (hCover n z)).trans (hMiss j hjV).le
    have hOutside : Γ ≤ (z ∈ᴮ N n)ᶜ :=
      le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr hBot)
    have hEq := (le_inf ((le_inf ((hOff n).trans (iInf_le _ z)) (le_top.trans hz)).trans bv_imp_elim)
      hOutside).trans bv_imp_elim
    have hImp : Γ ≤ (z ∈ᴮ events n) ⟹ (z ∈ᴮ namedBinarySection (E n).val (E n).property) := by
      simpa only [himp_eq,_root_.imp,sup_comm] using (hEq.trans inf_le_right)
    exact (le_inf (inf_le_left.trans hImp) inf_le_right).trans bv_imp_elim
  have hLe : Γ ⊓ (⨅ k : ℕ, ⨆ n : {n : ℕ // k ≤ n}, z ∈ᴮ events n) ≤
      ⨅ k : ℕ, ⨆ n : {n : ℕ // k ≤ n}, z ∈ᴮ namedBinarySection (E n).val (E n).property := by
    refine le_iInf fun k => (inf_le_inf_left Γ (iInf_le _ k)).trans ?_
    rw [inf_iSup_eq']
    exact iSup_le fun n => (hTransfer n).trans (le_iSup
      (fun r : {r : ℕ // k ≤ r} => z ∈ᴮ namedBinarySection (E r).val (E r).property) n)
  apply le_antisymm _ bot_le
  exact (le_inf inf_le_left (hLe.trans_eq (limsup_coordinate_mem E j).symm)).trans (hFresh j hjU).le

#print axioms completedBinaryBorelCantelli_fresh

end A4Probability

namespace A4MarkedCircle

/-- Apply the completed Borel–Cantelli theorem to actual named IID
training tuples sampled from a fresh coordinate by the marked-circle decoder. -/
theorem markedCircleIIDBorelCantelli_fresh {I : Type} (A : Set (Sample I)) (hA : MeasurableSet A) (n : ℕ)
    (events p : ℕ → Name I) (q : ℕ → ℚ)
    (hProb : ∀ k, (ofSet A hA : B I) ≤ bSet.pair (events k) (p k) ∈ᴮ markedCircleIIDProbabilityGraph I n)
    (hCap : ∀ k, (ofSet A hA : B I) ≤ (rationalNameTag (q k) ∈ᴮ p k)ᶜ)
    (hSum : (∑' k, ENNReal.ofReal (q k : ℝ)) ≠ ∞) :
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S,
      (ofSet A hA : B I) ⊓ (⨅ k : ℕ, ⨆ r : {r : ℕ // k ≤ r},
        namedMarkedCircleIIDReading n ⟨fun ω : Sample I => ω j,measurable_pi_apply j⟩ ∈ᴮ events r) = ⊥ := by
  let decoder := markedCircleIIDDecodeGraph I n
  let pre k := binaryDecoderPreimage decoder (events k)
  have hPre (k : ℕ) : (ofSet A hA : B I) ≤ bSet.pair (pre k) (p k) ∈ᴮ A4Probability.completedBinaryProbabilityGraph I := by
    have h := hProb k
    rw [markedCircleIIDProbabilityGraph,binaryPushforwardCompletedProbabilityGraph_pair] at h
    exact h.trans inf_le_right
  obtain ⟨S,hS,hFresh⟩ := A4Probability.completedBinaryBorelCantelli_fresh A hA pre p q hPre hCap hSum
  refine ⟨S,hS,fun j hj => ?_⟩
  let read : BinaryReading I := ⟨fun ω => ω j,measurable_pi_apply j⟩
  have h := hFresh j hj
  simp_rw [show randomRealName j = binaryReadingName read from rfl,pre,decoder,
    markedCircleIIDPreimage_mem_reading] at h
  exact h

#print axioms markedCircleIIDBorelCantelli_fresh

end A4MarkedCircle
