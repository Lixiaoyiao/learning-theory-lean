import A4NamedCircleTrainingSupportNull

/-! Distinct IID slots in a single row almost surely do not record the same
ordinary circle input. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4Probability
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory Lattice
open scoped ENNReal bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool

private theorem mem_singleton_value {I : Type} (x y : Name I) :
    (x ∈ᴮ ({y} : Name I)) = (x =ᴮ y) :=
  le_antisymm (bSet.bv_symm (bSet.eq_of_mem_singleton le_rfl))
    (bSet.mem_singleton_of_eq (bSet.bv_symm le_rfl))

private def sameOrdinaryValue {I : Type} {r n : ℕ} (i : Fin r) (j k : Fin n) (z : Name I) : B I :=
  ⨆ p : Name I, (z ∈ᴮ markedCircleProductTrainCellEvent i j ({tagged 2 p} : Name I)) ⊓
    (z ∈ᴮ markedCircleProductTrainCellEvent i k ({tagged 2 p} : Name I))

private theorem sameOrdinaryValue_ext {I : Type} {r n : ℕ} (i : Fin r) (j k : Fin n) :
    bSet.B_ext (sameOrdinaryValue (I := I) i j k) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_mem_left)

/-- The same ordinary input is observed at two specified slots of the row. -/
def markedCircleSameOrdinaryTrainEvent {I : Type} {r n : ℕ} (i : Fin r) (j k : Fin n) : Name I :=
  let X := markedCircleProductTrainCarrier I r n
  bSet.subset.mk (u := X) (fun l => sameOrdinaryValue i j k (X.func l))

theorem markedCircleSameOrdinaryTrainEvent_mem_tuple {I : Type} {r n : ℕ} (i : Fin r) (j k : Fin n)
    (a : Fin r → Fin n → Name I) (ha : ∀ i j, (⊤ : B I) ≤ a i j ∈ᴮ markedCircleInputCarrier I) :
    (circleTupleName r (fun l => circleTupleName n (a l)) ∈ᴮ markedCircleSameOrdinaryTrainEvent i j k) =
      ⨆ p : Name I, (a i j =ᴮ tagged 2 p) ⊓ (a i k =ᴮ tagged 2 p) := by
  let z := circleTupleName r (fun l => circleTupleName n (a l))
  have hz : (⊤ : B I) ≤ z ∈ᴮ markedCircleProductTrainCarrier I r n :=
    circleTupleName_mem _ _ _ (fun l => circleTupleName_mem _ _ _ (ha l))
  change (z ∈ᴮ markedCircleSameOrdinaryTrainEvent i j k) = _
  unfold markedCircleSameOrdinaryTrainEvent
  rw [A4Borel.comprehension_mem_value _ _ (sameOrdinaryValue_ext i j k),top_le_iff.mp hz,top_inf_eq]
  apply iSup_congr
  intro p
  change ((z ∈ᴮ markedCircleProductTrainCellEvent i j ({tagged 2 p} : Name I)) ⊓
    (z ∈ᴮ markedCircleProductTrainCellEvent i k ({tagged 2 p} : Name I))) = _
  rw [markedCircleProductTrainCellEvent_mem_tuple i j _ a ha,
    markedCircleProductTrainCellEvent_mem_tuple i k _ a ha,mem_singleton_value,mem_singleton_value]

private theorem circleParam_eq_germ {I : Type} (f g : Sample I → G) (hf : Measurable f) (hg : Measurable g) :
    (namedCircleParam f hf =ᴮ namedCircleParam g hg) =
      (ofSet {ω | f ω = g ω} (measurableSet_eq_fun hf hg) : B I) := by
  apply le_antisymm
  · let v := (namedCircleParam f hf =ᴮ namedCircleParam g hg)
    obtain ⟨A,hA,hRep⟩ := v.property
    have h : (ofSet A hA : B I) = v := Subtype.ext hRep
    change v ≤ _
    rw [← h]
    exact (ofSet_le_iff _ _).mpr (namedCircleParam_eq_ae f g hf hg hA h.le)
  · exact namedCircleParam_congr f g hf hg _ (ae_of_all _ (fun _ h => h))

private def ordinaryCollision : Set (Input × Input) :=
  ({z | z.1.1 = 2} ∩ {z | z.2.1 = 2}) ∩ {z | z.1.2 = z.2.2}

private theorem ordinaryCollision_measurable : MeasurableSet ordinaryCollision :=
  ((measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).inter
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)).inter
    (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))

private theorem ordinaryCollision_null : ((inputLaw dyadicWeights).prod (inputLaw dyadicWeights)) ordinaryCollision = 0 := by
  rw [Measure.prod_apply ordinaryCollision_measurable]
  have h (x : Input) : inputLaw dyadicWeights (Prod.mk x ⁻¹' ordinaryCollision) = 0 := by
    by_cases hx : x.1 = 2
    · have he : Prod.mk x ⁻¹' ordinaryCollision = {ordinary x.2} := by
        ext y
        change (x.1 = 2 ∧ y.1 = 2) ∧ x.2 = y.2 ↔ y = ordinary x.2
        exact ⟨fun hy => Prod.ext hy.1.2 hy.2.symm,
          fun hy => ⟨⟨hx,congrArg Prod.fst hy⟩,(congrArg Prod.snd hy).symm⟩⟩
      rw [he,ordinary_mass_zero]
    · have he : Prod.mk x ⁻¹' ordinaryCollision = ∅ := by
        ext y
        simp only [ordinaryCollision,mem_preimage,mem_inter_iff,mem_setOf_eq,hx,false_and,mem_empty_iff_false]
      rw [he,measure_empty]
  simp only [h,lintegral_zero]

set_option maxHeartbeats 850000 in
private theorem ordinaryCollision_reading {I : Type} (f g : Sample I → Input) (hf : Measurable f) (hg : Measurable g) :
    (⨆ p : Name I, (namedMarkedCircleInput f hf =ᴮ tagged 2 p) ⊓ (namedMarkedCircleInput g hg =ᴮ tagged 2 p)) =
      ofSet ((fun ω => (f ω,g ω)) ⁻¹' ordinaryCollision) (ordinaryCollision_measurable.preimage (hf.prodMk hg)) := by
  let x := fun ω => (f ω).1.val
  let y := fun ω => (g ω).1.val
  let h := fun ω => (f ω).2
  let k := fun ω => (g ω).2
  have hx : Measurable x := (measurable_of_countable Fin.val).comp (measurable_fst.comp hf)
  have hy : Measurable y := (measurable_of_countable Fin.val).comp (measurable_fst.comp hg)
  have hh : Measurable h := measurable_snd.comp hf
  have hk : Measurable k := measurable_snd.comp hg
  let a := namedCircleParam h hh
  let b := namedCircleParam k hk
  let X := (tagName x hx =ᴮ bSet.of_nat 2)
  let Y := (tagName y hy =ᴮ bSet.of_nat 2)
  have he :
      (⨆ p : Name I, (namedMarkedCircleInput f hf =ᴮ tagged 2 p) ⊓ (namedMarkedCircleInput g hg =ᴮ tagged 2 p)) =
        (X ⊓ Y) ⊓ (a =ᴮ b) := by
    apply le_antisymm
    · apply iSup_le
      intro p
      let Δ := (namedMarkedCircleInput f hf =ᴮ tagged 2 p) ⊓ (namedMarkedCircleInput g hg =ᴮ tagged 2 p)
      have hfP : Δ ≤ bSet.pair (tagName x hx) a =ᴮ bSet.pair (bSet.of_nat 2) p := inf_le_left
      have hgP : Δ ≤ bSet.pair (tagName y hy) b =ᴮ bSet.pair (bSet.of_nat 2) p := inf_le_right
      exact le_inf (le_inf (bSet.pair_eq_pair_iff.mp hfP).1 (bSet.pair_eq_pair_iff.mp hgP).1)
        (bSet.bv_trans (bSet.pair_eq_pair_iff.mp hfP).2 (bSet.bv_symm (bSet.pair_eq_pair_iff.mp hgP).2))
    · apply le_iSup_of_le b
      exact le_inf (bSet.pair_congr (inf_le_left.trans inf_le_left : (X ⊓ Y) ⊓ (a =ᴮ b) ≤ X) inf_le_right)
        (bSet.pair_congr (inf_le_left.trans inf_le_right : (X ⊓ Y) ⊓ (a =ᴮ b) ≤ Y) bSet.bv_refl)
  rw [he]
  change (((tagName x hx =ᴮ bSet.of_nat 2) ⊓ (tagName y hy =ᴮ bSet.of_nat 2)) ⊓
    (namedCircleParam h hh =ᴮ namedCircleParam k hk)) = _
  rw [tagName_eq_checked_nat x hx 2,tagName_eq_checked_nat y hy 2,circleParam_eq_germ h k hh hk]
  simp only [← ofSet_inter]
  apply ofSet_congr _ _ _
  ext ω
  change ((f ω).1.val = 2 ∧ (g ω).1.val = 2) ∧ (f ω).2 = (g ω).2 ↔
    ((f ω).1 = 2 ∧ (g ω).1 = 2) ∧ (f ω).2 = (g ω).2
  exact ⟨fun h => ⟨⟨Fin.ext h.1.1,Fin.ext h.1.2⟩,h.2⟩,
    fun h => ⟨⟨congrArg Fin.val h.1.1,congrArg Fin.val h.1.2⟩,h.2⟩⟩

private theorem measurePreserving_row_pair {r n : ℕ} (i : Fin r) (j k : Fin (n+1)) (hjk : j ≠ k) :
    MeasurePreserving (fun xs : Fin r → Fin (n+1) → Input => (xs i j,xs i k))
      (markedCircleProductTrainLaw r (n+1)) ((inputLaw dyadicWeights).prod (inputLaw dyadicWeights)) := by
  let μ := inputLaw dyadicWeights
  have hRow : MeasurePreserving (fun xs : Fin (n+1) → Input => (xs j,xs k))
      (Measure.pi (fun _ : Fin (n+1) => μ)) (μ.prod μ) := by
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hjk.symm
    have h := (MeasurePreserving.id μ).prod (measurePreserving_eval (μ := fun _ : Fin n => μ) l)
    convert h.comp (measurePreserving_piFinSuccAbove (fun _ => μ) j) using 1
    funext xs
    exact Prod.ext rfl (congrArg xs hl.symm)
  exact hRow.comp (measurePreserving_eval (fun _ : Fin r => Measure.pi (fun _ : Fin (n+1) => μ)) i)

/-- The same-ordinary-input exception for distinct training slots belongs
to the exact exceptional family of the rectangular training law. -/
theorem sameOrdinaryTrainEvent_mem_nullFamily {I : Type} {r n : ℕ} (i : Fin r) (j k : Fin (n+1)) (hjk : j ≠ k) :
    (⊤ : B I) ≤ markedCircleSameOrdinaryTrainEvent i j k ∈ᴮ
      binaryPushforwardNullFamily (markedCircleProductTrainCarrier I r (n+1))
        (markedCircleProductTrainDecodeGraph I r (n+1)) := by
  let cell (x : Fin r → Fin (n+1) → Input) := (x i j,x i k)
  have hCell := measurePreserving_row_pair i j k hjk
  refine markedCircleTrainNullFamily_of_native_event _ (cell ⁻¹' ordinaryCollision)
    (ordinaryCollision_measurable.preimage hCell.measurable)
    ((hCell.measure_preimage ordinaryCollision_measurable.nullMeasurableSet).trans ordinaryCollision_null)
    bSet.subset.mk_subset ?_
  intro F
  let g (u : Fin r) (l : Fin (n+1)) := fun ω => fairMarkedCircleProductTrain r (n+1) (F.val ω) u l
  have hg (u l) : Measurable (g u l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply u).comp
      ((fairMarkedCircleProductTrain_measurePreserving r (n+1)).measurable.comp F.property))
  let a (u l) := namedMarkedCircleInput (g u l) (hg u l)
  have ha (u l) := namedMarkedCircleInput_mem (g u l) (hg u l)
  exact (markedCircleSameOrdinaryTrainEvent_mem_tuple i j k a ha).trans
    (ordinaryCollision_reading (g i j) (g i k) (hg i j) (hg i k))

#print axioms markedCircleSameOrdinaryTrainEvent_mem_tuple
#print axioms sameOrdinaryTrainEvent_mem_nullFamily

end A4MarkedCircle
