import A4NamedCircleLabels
import A4NamedCircleProbabilityNames
import A4NamedBooleanChoices

/-! Native measured readings of internal circle targets and label evaluation. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers
open LeanPapers.DirectSums.Risk.MeasurableEventGerm MeasureTheory Set Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

set_option maxHeartbeats 3200000

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool

private theorem measuredFinTag {I : Type} {k : ℕ} {f : Sample I → Fin k × G} (hf : Measurable f) :
    Measurable (fun ω => (f ω).1.val) :=
  (measurable_of_countable Fin.val).comp (measurable_fst.comp hf)

def namedCircleDatum {I : Type} {k : ℕ} (f : Sample I → Fin k × G) (hf : Measurable f) : Name I :=
  bSet.pair (tagName (fun ω => (f ω).1.val) (measuredFinTag hf))
    (namedCircleParam (fun ω => (f ω).2) (measurable_snd.comp hf))

theorem namedCircleDatum_mem {I : Type} {k : ℕ} (f : Sample I → Fin k × G) (hf : Measurable f) :
    (⊤ : B I) ≤ namedCircleDatum f hf ∈ᴮ bSet.prod (finiteTagCarrier I k) (circleParamSpace I) :=
  bSet.prod_mem (tagName_mem_of_range _ (measuredFinTag hf) (fun _ => Fin.isLt _)) (namedCircleParam_mem _ _)

theorem namedCircleDatum_eq_of_ae {I : Type} {k : ℕ} (f g : Sample I → Fin k × G) (hf : Measurable f) (hg : Measurable g)
    {A : Set (Sample I)} (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → f ω = g ω) :
    (ofSet A hA : B I) ≤ namedCircleDatum f hf =ᴮ namedCircleDatum g hg :=
  bSet.pair_congr (tagName_eq_of_ae_on _ _ (measuredFinTag hf) (measuredFinTag hg) hA
    (h.mono fun _ hm hw => congrArg (fun x : Fin k × G => x.1.val) (hm hw)))
    (namedCircleParam_congr _ _ _ _ hA (h.mono fun _ hm hw => congrArg Prod.snd (hm hw)))

private theorem tagEquality_ae {I : Type} {f g : Sample I → ℕ} {hf : Measurable f} {hg : Measurable g}
    {A : Set (Sample I)} (hA : MeasurableSet A) (h : (ofSet A hA : B I) ≤ tagName f hf =ᴮ tagName g hg) :
    ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → f ω = g ω := by
  have hEach (n : ℕ) : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A ∩ {ω | f ω = n} → ω ∈ {ω | g ω = n} := by
    have hF : MeasurableSet {ω | f ω = n} := hf (measurableSet_singleton n)
    have hG : MeasurableSet {ω | g ω = n} := hg (measurableSet_singleton n)
    apply (ofSet_le_iff (hA.inter hF) hG).mp
    rw [ofSet_inter hA hF,← tagName_eq_checked_nat g hg n,← tagName_eq_checked_nat f hf n]
    exact bSet.bv_trans (bSet.bv_symm (inf_le_left.trans h)) inf_le_right
  filter_upwards [ae_all_iff.mpr hEach] with ω hAll hω
  exact (hAll (f ω) ⟨hω,rfl⟩).symm

theorem namedCircleDatum_equality {I : Type} {k : ℕ} (f g : Sample I → Fin k × G) (hf : Measurable f) (hg : Measurable g) :
    (namedCircleDatum f hf =ᴮ namedCircleDatum g hg) = (ofSet {ω | f ω = g ω} (measurableSet_eq_fun hf hg) : B I) := by
  apply le_antisymm
  · let Γ := (namedCircleDatum f hf =ᴮ namedCircleDatum g hg)
    obtain ⟨A,hA,hMem⟩ := Γ.property
    have hΓ : (ofSet A hA : B I) = Γ := Subtype.ext hMem
    have hPair := bSet.pair_eq_pair_iff.mp (hΓ.le : (ofSet A hA : B I) ≤ namedCircleDatum f hf =ᴮ namedCircleDatum g hg)
    have ht := tagEquality_ae hA hPair.1
    have hp := namedCircleParam_eq_ae _ _ _ _ hA hPair.2
    change Γ ≤ _
    rw [← hΓ]
    apply (ofSet_le_iff _ _).mpr
    filter_upwards [ht,hp] with ω h1 h2 hw
    exact Prod.ext (Fin.ext (h1 hw)) (h2 hw)
  · exact namedCircleDatum_eq_of_ae f g hf hg _ (ae_of_all _ (fun _ hw => hw))

private theorem binaryTag_reading {I : Type} {Γ : B I} (k : Name I)
    (hk : Γ ≤ k ∈ᴮ finiteTagCarrier I 2) :
    ∃ f : Sample I → Fin 2, ∃ hf : Measurable f, Γ ≤ k =ᴮ tagName (fun ω => (f ω).val) ((measurable_of_countable Fin.val).comp hf) := by
  let z := (k =ᴮ bSet.of_nat 0)
  let o := (k =ᴮ bSet.of_nat 1)
  have hBoth : Γ ≤ z ⊔ o := by
    rw [bSet.mem_unfold] at hk
    change Γ ≤ ⨆ i : Fin 2, (⊤ : B I) ⊓ (k =ᴮ bSet.of_nat i.val) at hk
    refine hk.trans (iSup_le fun i => ?_)
    fin_cases i
    · exact inf_le_right.trans le_sup_left
    · exact inf_le_right.trans le_sup_right
  obtain ⟨A,hA,hE⟩ := z.property
  have hz : (ofSet A hA : B I) = z := Subtype.ext hE
  let f (ω : Sample I) : Fin 2 := if ω ∈ A then 0 else 1
  have hf : Measurable f := Measurable.ite hA measurable_const measurable_const
  let hTag : Measurable fun ω => (f ω).val := (measurable_of_countable Fin.val).comp hf
  let u := tagName (fun ω => (f ω).val) hTag
  have h0 : (u =ᴮ bSet.of_nat 0) = z := by
    rw [tagName_eq_checked_nat]
    exact (ofSet_congr (by ext ω; by_cases hw : ω ∈ A <;> simp [f,hw]) _ hA).trans hz
  have h1 : (u =ᴮ bSet.of_nat 1) = zᶜ := by
    rw [tagName_eq_checked_nat]
    exact (ofSet_congr (by ext ω; by_cases hw : ω ∈ A <;> simp [f,hw]) _ hA.compl).trans
      ((ofSet_compl hA).trans (congrArg Compl.compl hz))
  refine ⟨f,hf,guarded_cases (e := z) ?_ ?_⟩
  · exact bSet.bv_trans inf_le_right (bSet.bv_symm (inf_le_right.trans_eq h0.symm))
  · exact bSet.bv_trans (observed_of_not_recognized hBoth) (bSet.bv_symm (inf_le_right.trans_eq h1.symm))

/-- A typed circle target has a joint measurable reading of its type and
parameter, on the original forcing condition. -/
theorem namedCircleTarget_reading {I : Type} {Γ : B I} (T t : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T) :
    ∃ f : Sample I → Fin 2 × G, ∃ hf : Measurable f, Γ ≤ t =ᴮ namedCircleDatum f hf := by
  obtain ⟨k,hk,p,hp,hPair⟩ := bSet.mem_prod_iff₂.mp (ht.trans (markedCircleTarget_mem_tagProduct T t hT))
  obtain ⟨tag,hTag,hK⟩ := binaryTag_reading k hk
  obtain ⟨point,hPoint,hP⟩ := exists_circleParamReading hp
  exact ⟨fun ω => (tag ω,point ω),hTag.prodMk hPoint,bSet.bv_trans hPair (bSet.pair_congr hK hP)⟩

def nativeCircleLabel (z : (Fin 2 × G) × Input) : Label :=
  (labelTag z.1.1 z.2.1,labelPoint z.1.1 z.2.1 z.1.2 z.2.2)

theorem nativeCircleLabel_measurable : Measurable nativeCircleLabel := by
  apply Measurable.prodMk ((measurable_of_countable (fun kv : Fin 2 × Fin 3 => labelTag kv.1 kv.2)).comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
  have hJ : Measurable (fun z : (Fin 2 × G) × Input => z.2.1) := measurable_fst.comp measurable_snd
  have hK : Measurable (fun z : (Fin 2 × G) × Input => z.1.1) := measurable_fst.comp measurable_fst
  have hf : Measurable (fun z : (Fin 2 × G) × Input => z.1.2) := measurable_snd.comp measurable_fst
  have hg : Measurable (fun z : (Fin 2 × G) × Input => z.2.2) := measurable_snd.comp measurable_snd
  exact Measurable.ite (measurableSet_eq_fun hJ measurable_const) measurable_const (Measurable.ite
    (measurableSet_eq_fun hJ measurable_const) hf (Measurable.ite (measurableSet_eq_fun hK measurable_const) hf (hg.add hf)))

private theorem measuredTag_partition {I : Type} {k : ℕ} (f : Sample I → Fin k × G) (hf : Measurable f) :
    (⨆ i : Fin k, (tagName (fun ω => (f ω).1.val) (measuredFinTag hf) =ᴮ bSet.of_nat i.val)) = (⊤ : B I) := by
  simp_rw [tagName_eq_checked_nat]
  rw [← ofSet_iUnion]
  exact (ofSet_congr (eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨(f ω).1,rfl⟩) _ MeasurableSet.univ).trans ofSet_univ

private theorem datum_with_checkedTag {I : Type} {k : ℕ} (f : Sample I → Fin k × G) (hf : Measurable f)
    (i : Fin k) :
    (tagName (fun ω => (f ω).1.val) (measuredFinTag hf) =ᴮ bSet.of_nat i.val) ≤
      namedCircleDatum f hf =ᴮ tagged i.val (namedCircleParam (fun ω => (f ω).2) (measurable_snd.comp hf)) :=
  bSet.pair_congr le_rfl bSet.bv_refl

theorem namedCircleDatum_constantTag {I : Type} {k : ℕ} (i : Fin k) (f : Sample I → G) (hf : Measurable f) :
    (⊤ : B I) ≤ namedCircleDatum (fun ω => (i,f ω)) (measurable_const.prodMk hf) =ᴮ tagged i.val (namedCircleParam f hf) := by
  let d : Sample I → Fin k × G := fun ω => (i,f ω)
  let hd : Measurable d := measurable_const.prodMk hf
  have ht : (⊤ : B I) ≤ tagName (fun ω => (d ω).1.val) (measuredFinTag hd) =ᴮ bSet.of_nat i.val :=
    tagName_const (I := I) i.val
  exact ht.trans (datum_with_checkedTag d hd i)

attribute [local irreducible] namedCircleDatum

theorem markedCircleLabelGraph_measured_value {I : Type} {Γ : B I} (T S s : Name I)
    (f : Sample I → Fin 2 × G) (g : Sample I → Input) (hf : Measurable f) (hg : Measurable g)
    (ht : Γ ≤ namedCircleDatum f hf ∈ᴮ markedCircleTargetCarrier T) (hs : Γ ≤ s ∈ᴮ S) :
    let y := fun ω => nativeCircleLabel (f ω,g ω)
    Γ ≤ bSet.pair (bSet.pair (namedCircleDatum f hf) (bSet.pair s (namedCircleDatum g hg)))
      (namedCircleDatum y (nativeCircleLabel_measurable.comp (hf.prodMk hg))) ∈ᴮ markedCircleLabelGraph T S := by
  let y := fun ω => nativeCircleLabel (f ω,g ω)
  let hy := nativeCircleLabel_measurable.comp (hf.prodMk hg)
  let hK (i : Fin 2) := (tagName (fun ω => (f ω).1.val) (measuredFinTag hf) =ᴮ bSet.of_nat i.val)
  let hJ (j : Fin 3) := (tagName (fun ω => (g ω).1.val) (measuredFinTag hg) =ᴮ bSet.of_nat j.val)
  have hAll : (⨆ i : Fin 2, hK i) ⊓ (⨆ j : Fin 3, hJ j) = (⊤ : B I) := by
    rw [measuredTag_partition f hf,measuredTag_partition g hg,top_inf_eq]
  have hSplit : Γ = ⨆ i : Fin 2, ⨆ j : Fin 3, (Γ ⊓ hK i) ⊓ hJ j := by
    calc
      Γ = (Γ ⊓ (⨆ i, hK i)) ⊓ (⨆ j, hJ j) := by rw [inf_assoc,hAll,inf_top_eq]
      _ = _ := by
        rw [show Γ ⊓ (⨆ i, hK i) = ⨆ i, Γ ⊓ hK i from inf_iSup_eq',iSup_inf_eq']
        exact iSup_congr (fun _ => inf_iSup_eq')
  refine hSplit.le.trans ?_
  apply iSup_le
  intro i
  apply iSup_le
  intro j
  let Δ := (Γ ⊓ hK i) ⊓ hJ j
  let fPoint := fun ω => (f ω).2
  let gPoint := fun ω => (g ω).2
  let hF := measurable_snd.comp hf
  let hG := measurable_snd.comp hg
  have hT : Δ ≤ namedCircleDatum f hf =ᴮ tagged i.val (namedCircleParam fPoint hF) :=
    (inf_le_left.trans inf_le_right).trans (datum_with_checkedTag f hf i)
  have hX : Δ ≤ namedCircleDatum g hg =ᴮ tagged j.val (namedCircleParam gPoint hG) :=
    inf_le_right.trans (datum_with_checkedTag g hg j)
  have hM := markedCircleLabelGraph_entry T S s i j fPoint gPoint hF hG
    (bSet.mem_congr hT bSet.bv_refl (inf_le_left.trans (inf_le_left.trans ht)))
    (inf_le_left.trans (inf_le_left.trans hs))
  let z (ω : Sample I) : Label := (labelTag i j,labelPoint i j (fPoint ω) (gPoint ω))
  let hz : Measurable z := measurable_const.prodMk (labelPoint_measurable i j fPoint gPoint hF hG)
  let E : Set (Sample I) := {ω | (f ω).1.val = i.val} ∩ {ω | (g ω).1.val = j.val}
  have hE : MeasurableSet E := ((measuredFinTag hf) (measurableSet_singleton i.val)).inter
    ((measuredFinTag hg) (measurableSet_singleton j.val))
  have he : (ofSet E hE : B I) = hK i ⊓ hJ j := by
    exact (ofSet_inter _ _).trans (congrArg₂ (· ⊓ ·)
      (tagName_eq_checked_nat _ (measuredFinTag hf) i.val).symm (tagName_eq_checked_nat _ (measuredFinTag hg) j.val).symm)
  have hData : Δ ≤ namedCircleDatum y hy =ᴮ namedCircleDatum z hz := by
    refine (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (he.symm.le.trans ?_)
    apply namedCircleDatum_eq_of_ae
    refine ae_of_all _ (fun ω hω => ?_)
    have hi : (f ω).1 = i := Fin.ext hω.1
    have hj : (g ω).1 = j := Fin.ext hω.2
    exact Prod.ext (by dsimp [y,z,nativeCircleLabel]; rw [hi,hj]) (by dsimp [y,z,nativeCircleLabel,fPoint,gPoint]; rw [hi,hj])
  have hZ : Δ ≤ namedCircleDatum z hz =ᴮ tagged (labelTag i j).val
      (namedCircleParam (fun ω => labelPoint i j (fPoint ω) (gPoint ω)) (labelPoint_measurable i j fPoint gPoint hF hG)) :=
    le_top.trans (namedCircleDatum_constantTag (labelTag i j) (fun ω => labelPoint i j (fPoint ω) (gPoint ω))
      (labelPoint_measurable i j fPoint gPoint hF hG))
  exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (bSet.bv_symm hT) (bSet.pair_congr bSet.bv_refl (bSet.bv_symm hX)))
    (bSet.bv_symm (bSet.bv_trans hData hZ))) bSet.bv_refl hM

#print axioms namedCircleDatum_equality
#print axioms namedCircleTarget_reading
#print axioms markedCircleLabelGraph_measured_value

end A4MarkedCircle
