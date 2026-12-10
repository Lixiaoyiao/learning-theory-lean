import A4NamedCircleTargets

/-! The actual marked-circle target and label graphs consumed by the risk formulas. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers
open Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Reading (I : Type) := {r : Sample I → G // Measurable r}

def tagged {I : Type} (k : ℕ) (C : Name I) : Name I := bSet.pair (bSet.of_nat k) C

private def targetAt {I : Type} (T : Name I) : T.type ⊕ (circleParamSpace I).type → Name I
  | .inl i => tagged 0 (T.func i)
  | .inr j => tagged 1 ((circleParamSpace I).func j)

private def targetWeight {I : Type} (T : Name I) : T.type ⊕ (circleParamSpace I).type → B I
  | .inl i => T.bval i
  | .inr j => (circleParamSpace I).bval j

/-- Constant targets are indexed by the actual small family, and translations
by all internal points of the circle. -/
def markedCircleTargetCarrier {I : Type} (T : Name I) : Name I :=
  bSet.mk (T.type ⊕ (circleParamSpace I).type) (targetAt T) (targetWeight T)

theorem constantTarget_mem {I : Type} (T C : Name I) {Γ : B I} (hC : Γ ≤ C ∈ᴮ T) :
    Γ ≤ tagged 0 C ∈ᴮ markedCircleTargetCarrier T := by
  rw [bSet.mem_unfold] at hC ⊢
  exact hC.trans (iSup_le fun i => le_iSup_of_le (Sum.inl i) (le_inf inf_le_left
    (bSet.pair_congr bSet.bv_refl inf_le_right)))

theorem translationTarget_mem {I : Type} (T C : Name I) {Γ : B I}
    (hC : Γ ≤ C ∈ᴮ circleParamSpace I) : Γ ≤ tagged 1 C ∈ᴮ markedCircleTargetCarrier T := by
  rw [bSet.mem_unfold] at hC ⊢
  exact hC.trans (iSup_le fun i => le_iSup_of_le (Sum.inr i) (le_inf inf_le_left
    (bSet.pair_congr bSet.bv_refl inf_le_right)))

def labelTag (k : Fin 2) (j : Fin 3) : Fin 4 :=
  if j = 0 then 0 else if j = 1 then if k = 0 then 1 else 2 else 3

def labelPoint (k : Fin 2) (j : Fin 3) (t x : G) : G :=
  if j = 0 then 0 else if j = 1 then t else if k = 0 then t else x+t

private def physicalLabel {I : Type} (k : Fin 2) (j : Fin 3) (t x : Reading I) : Reading I :=
  ⟨fun ω => labelPoint k j (t.val ω) (x.val ω), by
    unfold labelPoint
    split
    · exact measurable_const
    · split
      · exact t.property
      · split
        · exact t.property
        · exact x.property.add t.property⟩

theorem labelPoint_measurable {I : Type} (k : Fin 2) (j : Fin 3) (f g : Sample I → G)
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => labelPoint k j (f ω) (g ω)) :=
  (physicalLabel k j ⟨f,hf⟩ ⟨g,hg⟩).property

/-- The label table in the name graph performs the original native circle
experiment's anchor, marker and ordinary predictions. -/
theorem markedCircleLabel_eq_paper {U : Set G} (k : Fin 2) (j : Fin 3) (t x : G)
    (h : k = 0 → t ∈ U) :
    (labelTag k j,labelPoint k j t x) =
      targetLabel (if hk : k = 0 then Sum.inl ⟨t,h hk⟩ else Sum.inr t : Target U) (j,x) := by
  by_cases hj₀ : j = 0
  · simp [hj₀,labelTag,labelPoint,targetLabel]
  by_cases hj₁ : j = 1
  · by_cases hk : k = 0 <;> simp [hj₁,hk,labelTag,labelPoint,targetLabel,markerLabel]
  · by_cases hk : k = 0 <;> simp [hj₀,hj₁,hk,labelTag,labelPoint,targetLabel,ordinaryLabel]

private def param {I : Type} (t : Reading I) : Name I := namedCircleParam t.val t.property

private abbrev LabelEntry (I : Type) := Fin 2 × Fin 3 × Reading I × Reading I

private def labelTarget {I : Type} (d : LabelEntry I) : Name I := tagged d.1.val (param d.2.2.1)
private def labelInput {I : Type} (d : LabelEntry I) : Name I := tagged d.2.1.val (param d.2.2.2)
private def labelResult {I : Type} (d : LabelEntry I) : Name I :=
  tagged (labelTag d.1 d.2.1).val (param (physicalLabel d.1 d.2.1 d.2.2.1 d.2.2.2))
private def labelKey {I : Type} (s : Name I) (d : LabelEntry I) : Name I :=
  bSet.pair (labelTarget d) (bSet.pair s (labelInput d))

private theorem labelResult_mem {I : Type} (d : LabelEntry I) :
    (⊤ : B I) ≤ labelResult d ∈ᴮ markedCircleLabelCarrier I :=
  bSet.prod_mem (bSet.mem_mk' (finiteTagCarrier I 4) (labelTag d.1 d.2.1)) (namedCircleParam_mem _ _)

private theorem result_congr {I : Type} {Γ : B I} {s s' : Name I} (a b : LabelEntry I)
    (h : Γ ≤ labelKey s a =ᴮ labelKey s' b) : Γ ≤ labelResult a =ᴮ labelResult b := by
  rcases a with ⟨k,j,t,x⟩
  rcases b with ⟨k',j',t',x'⟩
  have ht := bSet.pair_eq_pair_iff.mp (bSet.pair_eq_pair_iff.mp h).1
  have hx := bSet.pair_eq_pair_iff.mp (bSet.pair_eq_pair_iff.mp (bSet.pair_eq_pair_iff.mp h).2).2
  by_cases hk : k = k'
  · subst k'
    by_cases hj : j = j'
    · subst j'
      refine bSet.pair_congr bSet.bv_refl ?_
      obtain ⟨S,hS,hG⟩ := Γ.property
      have hΓ : (ofSet S hS : B I) = Γ := Subtype.ext hG
      have hT := namedCircleParam_eq_ae t.val t'.val t.property t'.property hS (hΓ.le.trans ht.2)
      have hX := namedCircleParam_eq_ae x.val x'.val x.property x'.property hS (hΓ.le.trans hx.2)
      rw [← hΓ]
      apply namedCircleParam_congr
      filter_upwards [hT,hX] with ω htω hxω hω
      change labelPoint k j (t.val ω) (x.val ω) = labelPoint k j (t'.val ω) (x'.val ω)
      rw [htω hω,hxω hω]
    · exact (hx.1.trans_eq (bSet.of_nat_inj' (Fin.val_injective.ne hj))).trans bot_le
  · exact (ht.1.trans_eq (bSet.of_nat_inj' (Fin.val_injective.ne hk))).trans bot_le

/-- An actual graph on `(target,(training,test))`, with the key expected by
the first-order section-risk formula. Test labels ignore the training record. -/
def markedCircleLabelGraph {I : Type} (T S : Name I) : Name I :=
  bSet.mk (S.type × LabelEntry I) (fun i => bSet.pair (labelKey (S.func i.1) i.2) (labelResult i.2))
    (fun i => S.bval i.1 ⊓ (labelTarget i.2 ∈ᴮ markedCircleTargetCarrier T))

private theorem labelGraph_mem_eq {I : Type} (T S k y : Name I) :
    (bSet.pair k y ∈ᴮ markedCircleLabelGraph T S) =
      ⨆ i : S.type × LabelEntry I, (S.bval i.1 ⊓ (labelTarget i.2 ∈ᴮ markedCircleTargetCarrier T)) ⊓
        (bSet.pair k y =ᴮ bSet.pair (labelKey (S.func i.1) i.2) (labelResult i.2)) := by
  rw [bSet.mem_unfold]
  rfl

theorem markedCircleLabelGraph_is_func {I : Type} (T S : Name I) :
    (⊤ : B I) ≤ bSet.is_func (markedCircleLabelGraph T S) := by
  apply le_iInf
  intro k
  apply le_iInf
  intro k'
  apply le_iInf
  intro y
  apply le_iInf
  intro y'
  rw [← deduction,top_inf_eq,← deduction]
  simp only [labelGraph_mem_eq]
  rw [iSup_inf_eq',iSup_inf_eq']
  apply iSup_le
  intro a
  rw [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro b
  let P := (bSet.pair k y =ᴮ bSet.pair (labelKey (S.func a.1) a.2) (labelResult a.2))
  let Q := (bSet.pair k' y' =ᴮ bSet.pair (labelKey (S.func b.1) b.2) (labelResult b.2))
  let Δ := ((S.bval a.1 ⊓ (labelTarget a.2 ∈ᴮ markedCircleTargetCarrier T)) ⊓ P) ⊓
    ((S.bval b.1 ⊓ (labelTarget b.2 ∈ᴮ markedCircleTargetCarrier T)) ⊓ Q) ⊓ (k =ᴮ k')
  have hP : Δ ≤ P := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hQ : Δ ≤ Q := inf_le_left.trans (inf_le_right.trans inf_le_right)
  obtain ⟨ha,hya⟩ := bSet.pair_eq_pair_iff.mp hP
  obtain ⟨hb,hyb⟩ := bSet.pair_eq_pair_iff.mp hQ
  exact bSet.bv_trans hya (bSet.bv_trans
    (result_congr a.2 b.2 (bSet.bv_trans (bSet.bv_symm ha) (bSet.bv_trans inf_le_right hb))) (bSet.bv_symm hyb))

private theorem le_labelGraph_of_entry {I : Type} {T S t s x : Name I} {Γ : B I} (i : S.type)
    (a : LabelEntry I) (hTrain : Γ ≤ S.bval i) (hT : Γ ≤ t =ᴮ labelTarget a)
    (hS : Γ ≤ s =ᴮ S.func i) (hX : Γ ≤ x =ᴮ labelInput a)
    (hMem : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T) :
    Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) (labelResult a) ∈ᴮ markedCircleLabelGraph T S := by
  rw [labelGraph_mem_eq]
  apply le_iSup_of_le (i,a)
  exact le_inf (le_inf hTrain (bSet.mem_congr hT bSet.bv_refl hMem))
    (bSet.pair_congr (bSet.pair_congr hT (bSet.pair_congr hS hX)) bSet.bv_refl)

theorem markedCircleLabelGraph_entry {I : Type} (T S s : Name I) (k : Fin 2) (j : Fin 3)
    (f g : Sample I → G) (hf : Measurable f) (hg : Measurable g) {Γ : B I}
    (hT : Γ ≤ tagged k.val (namedCircleParam f hf) ∈ᴮ markedCircleTargetCarrier T)
    (hS : Γ ≤ s ∈ᴮ S) :
    Γ ≤ bSet.pair (bSet.pair (tagged k.val (namedCircleParam f hf))
      (bSet.pair s (tagged j.val (namedCircleParam g hg))))
      (tagged (labelTag k j).val (namedCircleParam (fun ω => labelPoint k j (f ω) (g ω))
        (labelPoint_measurable k j f g hf hg))) ∈ᴮ markedCircleLabelGraph T S := by
  let a : LabelEntry I := (k,j,⟨f,hf⟩,⟨g,hg⟩)
  rw [bSet.mem_unfold] at hS
  refine (le_inf hT hS).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  exact le_labelGraph_of_entry i a (inf_le_right.trans inf_le_left) bSet.bv_refl
    (inf_le_right.trans inf_le_right) bSet.bv_refl inf_le_left

/-- Test labels depend only on the target and test point. A graph edge is
preserved when the training record or the enclosing target class is changed. -/
theorem markedCircleLabelGraph_changeContext {I : Type} (T S T' S' t s x y s' : Name I) {Γ : B I}
    (h : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ markedCircleLabelGraph T S)
    (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T') (hs : Γ ≤ s' ∈ᴮ S') :
    Γ ≤ bSet.pair (bSet.pair t (bSet.pair s' x)) y ∈ᴮ markedCircleLabelGraph T' S' := by
  rw [labelGraph_mem_eq] at h
  refine (le_inf le_rfl h).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  rintro ⟨i,a⟩
  let Δ := Γ ⊓ ((S.bval i ⊓ (labelTarget a ∈ᴮ markedCircleTargetCarrier T)) ⊓
    (bSet.pair (bSet.pair t (bSet.pair s x)) y =ᴮ bSet.pair (labelKey (S.func i) a) (labelResult a)))
  have hPair := bSet.pair_eq_pair_iff.mp (inf_le_right.trans inf_le_right : Δ ≤ _)
  have hTX := bSet.pair_eq_pair_iff.mp hPair.1
  have hX := (bSet.pair_eq_pair_iff.mp hTX.2).2
  have hType := bSet.mem_congr hTX.1 bSet.bv_refl (inf_le_left.trans ht)
  have hNew : Δ ≤ bSet.pair (labelKey s' a) (labelResult a) ∈ᴮ markedCircleLabelGraph T' S' :=
    markedCircleLabelGraph_entry T' S' s' a.1 a.2.1 a.2.2.1.val a.2.2.2.val a.2.2.1.property a.2.2.2.property
      hType (inf_le_left.trans hs)
  exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (bSet.bv_symm hTX.1)
    (bSet.pair_congr bSet.bv_refl (bSet.bv_symm hX))) (bSet.bv_symm hPair.2)) bSet.bv_refl hNew

private theorem factoredInput {I : Type} (x : Name I) :
    (x ∈ᴮ markedCircleInputCarrier I) ≤
      ⨆ (j : Fin 3) (q : Name I), (q ∈ᴮ circleParamSpace I) ⊓ (x =ᴮ tagged j.val q) := by
  obtain ⟨k,hK,q,hQ,hx⟩ := bSet.mem_prod_iff₂.mp (le_rfl : (x ∈ᴮ markedCircleInputCarrier I) ≤ _)
  have hEq : (k ∈ᴮ markTags I) = ⨆ j : Fin 3, (k =ᴮ bSet.of_nat j.val) := by
    rw [bSet.mem_unfold]
    change (⨆ j : Fin 3, (⊤ : B I) ⊓ (k =ᴮ bSet.of_nat j.val)) = _
    simp only [top_inf_eq]
  rw [hEq] at hK
  refine (le_inf hK (le_inf hQ hx)).trans ?_
  rw [iSup_inf_eq']
  apply iSup_le
  intro j
  apply le_iSup_of_le j
  apply le_iSup_of_le q
  exact le_inf (inf_le_right.trans inf_le_left) (bSet.bv_trans (inf_le_right.trans inf_le_right)
    (bSet.pair_congr inf_le_left bSet.bv_refl))

private theorem factoredTarget {I : Type} (T t : Name I) (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    (t ∈ᴮ markedCircleTargetCarrier T) ≤
      ⨆ (k : Fin 2) (p : Name I), (p ∈ᴮ circleParamSpace I) ⊓ (t =ᴮ tagged k.val p) := by
  rw [bSet.mem_unfold]
  apply iSup_le
  intro a
  cases a with
  | inl i =>
    refine le_iSup_of_le 0 (le_iSup_of_le (T.func i) (le_inf ?_ inf_le_right))
    exact bSet.mem_of_mem_subset (le_top.trans hT) (bSet.mem_mk'' (x := T) inf_le_left)
  | inr i =>
    refine le_iSup_of_le 1 (le_iSup_of_le ((circleParamSpace I).func i) (le_inf ?_ inf_le_right))
    exact bSet.mem_mk'' (x := circleParamSpace I) inf_le_left

/-- A target of a circle subfamily has a finite tag and a circle parameter
as internal names, even on conditions where the tag varies. -/
theorem markedCircleTarget_mem_tagProduct {I : Type} (T t : Name I) (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    (t ∈ᴮ markedCircleTargetCarrier T) ≤ t ∈ᴮ bSet.prod (finiteTagCarrier I 2) (circleParamSpace I) := by
  apply (factoredTarget T t hT).trans
  refine iSup_le fun k => iSup_le fun p => ?_
  have hp : ((p ∈ᴮ circleParamSpace I) ⊓ (t =ᴮ tagged k.val p)) ≤
      tagged k.val p ∈ᴮ bSet.prod (finiteTagCarrier I 2) (circleParamSpace I) :=
    bSet.prod_mem (le_top.trans (bSet.mem_mk' (finiteTagCarrier I 2) k)) inf_le_left
  exact bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl hp

/-- Every named target, training record and test point has the uniquely
defined label of the marked experiment in the internal graph. -/
theorem markedCircleLabelGraph_total {I : Type} (T S : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (t s x : Name I) {Γ : B I}
    (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T) (hs : Γ ≤ s ∈ᴮ S)
    (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I) :
    Γ ≤ ⨆ y : Name I, (y ∈ᴮ markedCircleLabelCarrier I) ⊓
      (bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ markedCircleLabelGraph T S) := by
  have ht' := ht.trans (factoredTarget T t hT)
  have hx' := hx.trans (factoredInput x)
  rw [bSet.mem_unfold] at hs
  refine (le_inf ht (le_inf (le_inf ht' hx') hs)).trans ?_
  simp only [iSup_inf_eq',inf_iSup_eq']
  apply iSup_le
  intro i
  apply iSup_le
  intro k
  apply iSup_le
  intro q
  apply iSup_le
  intro j
  apply iSup_le
  intro p
  let Δ := (t ∈ᴮ markedCircleTargetCarrier T) ⊓ ((((p ∈ᴮ circleParamSpace I) ⊓ (t =ᴮ tagged j.val p)) ⊓
    ((q ∈ᴮ circleParamSpace I) ⊓ (x =ᴮ tagged k.val q))) ⊓
    (S.bval i ⊓ (s =ᴮ S.func i)))
  have hp : Δ ≤ p ∈ᴮ circleParamSpace I := inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have hq : Δ ≤ q ∈ᴮ circleParamSpace I := inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_left))
  obtain ⟨f,hf,hF⟩ := exists_circleParamReading hp
  obtain ⟨g,hg,hG⟩ := exists_circleParamReading hq
  let a : LabelEntry I := (j,k,⟨f,hf⟩,⟨g,hg⟩)
  have htF : Δ ≤ t =ᴮ labelTarget a := bSet.bv_trans
    (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    (bSet.pair_congr bSet.bv_refl hF)
  have hxG : Δ ≤ x =ᴮ labelInput a := bSet.bv_trans
    (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))
    (bSet.pair_congr bSet.bv_refl hG)
  exact le_iSup_of_le (labelResult a) (le_inf (le_top.trans (labelResult_mem a))
    (le_labelGraph_of_entry i a (inf_le_right.trans (inf_le_right.trans inf_le_left)) htF
      (inf_le_right.trans (inf_le_right.trans inf_le_right)) hxG inf_le_left))

#print axioms markedCircleLabelGraph_is_func
#print axioms markedCircleLabelGraph_total
#print axioms markedCircleLabelGraph_entry

end A4MarkedCircle
