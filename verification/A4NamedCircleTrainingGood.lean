import A4NamedCircleTrainingNullUnion
import A4NamedCircleTrainingRecognition

/-! A nonexceptional row has an available non-anchor record. The row
containing the largest constant target must also identify its target. -/

open LeanPapers.DirectSums.Risk A4Probability A4RationalCovers Lattice
open scoped bSet Flypitch Classical Cardinal

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev Index := smallLebesgueCutFamily.type

private theorem bottom_of_conflict {I : Type} {Δ a : B I} (h : Δ ≤ a) (hn : Δ ≤ aᶜ) : Δ ≤ ⊥ :=
  (le_inf h hn).trans inf_compl_eq_bot.le

private theorem avoid_of_conflict {I : Type} {Γ a e : B I} (he : Γ ≤ eᶜ) (ha : Γ ⊓ a ≤ e) :
    Γ ≤ aᶜ :=
  le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr
    (bottom_of_conflict ha (inf_le_left.trans he)))

private theorem left_of_sup_right_false {I : Type} {Γ a b : B I} (hs : Γ ≤ a ⊔ b) (hb : Γ ≤ bᶜ) :
    Γ ≤ a :=
  (le_inf le_rfl hb).trans (observed_of_not_recognized (show Γ ≤ b ⊔ a from hs.trans_eq (sup_comm a b)))

private theorem row_has_nonAnchor {I : Type} {n : ℕ} {Γ : B I} (a m o : Fin n → B I)
    (hS : ∀ j, Γ ≤ a j ⊔ (m j ⊔ o j))
    (hA : Γ ≤ (⨅ j, a j)ᶜ) :
    Γ ≤ ⨆ j, m j ⊔ o j := by
  let X := ⨆ j, m j ⊔ o j
  change Γ ≤ X
  refine guarded_cases (e := X) inf_le_right ?_
  have hh (j : Fin n) : Γ ⊓ Xᶜ ≤ a j := left_of_sup_right_false (inf_le_left.trans (hS j))
    (inf_le_right.trans (compl_le_compl (le_iSup (fun j => m j ⊔ o j) j)))
  exact (bottom_of_conflict (le_iInf hh) (inf_le_left.trans hA)).trans bot_le

private theorem row_recognizes {I : Type} {n : ℕ} {Γ R : B I} (a m o : Fin n → B I)
    (hS : ∀ j, Γ ≤ a j ⊔ (m j ⊔ o j)) (hA : Γ ≤ (⨅ j, a j)ᶜ)
    (hOne : Γ ≤ (⨆ j : Fin n, o j ⊓ ⨅ l : {l : Fin n // l ≠ j}, a l.val)ᶜ)
    (hM : ∀ j, Γ ⊓ m j ≤ R)
    (hPair : ∀ j l, j ≠ l → Γ ⊓ (o j ⊓ o l) ≤ R) :
    Γ ≤ R := by
  refine guarded_cases (e := R) inf_le_right ?_
  let Δ := Γ ⊓ Rᶜ
  have hChoice : Δ ≤ ⨆ j, m j ⊔ o j := inf_le_left.trans (row_has_nonAnchor a m o hS hA)
  have hm (j : Fin n) : Δ ≤ (m j)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    exact bottom_of_conflict ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (hM j))
      (inf_le_left.trans inf_le_right)
  have ho (j : Fin n) : Δ ⊓ o j ≤ ⊥ := by
    have hOther (l : {l : Fin n // l ≠ j}) : Δ ⊓ o j ≤ a l.val := by
      have hNoOrd : Δ ⊓ o j ≤ (o l.val)ᶜ := by
        apply le_compl_iff_disjoint_right.mpr
        apply disjoint_iff_inf_le.mpr
        have hTwo : (Δ ⊓ o j) ⊓ o l.val ≤ Γ ⊓ (o j ⊓ o l.val) :=
          le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
            (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        exact bottom_of_conflict (hTwo.trans (hPair j l.val l.property.symm))
          (inf_le_left.trans (inf_le_left.trans inf_le_right))
      have hNoBoth : Δ ⊓ o j ≤ (m l.val ⊔ o l.val)ᶜ := by
        rw [compl_sup]
        exact le_inf (inf_le_left.trans (hm l.val)) hNoOrd
      exact left_of_sup_right_false (inf_le_left.trans (inf_le_left.trans (hS l.val))) hNoBoth
    have hIso : Δ ⊓ o j ≤
        ⨆ k : Fin n, o k ⊓ ⨅ l : {l : Fin n // l ≠ k}, a l.val :=
      le_iSup_of_le j (le_inf inf_le_right (le_iInf hOther))
    exact bottom_of_conflict hIso (inf_le_left.trans (inf_le_left.trans hOne))
  have hEach (j : Fin n) : Δ ⊓ (m j ⊔ o j) ≤ ⊥ := by
    rw [inf_sup_left]
    exact sup_le (bottom_of_conflict inf_le_right (inf_le_left.trans (hm j))) (ho j)
  have hBot : Δ ≤ ⊥ := by
    refine (le_inf le_rfl hChoice).trans ?_
    rw [inf_iSup_eq']
    exact iSup_le hEach
  exact hBot.trans bot_le

private theorem tag_value {I : Type} (d : NamedCircleRecord I) (k : ℕ) :
    (⨆ point : Name I, d.inputName =ᴮ tagged k point) = (d.inputTag =ᴮ bSet.of_nat k) := by
  apply le_antisymm
  · apply iSup_le
    intro point
    exact (bSet.pair_eq_pair_iff.mp
      (le_rfl : (d.inputName =ᴮ tagged k point) ≤
        bSet.pair d.inputTag d.inputPoint =ᴮ bSet.pair (bSet.of_nat k) point)).1
  · exact le_iSup_of_le d.inputPoint (bSet.pair_congr le_rfl bSet.bv_refl)

set_option maxHeartbeats 1600000 in
/-- A good rectangular input tuple gives an available observation in every
row. Its designated row identifies the target, using only the two named
training event complements. -/
theorem namedRecords_available_and_selected_recognized {I : Type} {r n : ℕ} {Γ : B I}
    (D : Fin r → NamedCircleRecords I (n+1)) (kind : Fin r → Bool) (target : Fin r → Name I)
    (fallback : Name I) (largest : Fin r)
    (hInput : ∀ i j, Γ ≤ (D i j).inputName ∈ᴮ markedCircleInputCarrier I)
    (hFit : ∀ i, NamedRecordsFit (D i) (kind i) (target i) Γ) :
    let z := circleTupleName r (fun i => circleTupleName (n+1) (fun j => (D i j).inputName))
    Γ ≤ (z ∈ᴮ markedCircleBadTrainingEvent I n largest)ᶜ →
    Γ ≤ (z ∈ᴮ namedFamilyUnion (basicTrainException (I := I) (r := r) (n := n)))ᶜ →
    (∀ i, Γ ≤ (namedCircleSignalOfRecords (D i) fallback).recognized ⊔
      (namedCircleSignalOfRecords (D i) fallback).recorded) ∧
    Γ ≤ (namedCircleSignalOfRecords (D largest) fallback).recognized := by
  let a i j := (D i j).inputName
  let z := circleTupleName r (fun i => circleTupleName (n+1) (a i))
  let A i j := (a i j ∈ᴮ namedAnchorInputEvent I)
  let M i j := (D i j).markerValue
  let O i j := (D i j).ordinaryValue
  let o i := namedCircleSignalOfRecords (D i) fallback
  let Bad := markedCircleBadTrainingEvent I n largest
  let X := namedFamilyUnion (basicTrainException (I := I) (r := r) (n := n))
  change Γ ≤ (z ∈ᴮ Bad)ᶜ → Γ ≤ (z ∈ᴮ X)ᶜ → (∀ i, Γ ≤ (o i).recognized ⊔ (o i).recorded) ∧
    Γ ≤ (o largest).recognized
  intro hBad hNull
  have hz : Γ ≤ z ∈ᴮ markedCircleProductTrainCarrier I r (n+1) :=
    circleTupleName_mem _ _ _ (fun i => circleTupleName_mem _ _ _ (hInput i))
  have hThere (p : TrainCell r n ⊕ TrainPair r n) : Γ ≤ (z ∈ᴮ basicTrainException (I := I) p)ᶜ := by
    apply le_trans hNull
    apply compl_le_compl
    rw [namedFamilyUnion_mem]
    exact le_iSup (fun p : TrainCell r n ⊕ TrainPair r n => z ∈ᴮ basicTrainException (I := I) p) p
  have hO (i : Fin r) (j : Fin (n+1)) : GuardAgreement Γ
      (a i j ∈ᴮ namedOrdinaryInputEvent I) (O i j) := by
    rw [namedOrdinaryInputEvent_mem,tag_value (D i j) 2]
    unfold GuardAgreement O NamedCircleRecord.ordinaryValue
    rw [← inf_assoc,inf_of_le_left (hInput i j)]
  have hAnchorCell (i : Fin r) (j : Fin (n+1)) :
      GuardAgreement Γ (z ∈ᴮ markedCircleProductTrainCellEvent i j (namedAnchorInputEvent I)) (A i j) :=
    markedCircleProductTrainCellEvent_mem_tuple_on i j _ a hInput
  have hOrdinaryCell (i : Fin r) (j : Fin (n+1)) :
      GuardAgreement Γ (z ∈ᴮ markedCircleProductTrainCellEvent i j (namedOrdinaryInputEvent I)) (O i j) :=
    (markedCircleProductTrainCellEvent_mem_tuple_on i j _ a hInput).trans (hO i j)
  have hSupport (i : Fin r) (j : Fin (n+1)) : Γ ≤ A i j ⊔ (M i j ⊔ O i j) := by
    let Y := A i j ⊔ (M i j ⊔ O i j)
    have hU := hThere (.inl (i,j))
    refine guarded_cases (e := Y) inf_le_right ?_
    let Δ := Γ ⊓ Yᶜ
    have hnA : Δ ≤ (A i j)ᶜ := inf_le_right.trans (compl_le_compl le_sup_left)
    have hnM : Δ ≤ (M i j)ᶜ := inf_le_right.trans (compl_le_compl (le_sup_left.trans le_sup_right))
    have hnO : Δ ≤ (O i j)ᶜ := inf_le_right.trans (compl_le_compl (le_sup_right.trans le_sup_right))
    have hNotO : Δ ≤ (a i j ∈ᴮ namedOrdinaryInputEvent I)ᶜ :=
      (le_inf inf_le_left hnO).trans (hO i j).compl.to_left
    have hExc : Δ ≤ a i j ∈ᴮ namedUnsupportedInputEvent I := by
      rw [namedUnsupportedInputEvent_mem,tag_value (D i j) 1]
      exact le_inf (inf_le_left.trans (hInput i j)) (le_inf (le_inf hnA hnM) hNotO)
    have hCell := (markedCircleProductTrainCellEvent_mem_tuple_on i j (namedUnsupportedInputEvent I) a hInput).to_left
    exact (bottom_of_conflict ((le_inf inf_le_left hExc).trans hCell) (inf_le_left.trans hU)).trans bot_le
  have hNotAll (i : Fin r) : Γ ≤ (⨅ j, A i j)ᶜ := by
    apply avoid_of_conflict hBad
    rw [markedCircleBadTrainingEvent_mem]
    refine le_inf (inf_le_left.trans hz) (le_iSup_of_le (some i) ?_)
    change Γ ⊓ (⨅ j, A i j) ≤ ⨅ j, z ∈ᴮ markedCircleProductTrainCellEvent i j (namedAnchorInputEvent I)
    exact le_iInf (fun j => (le_inf inf_le_left (inf_le_right.trans (iInf_le (A i) j))).trans (hAnchorCell i j).to_left)
  have hNotOne :
      Γ ≤ (⨆ j : Fin (n+1), O largest j ⊓ ⨅ l : {l : Fin (n+1) // l ≠ j}, A largest l.val)ᶜ := by
    apply avoid_of_conflict hBad
    rw [markedCircleBadTrainingEvent_mem]
    refine le_inf (inf_le_left.trans hz) (le_iSup_of_le none ?_)
    change Γ ⊓ (⨆ j : Fin (n+1), O largest j ⊓ ⨅ l : {l : Fin (n+1) // l ≠ j}, A largest l.val) ≤
      ⨆ j : Fin (n+1), (z ∈ᴮ markedCircleProductTrainCellEvent largest j (namedOrdinaryInputEvent I)) ⊓
        ⨅ l : {l : Fin (n+1) // l ≠ j}, z ∈ᴮ markedCircleProductTrainCellEvent largest l.val (namedAnchorInputEvent I)
    rw [inf_iSup_eq']
    apply iSup_le
    intro j
    let Δ := Γ ⊓ (O largest j ⊓ ⨅ l : {l : Fin (n+1) // l ≠ j}, A largest l.val)
    have hOrd : Δ ≤ z ∈ᴮ markedCircleProductTrainCellEvent largest j (namedOrdinaryInputEvent I) :=
      (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (hOrdinaryCell largest j).to_left
    have hRest (l : {l : Fin (n+1) // l ≠ j}) : Δ ≤
        z ∈ᴮ markedCircleProductTrainCellEvent largest l.val (namedAnchorInputEvent I) :=
      (le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans
        (iInf_le (fun l : {l : Fin (n+1) // l ≠ j} => A largest l.val) l)))).trans (hAnchorCell largest l.val).to_left
    exact le_iSup_of_le j (le_inf hOrd (le_iInf hRest))
  have hDistinct (i : Fin r) (j k : Fin (n+1)) (hjk : j ≠ k) :
      Γ ⊓ (O i j ⊓ O i k) ≤ ((D i j).inputPoint =ᴮ (D i k).inputPoint)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    let Δ := (Γ ⊓ (O i j ⊓ O i k)) ⊓ ((D i j).inputPoint =ᴮ (D i k).inputPoint)
    have hj : Δ ≤ a i j =ᴮ tagged 2 (D i k).inputPoint :=
      bSet.pair_congr (inf_le_left.trans (inf_le_right.trans inf_le_left) : Δ ≤ O i j) inf_le_right
    have hk : Δ ≤ a i k =ᴮ tagged 2 (D i k).inputPoint :=
      bSet.pair_congr (inf_le_left.trans (inf_le_right.trans inf_le_right) : Δ ≤ O i k) bSet.bv_refl
    have hHit := markedCircleSameOrdinaryTrainEvent_mem_tuple_on i j k a hInput
    have hExc : Δ ≤ z ∈ᴮ markedCircleSameOrdinaryTrainEvent i j k :=
      (le_inf (inf_le_left.trans inf_le_left) (le_iSup_of_le (D i k).inputPoint (le_inf hj hk))).trans hHit.to_left
    exact bottom_of_conflict hExc (inf_le_left.trans (inf_le_left.trans (hThere (.inr (i,⟨(j,k),hjk⟩)))))
  have hRecognized (i : Fin r) (j : Fin (n+1)) : Γ ⊓ M i j ≤ (o i).recognized :=
    namedCircleSignal_recognizes_marker (hFit i) fallback j
  refine ⟨fun i => ?_,row_recognizes (A largest) (M largest) (O largest)
    (hSupport largest) (hNotAll largest) hNotOne (hRecognized largest) (fun j k hjk => ?_)⟩
  · refine (le_inf le_rfl (row_has_nonAnchor (A i) (M i) (O i) (hSupport i) (hNotAll i))).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro j
    rw [inf_sup_left]
    exact sup_le ((hRecognized i j).trans le_sup_left)
      ((inf_le_right.trans (le_iSup (O i) j)).trans ((namedCircleSignal_recorded (D i) fallback).ge.trans le_sup_right))
  · have hSep : Γ ⊓ (O largest j ⊓ O largest k) ≤ (D largest j).distinctOrdinaryValue (D largest k) :=
      le_inf inf_le_right (hDistinct largest j k hjk)
    exact (le_inf inf_le_left hSep).trans (namedCircleSignal_recognizes_distinct (hFit largest) fallback j k)

#print axioms namedRecords_available_and_selected_recognized

end A4MarkedCircle
