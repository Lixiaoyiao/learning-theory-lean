import A4NamedBooleanChoices
import A4NamedCircleLabelReadings
import Mathlib.Data.List.Forall2

/-! Recognition of constant and translated targets from actual marked-circle
training records. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

set_option maxHeartbeats 1600000

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

structure NamedCircleRecord (I : Type) where
  inputTag : Name I
  inputPoint : Name I
  outputTag : Name I
  outputPoint : Name I

abbrev NamedCircleRecords (I : Type) (n : ℕ) := Fin n → NamedCircleRecord I

def NamedCircleRecord.markerValue {I : Type} (x : NamedCircleRecord I) : B I := x.inputTag =ᴮ bSet.of_nat 1

def NamedCircleRecord.ordinaryValue {I : Type} (x : NamedCircleRecord I) : B I := x.inputTag =ᴮ bSet.of_nat 2

/-- Two ordinary inputs identify the type only when their circle points differ. -/
def NamedCircleRecord.distinctOrdinaryValue {I : Type} (x y : NamedCircleRecord I) : B I :=
  (x.ordinaryValue ⊓ y.ordinaryValue) ⊓ (x.inputPoint =ᴮ y.inputPoint)ᶜ

private abbrev Candidate (I : Type) := B I × Name I

private def anyCandidate {I : Type} : List (Candidate I) → B I
  | [] => ⊥
  | a::as => a.1 ⊔ anyCandidate as

private def firstCandidate {I : Type} (fallback : Name I) : List (Candidate I) → Name I
  | [] => fallback
  | a::as => chooseCircleName a.1 a.2 (firstCandidate fallback as)

private theorem candidate_le_any {I : Type} {a : Candidate I} {xs : List (Candidate I)} (ha : a ∈ xs) : a.1 ≤ anyCandidate xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with he | h
    · subst a
      exact le_sup_left
    · exact (ih h).trans le_sup_right

private theorem anyCandidate_append {I : Type} (xs ys : List (Candidate I)) :
    anyCandidate (xs ++ ys) = anyCandidate xs ⊔ anyCandidate ys := by
  induction xs with
  | nil => simp [anyCandidate]
  | cons a as ih => simp [anyCandidate,ih,sup_assoc]

private theorem anyCandidate_le {I : Type} {q : B I} (xs : List (Candidate I)) (h : ∀ a ∈ xs, a.1 ≤ q) :
    anyCandidate xs ≤ q := by
  induction xs with
  | nil => exact bot_le
  | cons a as ih => exact sup_le (h _ (List.mem_cons_self ..)) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem firstCandidate_eq {I : Type} (xs : List (Candidate I)) (fallback target : Name I) {Γ : B I}
    (hAny : Γ ≤ anyCandidate xs) (hEach : ∀ a ∈ xs, Γ ⊓ a.1 ≤ a.2 =ᴮ target) :
    Γ ≤ firstCandidate fallback xs =ᴮ target := by
  induction xs generalizing Γ with
  | nil => exact hAny.trans bot_le
  | cons a as ih =>
    refine guarded_cases (e := a.1) ?_ ?_
    · exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_true _ _ _)) (hEach a (List.mem_cons_self ..))
    · have hTail : Γ ⊓ a.1ᶜ ≤ anyCandidate as := observed_of_not_recognized hAny
      have hCorrect := ih hTail (fun c hc => (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
        (hEach c (List.mem_cons_of_mem _ hc)))
      exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_false _ _ _)) hCorrect

private theorem anyCandidate_disjoint {I : Type} {Γ : B I} (xs : List (Candidate I))
    (hEach : ∀ a ∈ xs, Γ ⊓ a.1 ≤ ⊥) : Γ ⊓ anyCandidate xs ≤ ⊥ := by
  induction xs with
  | nil => simp [anyCandidate]
  | cons a as ih =>
    rw [anyCandidate,inf_sup_left]
    exact sup_le (hEach a (List.mem_cons_self ..)) (ih fun c hc => hEach c (List.mem_cons_of_mem _ hc))

private def markerCandidate {I : Type} (constant : Bool) (x : NamedCircleRecord I) : Candidate I :=
  (x.markerValue ⊓ (x.outputTag =ᴮ bSet.of_nat (if constant then 1 else 2)), x.outputPoint)

private def pairCandidate {I : Type} (constant : Bool) (x y : NamedCircleRecord I) : Candidate I :=
  (x.distinctOrdinaryValue y ⊓ (if constant then (x.outputPoint =ᴮ y.outputPoint) else (x.outputPoint =ᴮ y.outputPoint)ᶜ),
    if constant then x.outputPoint else circleSubName x.outputPoint x.inputPoint)

private def candidates {I : Type} {n : ℕ} (c : Bool) (S : NamedCircleRecords I n) : List (Candidate I) :=
  ((List.finRange n).map (fun i => markerCandidate c (S i))) ++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => pairCandidate c (S i) (S j)))

private def records {I : Type} {n : ℕ} (S : NamedCircleRecords I n) (pick : NamedCircleRecord I → Name I) :
    List (Candidate I) := (List.finRange n).map (fun i => ((S i).ordinaryValue,pick (S i)))

private theorem namedCircleOrdinaryRecorded {I : Type} {n : ℕ} (S : NamedCircleRecords I n) (pick : NamedCircleRecord I → Name I) :
    anyCandidate (records S pick) = ⨆ i : Fin n, (S i).ordinaryValue := by
  apply le_antisymm
  · apply anyCandidate_le
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact le_iSup (fun j : Fin n => (S j).ordinaryValue) i
  · apply iSup_le
    intro i
    exact candidate_le_any (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

/-- Candidate search for an actual labeled column. Inspect marker labels and
all pairs of distinct ordinary inputs, and retain the first ordinary record. -/
def namedCircleSignalOfRecords {I : Type} {n : ℕ} (S : NamedCircleRecords I n) (fallback : Name I) : NamedCircleSignal I where
  recognized := anyCandidate (candidates true S ++ candidates false S)
  recognizedConstant := anyCandidate (candidates true S)
  recognizedPoint := firstCandidate fallback (candidates true S ++ candidates false S)
  recorded := anyCandidate (records S NamedCircleRecord.inputPoint)
  inputPoint := firstCandidate fallback (records S NamedCircleRecord.inputPoint)
  outputPoint := firstCandidate fallback (records S NamedCircleRecord.outputPoint)

theorem namedCircleSignal_recorded {I : Type} {n : ℕ} (S : NamedCircleRecords I n) (fallback : Name I) :
    (namedCircleSignalOfRecords S fallback).recorded = ⨆ i : Fin n, (S i).ordinaryValue :=
  namedCircleOrdinaryRecorded S _

/-- The countable name can vary, so correctness uses the Boolean values of
the actual marker and ordinary label equations. -/
structure NamedRecordsFit {I : Type} {n : ℕ} (S : NamedCircleRecords I n) (c : Bool) (p : Name I) (Γ : B I) : Prop where
  target_mem : Γ ≤ p ∈ᴮ circleParamSpace I
  input_mem : ∀ i, Γ ≤ (S i).inputPoint ∈ᴮ circleParamSpace I
  marker_kind : ∀ i, Γ ⊓ (S i).markerValue ≤ (S i).outputTag =ᴮ bSet.of_nat (if c then 1 else 2)
  marker_point : ∀ i, Γ ⊓ (S i).markerValue ≤ (S i).outputPoint =ᴮ p
  ordinary_point : ∀ i, Γ ⊓ (S i).ordinaryValue ≤ (S i).outputPoint =ᴮ (if c then p else circleAddName (S i).inputPoint p)

private theorem pairConstAccuracy {I : Type} {n : ℕ} {S : NamedCircleRecords I n} {c : Bool} {p : Name I} {Γ : B I}
    (h : NamedRecordsFit S c p Γ) (i j : Fin n) :
    let a := pairCandidate true (S i) (S j)
    Γ ⊓ a.1 ≤ if c then a.2 =ᴮ p else ⊥ := by
  let a := pairCandidate true (S i) (S j)
  let Δ := Γ ⊓ a.1
  have hO (k : Fin n) (hk : Δ ≤ (S k).ordinaryValue) := (le_inf (inf_le_left : Δ ≤ Γ) hk).trans (h.ordinary_point k)
  have hi := hO i (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  have hj := hO j (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  cases hc : c with
  | true => simpa only [hc,if_true] using hi
  | false =>
    simp only [hc] at hi hj ⊢
    have hY : Δ ≤ (S i).outputPoint =ᴮ (S j).outputPoint := inf_le_right.trans inf_le_right
    have he := bSet.bv_trans (bSet.bv_symm hi) (bSet.bv_trans hY hj)
    have hEq := circleAddName_right_cancel (inf_le_left.trans (h.input_mem i))
      (inf_le_left.trans (h.input_mem j)) (inf_le_left.trans h.target_mem) he
    exact (le_inf hEq (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans inf_compl_eq_bot.le

private theorem pairTransAccuracy {I : Type} {n : ℕ} {S : NamedCircleRecords I n} {c : Bool} {p : Name I} {Γ : B I}
    (h : NamedRecordsFit S c p Γ) (i j : Fin n) :
    let a := pairCandidate false (S i) (S j)
    Γ ⊓ a.1 ≤ if c then ⊥ else a.2 =ᴮ p := by
  let a := pairCandidate false (S i) (S j)
  let Δ := Γ ⊓ a.1
  have hO (k : Fin n) (hk : Δ ≤ (S k).ordinaryValue) := (le_inf (inf_le_left : Δ ≤ Γ) hk).trans (h.ordinary_point k)
  have hi := hO i (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  cases hc : c with
  | true =>
    have hj := hO j (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    simp only [hc,if_true] at hi hj ⊢
    exact (le_inf (bSet.bv_trans hi (bSet.bv_symm hj)) (inf_le_right.trans inf_le_right)).trans inf_compl_eq_bot.le
  | false =>
    simp only [hc] at hi ⊢
    have hx : Δ ≤ (S i).inputPoint ∈ᴮ circleParamSpace I := inf_le_left.trans (h.input_mem i)
    exact bSet.bv_trans (circleSubName_congr_left hi (le_top.trans (circleAddName_mem _ _)) hx)
      (circleSubName_add_cancel hx (inf_le_left.trans h.target_mem))

private theorem candidateAccuracy {I : Type} {n : ℕ} {S : NamedCircleRecords I n} {c : Bool} {p : Name I} {Γ : B I}
    (h : NamedRecordsFit S c p Γ) (k : Bool) (a : Candidate I) (ha : a ∈ candidates k S) :
    Γ ⊓ a.1 ≤ if k = c then a.2 =ᴮ p else ⊥ := by
  rcases List.mem_append.mp ha with hMark | hPair
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hMark
    by_cases he : k = c
    · subst k
      rw [if_pos rfl]
      exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (h.marker_point i)
    · rw [if_neg he]
      let a := markerCandidate k (S i)
      let Δ := Γ ⊓ a.1
      have hK : Δ ≤ (S i).outputTag =ᴮ bSet.of_nat (if k then 1 else 2) := inf_le_right.trans inf_le_right
      have hC := (le_inf (inf_le_left : Δ ≤ Γ) (inf_le_right.trans inf_le_left)).trans (h.marker_kind i)
      have hn : (if k then 1 else 2) ≠ (if c then 1 else 2) := by
        cases k <;> cases c <;> first | decide | exact (he rfl).elim
      exact (bSet.bv_trans (bSet.bv_symm hK) hC).trans_eq (bSet.of_nat_inj' hn)
  · obtain ⟨i,_,hI⟩ := List.mem_flatMap.mp hPair
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hI
    cases k <;> cases c
    · simpa only [if_false,if_true] using pairTransAccuracy h i j
    · simpa only [if_true,if_false,Bool.false_eq_true] using pairTransAccuracy h i j
    · simpa only [if_true,if_false,Bool.true_eq_false] using pairConstAccuracy h i j
    · simpa only [if_true,if_false] using pairConstAccuracy h i j

/-- Whenever the search identifies a target, the returned target name agrees
with the actual target. This includes conflicting candidates on bad data:
under the fitted-data condition all active candidates agree. -/
theorem namedCircleSignalOfRecords_known {I : Type} {n : ℕ} {S : NamedCircleRecords I n} {c : Bool}
    {p : Name I} {Γ : B I} (h : NamedRecordsFit S c p Γ) (fallback : Name I) :
    let o := namedCircleSignalOfRecords S fallback
    Γ ⊓ o.recognized ≤ o.knownTarget =ᴮ circleTargetName c p := by
  let o := namedCircleSignalOfRecords S fallback
  let Δ := Γ ⊓ o.recognized
  have hPoint : Δ ≤ o.recognizedPoint =ᴮ p := by
    apply firstCandidate_eq _ _ _ inf_le_right
    intro a ha
    rcases List.mem_append.mp ha with hc | ht
    · have hA := candidateAccuracy h true a hc
      by_cases he : true = c
      · rw [if_pos he] at hA
        exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans hA
      · rw [if_neg he] at hA
        exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (hA.trans bot_le)
    · have hA := candidateAccuracy h false a ht
      by_cases he : false = c
      · rw [if_pos he] at hA
        exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans hA
      · rw [if_neg he] at hA
        exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (hA.trans bot_le)
  cases c with
  | false =>
    have hc : Δ ≤ o.recognizedConstantᶜ := by
      apply le_compl_iff_disjoint_right.mpr
      apply disjoint_iff_inf_le.mpr
      exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
        (anyCandidate_disjoint _ (fun a ha => by simpa only [Bool.true_eq_false,if_false] using candidateAccuracy h true a ha))
    exact bSet.bv_trans (hc.trans (chooseCircleName_false _ _ _)) (circleTargetName_congr false hPoint)
  | true =>
    have hBad : Γ ⊓ anyCandidate (candidates false S) ≤ ⊥ := anyCandidate_disjoint _ (fun a ha => by
      simpa only [Bool.false_eq_true,if_false] using candidateAccuracy h false a ha)
    have hc : Δ ≤ o.recognizedConstant := by
      change Γ ⊓ anyCandidate (candidates true S ++ candidates false S) ≤ anyCandidate (candidates true S)
      rw [anyCandidate_append,inf_sup_left]
      exact sup_le inf_le_right (hBad.trans bot_le)
    exact bSet.bv_trans (hc.trans (chooseCircleName_true _ _ _)) (circleTargetName_congr true hPoint)

private def recordSelectList {I : Type} {n : ℕ} (S : NamedCircleRecords I n) (pick : NamedCircleRecord I → Name I)
    (xs : List (Fin n)) : List (Candidate I) := xs.map (fun i => ((S i).ordinaryValue,pick (S i)))

private theorem firstRecordValue {I : Type} {n : ℕ} (S : NamedCircleRecords I n) (fallback : Name I)
    (xs : List (Fin n)) {Γ : B I}
    (hAny : Γ ≤ anyCandidate (recordSelectList S NamedCircleRecord.inputPoint xs)) :
    Γ ≤ ⨆ i : {i : Fin n // i ∈ xs}, (S i.val).ordinaryValue ⊓
      ((firstCandidate fallback (recordSelectList S NamedCircleRecord.inputPoint xs) =ᴮ (S i.val).inputPoint) ⊓
       (firstCandidate fallback (recordSelectList S NamedCircleRecord.outputPoint xs) =ᴮ (S i.val).outputPoint)) := by
  induction xs generalizing Γ with
  | nil => exact hAny.trans bot_le
  | cons i xs ih =>
    let e := (S i).ordinaryValue
    apply guarded_cases (e := e)
    · exact le_iSup_of_le (⟨i,List.mem_cons_self⟩ : {j : Fin n // j ∈ i::xs})
        (le_inf inf_le_right (le_inf (inf_le_right.trans (chooseCircleName_true _ _ _))
          (inf_le_right.trans (chooseCircleName_true _ _ _))))
    · have hh := ih (observed_of_not_recognized hAny)
      refine (le_inf le_rfl hh).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro j
      apply le_iSup_of_le (⟨j.val,List.mem_cons_of_mem _ j.property⟩ : {j : Fin n // j ∈ i::xs})
      let x := firstCandidate fallback (recordSelectList S NamedCircleRecord.inputPoint xs)
      let y := firstCandidate fallback (recordSelectList S NamedCircleRecord.outputPoint xs)
      let Δ := (Γ ⊓ eᶜ) ⊓ ((S j.val).ordinaryValue ⊓ ((x =ᴮ (S j.val).inputPoint) ⊓ (y =ᴮ (S j.val).outputPoint)))
      have hX : Δ ≤ chooseCircleName e (S i).inputPoint x =ᴮ x :=
        inf_le_left.trans (inf_le_right.trans (chooseCircleName_false e (S i).inputPoint x))
      have hY : Δ ≤ chooseCircleName e (S i).outputPoint y =ᴮ y :=
        inf_le_left.trans (inf_le_right.trans (chooseCircleName_false e (S i).outputPoint y))
      exact le_inf (inf_le_right.trans inf_le_left)
        (le_inf (bSet.bv_trans hX (inf_le_right.trans (inf_le_right.trans inf_le_left)))
          (bSet.bv_trans hY (inf_le_right.trans (inf_le_right.trans inf_le_right))))

/-- The ordinary input and output selected by the signal come from the same
actual training record. -/
theorem namedCircleSignal_recorded_pair {I : Type} {n : ℕ} (S : NamedCircleRecords I n) (fallback : Name I) :
    let o := namedCircleSignalOfRecords S fallback
    o.recorded ≤ ⨆ i : Fin n, (S i).ordinaryValue ⊓
      ((o.inputPoint =ᴮ (S i).inputPoint) ⊓ (o.outputPoint =ᴮ (S i).outputPoint)) := by
  let o := namedCircleSignalOfRecords S fallback
  change o.recorded ≤ ⨆ i : Fin n, (S i).ordinaryValue ⊓
    ((o.inputPoint =ᴮ (S i).inputPoint) ⊓ (o.outputPoint =ᴮ (S i).outputPoint))
  refine (firstRecordValue S fallback (List.finRange n) (le_rfl : o.recorded ≤ _)).trans ?_
  exact iSup_le (fun i : {i : Fin n // i ∈ List.finRange n} => le_iSup
    (fun j : Fin n => (S j).ordinaryValue ⊓
      ((o.inputPoint =ᴮ (S j).inputPoint) ⊓ (o.outputPoint =ᴮ (S j).outputPoint))) i.val)

/-- On a fitted column, the signal extracted by the algorithm really is a
recognized target or a correctly paired ordinary input and output. -/
theorem namedCircleSignalOfRecords_fits {I : Type} {n : ℕ} {S : NamedCircleRecords I n} {c : Bool}
    {p : Name I} {Γ : B I} (h : NamedRecordsFit S c p Γ) (fallback : Name I) :
    (namedCircleSignalOfRecords S fallback).Fits Γ c p := by
  let o := namedCircleSignalOfRecords S fallback
  let Δ := Γ ⊓ o.recorded
  have hSelected : Δ ≤ ⨆ i : {i : Fin n // i ∈ List.finRange n}, (S i.val).ordinaryValue ⊓
      ((o.inputPoint =ᴮ (S i.val).inputPoint) ⊓ (o.outputPoint =ᴮ (S i.val).outputPoint)) :=
    firstRecordValue S fallback _ inf_le_right
  have hJoint : Δ ≤ (o.inputPoint ∈ᴮ circleParamSpace I) ⊓
      (o.outputPoint =ᴮ (if c then p else circleAddName o.inputPoint p)) := by
    refine (le_inf le_rfl hSelected).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    let Θ := Δ ⊓ ((S i.val).ordinaryValue ⊓
      ((o.inputPoint =ᴮ (S i.val).inputPoint) ⊓ (o.outputPoint =ᴮ (S i.val).outputPoint)))
    have hΓ : Θ ≤ Γ := inf_le_left.trans inf_le_left
    have hIn : Θ ≤ (S i.val).inputPoint ∈ᴮ circleParamSpace I := hΓ.trans (h.input_mem i.val)
    have hX : Θ ≤ o.inputPoint =ᴮ (S i.val).inputPoint := inf_le_right.trans (inf_le_right.trans inf_le_left)
    have hY : Θ ≤ o.outputPoint =ᴮ (S i.val).outputPoint := inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hLabel := (le_inf hΓ (inf_le_right.trans inf_le_left)).trans (h.ordinary_point i.val)
    refine le_inf (bSet.mem_congr (bSet.bv_symm hX) bSet.bv_refl hIn) ?_
    cases c with
    | true => exact bSet.bv_trans hY hLabel
    | false => exact bSet.bv_trans hY (bSet.bv_trans hLabel
        (bSet.bv_symm (circleAddName_congr_left hX hIn (hΓ.trans h.target_mem))))
  exact ⟨h.target_mem,namedCircleSignalOfRecords_known h fallback,hJoint.trans inf_le_left,hJoint.trans inf_le_right⟩

private theorem candidate_recognized {I : Type} {n : ℕ} (S : NamedCircleRecords I n) (fallback : Name I)
    (c : Bool) (a : Candidate I) (ha : a ∈ candidates c S) : a.1 ≤ (namedCircleSignalOfRecords S fallback).recognized := by
  apply candidate_le_any
  cases c with
  | true => exact List.mem_append_left _ ha
  | false => exact List.mem_append_right _ ha

theorem namedCircleSignal_recognizes_marker {I : Type} {n : ℕ} {S : NamedCircleRecords I n} {c : Bool}
    {p : Name I} {Γ : B I} (h : NamedRecordsFit S c p Γ) (fallback : Name I) (i : Fin n) :
    Γ ⊓ (S i).markerValue ≤ (namedCircleSignalOfRecords S fallback).recognized := by
  let a := markerCandidate c (S i)
  have hm : a ∈ candidates c S := List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  exact (le_inf inf_le_right (h.marker_kind i)).trans (candidate_recognized S fallback c a hm)

theorem namedCircleSignal_recognizes_distinct {I : Type} {n : ℕ} {S : NamedCircleRecords I n} {c : Bool}
    {p : Name I} {Γ : B I} (h : NamedRecordsFit S c p Γ) (fallback : Name I) (i j : Fin n) :
    Γ ⊓ (S i).distinctOrdinaryValue (S j) ≤ (namedCircleSignalOfRecords S fallback).recognized := by
  let a := pairCandidate c (S i) (S j)
  have ha : a ∈ candidates c S := List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩)
  let Δ := Γ ⊓ (S i).distinctOrdinaryValue (S j)
  have hi := (le_inf (inf_le_left : Δ ≤ Γ) (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans (h.ordinary_point i)
  have hj := (le_inf (inf_le_left : Δ ≤ Γ) (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans (h.ordinary_point j)
  refine le_trans ?_ (candidate_recognized S fallback c a ha)
  cases c with
  | true => exact le_inf inf_le_right (bSet.bv_trans hi (bSet.bv_symm hj))
  | false =>
    refine le_inf inf_le_right ?_
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hp : Δ ⊓ ((S i).outputPoint =ᴮ (S j).outputPoint) ≤ p ∈ᴮ circleParamSpace I :=
      inf_le_left.trans (inf_le_left.trans h.target_mem)
    have hx := circleAddName_right_cancel (inf_le_left.trans (inf_le_left.trans (h.input_mem i)))
      (inf_le_left.trans (inf_le_left.trans (h.input_mem j))) hp
      (bSet.bv_trans (bSet.bv_symm (inf_le_left.trans hi)) (bSet.bv_trans inf_le_right (inf_le_left.trans hj)))
    exact (le_inf hx (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le

#print axioms namedCircleSignalOfRecords_known
#print axioms namedCircleSignalOfRecords_fits
#print axioms namedCircleSignal_recognizes_distinct
#print axioms namedCircleSignal_recorded

structure NamedCircleRecord.Agrees {I : Type} (Γ : B I) (x y : NamedCircleRecord I) : Prop where
  inputTag : Γ ≤ x.inputTag =ᴮ y.inputTag
  inputPoint : Γ ≤ x.inputPoint =ᴮ y.inputPoint
  outputTag : Γ ≤ x.outputTag =ᴮ y.outputTag
  outputPoint : Γ ≤ x.outputPoint =ᴮ y.outputPoint

structure NamedCircleRecord.PointsTyped {I : Type} (Γ : B I) (x : NamedCircleRecord I) : Prop where
  inputPoint : Γ ≤ x.inputPoint ∈ᴮ circleParamSpace I
  outputPoint : Γ ≤ x.outputPoint ∈ᴮ circleParamSpace I

private def CandidateAgreement {I : Type} (Γ : B I) (a b : Candidate I) : Prop :=
  GuardAgreement Γ a.1 b.1 ∧ Γ ≤ a.2 =ᴮ b.2

private theorem alignedMap {I : Type} {Γ : B I} {K : Type} (xs : List K) (f g : K → Candidate I)
    (h : ∀ i, CandidateAgreement Γ (f i) (g i)) : List.Forall₂ (CandidateAgreement Γ) (xs.map f) (xs.map g) := by
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  exact fun i _ => h i

private theorem alignedFlatMap {I : Type} {Γ : B I} {K : Type} (xs : List K) (f g : K → List (Candidate I))
    (h : ∀ i, List.Forall₂ (CandidateAgreement Γ) (f i) (g i)) :
    List.Forall₂ (CandidateAgreement Γ) (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a as ih => exact List.rel_append (h a) ih

private theorem alignedCandidates {I : Type} {n : ℕ} {Γ : B I} {d e : NamedCircleRecords I n}
    (h : ∀ i, (d i).Agrees Γ (e i)) (ht : ∀ i, (e i).PointsTyped Γ) (c : Bool) :
    List.Forall₂ (CandidateAgreement Γ) (candidates c d) (candidates c e) := by
  have hInput (i : Fin n) (j : ℕ) : GuardAgreement Γ ((d i).inputTag =ᴮ bSet.of_nat j) ((e i).inputTag =ᴮ bSet.of_nat j) :=
    GuardAgreement.name_eq (h i).inputTag bSet.bv_refl
  have hMarker (i : Fin n) : CandidateAgreement Γ (markerCandidate c (d i)) (markerCandidate c (e i)) :=
    ⟨(hInput i 1).inf (GuardAgreement.name_eq (h i).outputTag bSet.bv_refl),(h i).outputPoint⟩
  have hPair (i j : Fin n) : CandidateAgreement Γ (pairCandidate c (d i) (d j)) (pairCandidate c (e i) (e j)) := by
    have hDist : GuardAgreement Γ ((d i).distinctOrdinaryValue (d j)) ((e i).distinctOrdinaryValue (e j)) :=
      ((hInput i 2).inf (hInput j 2)).inf (GuardAgreement.name_eq (h i).inputPoint (h j).inputPoint).compl
    have hY := GuardAgreement.name_eq (h i).outputPoint (h j).outputPoint
    cases c with
    | true => exact ⟨hDist.inf hY,(h i).outputPoint⟩
    | false => exact ⟨hDist.inf hY.compl,circleSubName_congr (h i).outputPoint (h i).inputPoint (ht i).outputPoint (ht i).inputPoint⟩
  exact List.rel_append (alignedMap _ _ _ hMarker) (alignedFlatMap _ _ _ fun i => alignedMap _ _ _ (hPair i))

private theorem anyCandidate_congr {I : Type} {Γ : B I} {xs ys : List (Candidate I)}
    (h : List.Forall₂ (CandidateAgreement Γ) xs ys) : GuardAgreement Γ (anyCandidate xs) (anyCandidate ys) := by
  induction h with
  | nil => rfl
  | cons h₁ _ ih => exact h₁.1.sup ih

private theorem firstCandidate_congr {I : Type} {Γ : B I} {xs ys : List (Candidate I)} (p : Name I)
    (h : List.Forall₂ (CandidateAgreement Γ) xs ys) : Γ ≤ firstCandidate p xs =ᴮ firstCandidate p ys := by
  induction h with
  | nil => exact bSet.bv_refl
  | cons h₁ _ ih => exact chooseCircleName_congr h₁.1 h₁.2 ih

theorem namedCircleSignalOfRecords_congr {I : Type} {n : ℕ} {Γ : B I} {d e : NamedCircleRecords I n}
    (h : ∀ i, (d i).Agrees Γ (e i)) (ht : ∀ i, (e i).PointsTyped Γ) (p : Name I) :
    (namedCircleSignalOfRecords d p).Agrees Γ (namedCircleSignalOfRecords e p) := by
  have hA := alignedCandidates h ht true
  have hB := alignedCandidates h ht false
  have hAB := List.rel_append hA hB
  have hOrd (i : Fin n) : GuardAgreement Γ (d i).ordinaryValue (e i).ordinaryValue :=
    GuardAgreement.name_eq (h i).inputTag bSet.bv_refl
  have hX : List.Forall₂ (CandidateAgreement Γ) (records d NamedCircleRecord.inputPoint) (records e NamedCircleRecord.inputPoint) :=
    alignedMap _ _ _ (fun i => ⟨hOrd i,(h i).inputPoint⟩)
  have hY : List.Forall₂ (CandidateAgreement Γ) (records d NamedCircleRecord.outputPoint) (records e NamedCircleRecord.outputPoint) :=
    alignedMap _ _ _ (fun i => ⟨hOrd i,(h i).outputPoint⟩)
  exact ⟨anyCandidate_congr hAB,anyCandidate_congr hA,firstCandidate_congr p hAB,
    anyCandidate_congr hX,firstCandidate_congr p hX,firstCandidate_congr p hY⟩

private theorem firstCandidate_typed {I : Type} {Γ : B I} (xs : List (Candidate I)) {p : Name I}
    (hp : Γ ≤ p ∈ᴮ circleParamSpace I) (h : ∀ a ∈ xs, Γ ≤ a.2 ∈ᴮ circleParamSpace I) :
    Γ ≤ firstCandidate p xs ∈ᴮ circleParamSpace I := by
  induction xs with
  | nil => exact hp
  | cons a as ih =>
    exact chooseCircleName_mem (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem namedCircleSignalOfRecords_typed {I : Type} {n : ℕ} {Γ : B I} {d : NamedCircleRecords I n} {p : Name I}
    (ht : ∀ i, (d i).PointsTyped Γ) (hp : Γ ≤ p ∈ᴮ circleParamSpace I) :
    (namedCircleSignalOfRecords d p).PointsTyped Γ := by
  have hCandidate (c : Bool) (a : Candidate I) (h : a ∈ candidates c d) : Γ ≤ a.2 ∈ᴮ circleParamSpace I := by
    rcases List.mem_append.mp h with hm | hpair
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      exact (ht i).outputPoint
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hpair
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      cases c with
      | true => exact (ht i).outputPoint
      | false => exact le_top.trans (circleSubName_mem _ _)
  refine ⟨firstCandidate_typed _ hp (fun a ha => (List.mem_append.mp ha).elim (hCandidate true a) (hCandidate false a)),
    firstCandidate_typed _ hp ?_,firstCandidate_typed _ hp ?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (ht i).inputPoint
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (ht i).outputPoint

#print axioms namedCircleSignalOfRecords_congr
#print axioms namedCircleSignalOfRecords_typed

open MeasureTheory Set Filter MeasurableEventGerm
open scoped Classical

/-- A measurable test of the physical training data and forcing sample. -/
structure CircleMeasuredGuard (Ω : Type) [MeasurableSpace Ω] where
  event : Set Ω
  measurableSet_event : MeasurableSet event

namespace CircleMeasuredGuard

variable {Ω : Type} [MeasurableSpace Ω]

def empty : CircleMeasuredGuard Ω := ⟨∅,MeasurableSet.empty⟩

def inter (a b : CircleMeasuredGuard Ω) : CircleMeasuredGuard Ω :=
  ⟨a.event ∩ b.event,a.measurableSet_event.inter b.measurableSet_event⟩

def compl (a : CircleMeasuredGuard Ω) : CircleMeasuredGuard Ω :=
  ⟨a.eventᶜ,a.measurableSet_event.compl⟩

def union (a b : CircleMeasuredGuard Ω) : CircleMeasuredGuard Ω := a.compl.inter b.compl |>.compl

def indexedUnion {J : Type} [Countable J] (a : J → CircleMeasuredGuard Ω) : CircleMeasuredGuard Ω :=
  ⟨⋃ j, (a j).event,MeasurableSet.iUnion (fun j => (a j).measurableSet_event)⟩

def read {I : Type} (a : CircleMeasuredGuard Ω) (f : (I → ℕ → Bool) → Ω) (hf : Measurable f) : B I :=
  ofSet (f ⁻¹' a.event) (a.measurableSet_event.preimage hf)

theorem read_empty {I : Type} (f : (I → ℕ → Bool) → Ω) (hf : Measurable f) :
    (empty : CircleMeasuredGuard Ω).read f hf = ⊥ := ofSet_empty

theorem read_inter {I : Type} (a b : CircleMeasuredGuard Ω) (f : (I → ℕ → Bool) → Ω) (hf : Measurable f) :
    (a.inter b).read f hf = a.read f hf ⊓ b.read f hf := ofSet_inter _ _

theorem read_compl {I : Type} (a : CircleMeasuredGuard Ω) (f : (I → ℕ → Bool) → Ω) (hf : Measurable f) :
    a.compl.read f hf = (a.read f hf)ᶜ := ofSet_compl _

theorem read_union {I : Type} (a b : CircleMeasuredGuard Ω) (f : (I → ℕ → Bool) → Ω) (hf : Measurable f) :
    (a.union b).read f hf = a.read f hf ⊔ b.read f hf := by
  simp only [union,read_compl,read_inter,compl_inf,compl_compl]

theorem read_indexedUnion {I J : Type} [Countable J] (a : J → CircleMeasuredGuard Ω)
    (f : (I → ℕ → Bool) → Ω) (hf : Measurable f) :
    (indexedUnion a).read f hf = ⨆ j, (a j).read f hf := by
  exact (ofSet_congr preimage_iUnion _ _).trans (ofSet_iUnion _ _)

theorem read_point_ite {I : Type} (a : CircleMeasuredGuard Ω)
    (f : (I → ℕ → Bool) → Ω) (hf : Measurable f) (u v : Ω → G) (hu : Measurable u) (hv : Measurable v) :
    (⊤ : B I) ≤ chooseCircleName (a.read f hf) (namedCircleParam (u ∘ f) (hu.comp hf))
      (namedCircleParam (v ∘ f) (hv.comp hf)) =ᴮ
    namedCircleParam (fun ω => if f ω ∈ a.event then u (f ω) else v (f ω))
      ((Measurable.ite a.measurableSet_event hu hv).comp hf) := by
  apply guarded_cases (e := a.read f hf)
  · exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_true _ _ _)) (inf_le_right.trans
      (namedCircleParam_congr _ _ _ _ (a.measurableSet_event.preimage hf)
        (ae_of_all _ (fun _ hω => (if_pos hω).symm))))
  · exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_false _ _ _)) (inf_le_right.trans
      ((read_compl a f hf).ge.trans (namedCircleParam_congr _ _ _ _ (a.measurableSet_event.compl.preimage hf)
        (ae_of_all _ (fun _ hω => (if_neg hω).symm)))))

end CircleMeasuredGuard

theorem namedCircleParam_equality {I : Type} (f g : (I → ℕ → Bool) → G) (hf : Measurable f) (hg : Measurable g) :
    (namedCircleParam f hf =ᴮ namedCircleParam g hg) =
      (ofSet {ω | f ω = g ω} (measurableSet_eq_fun hf hg) : B I) := by
  apply le_antisymm
  · let Γ := (namedCircleParam f hf =ᴮ namedCircleParam g hg)
    obtain ⟨A,hA,he⟩ := Γ.property
    have hΓ : (ofSet A hA : B I) = Γ := Subtype.ext he
    change Γ ≤ _
    rw [← hΓ]
    exact (ofSet_le_iff _ _).mpr (namedCircleParam_eq_ae f g hf hg hA hΓ.le)
  · exact namedCircleParam_congr f g hf hg _ (ae_of_all _ (fun _ h => h))

/-- One native column, with the same finite marker and pair search as the
internal named predictor. -/
abbrev CircleTrainingRecord := Input × Label

def measuredCircleRecord {I : Type} (d : (I → ℕ → Bool) → CircleTrainingRecord)
    (hd : Measurable d) : NamedCircleRecord I where
  inputTag := tagName (fun ω => (d ω).1.1.val) ((measurable_of_countable _).comp (measurable_fst.comp (measurable_fst.comp hd)))
  inputPoint := namedCircleParam (fun ω => (d ω).1.2) (measurable_snd.comp (measurable_fst.comp hd))
  outputTag := tagName (fun ω => (d ω).2.1.val) ((measurable_of_countable _).comp (measurable_fst.comp (measurable_snd.comp hd)))
  outputPoint := namedCircleParam (fun ω => (d ω).2.2) (measurable_snd.comp (measurable_snd.comp hd))

section MeasuredColumn

variable {Ω : Type} [MeasurableSpace Ω]

private def readTag (d : Ω → CircleTrainingRecord) (hd : Measurable d) (input : Bool) (k : ℕ) : CircleMeasuredGuard Ω :=
  if input then ⟨{x | (d x).1.1.val = k},(measurableSet_singleton k).preimage
    ((measurable_of_countable Fin.val).comp (measurable_fst.comp (measurable_fst.comp hd)))⟩ else
  ⟨{x | (d x).2.1.val = k},(measurableSet_singleton k).preimage
    ((measurable_of_countable Fin.val).comp (measurable_fst.comp (measurable_snd.comp hd)))⟩

private def readPointEq (d e : Ω → CircleTrainingRecord) (hd : Measurable d) (he : Measurable e) (input : Bool) :
    CircleMeasuredGuard Ω :=
  if input then ⟨{x | (d x).1.2 = (e x).1.2},measurableSet_eq_fun
    (measurable_snd.comp (measurable_fst.comp hd)) (measurable_snd.comp (measurable_fst.comp he))⟩ else
  ⟨{x | (d x).2.2 = (e x).2.2},measurableSet_eq_fun
    (measurable_snd.comp (measurable_snd.comp hd)) (measurable_snd.comp (measurable_snd.comp he))⟩

private def nativeMarker (c : Bool) (d : Ω → CircleTrainingRecord) (hd : Measurable d) : CircleMeasuredGuard Ω :=
  (readTag d hd true 1).inter (readTag d hd false (if c then 1 else 2))

private def nativePair (c : Bool) (d e : Ω → CircleTrainingRecord) (hd : Measurable d) (he : Measurable e) :
    CircleMeasuredGuard Ω :=
  ((readTag d hd true 2).inter (readTag e he true 2)).inter
    ((readPointEq d e hd he true).compl) |>.inter
      (if c then readPointEq d e hd he false else (readPointEq d e hd he false).compl)

private def nativeCandidates {n : ℕ} (c : Bool) (d : Fin n → Ω → CircleTrainingRecord)
    (hd : ∀ j, Measurable (d j)) : List (CircleMeasuredGuard Ω) :=
  (List.finRange n).map (fun i => nativeMarker c (d i) (hd i)) ++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => nativePair c (d i) (d j) (hd i) (hd j)))

private def nativeAny : List (CircleMeasuredGuard Ω) → CircleMeasuredGuard Ω
  | [] => CircleMeasuredGuard.empty
  | a::as => a.union (nativeAny as)

def nativeCircleRecognized {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j)) :
    CircleMeasuredGuard Ω := nativeAny (nativeCandidates true d hd ++ nativeCandidates false d hd)

private def nativeOrdinary {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j))
    (j : Fin n) : CircleMeasuredGuard Ω := readTag (d j) (hd j) true 2

def nativeCircleRecorded {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j)) :
    CircleMeasuredGuard Ω := nativeAny ((List.finRange n).map (nativeOrdinary d hd))

private def nativePoint {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (input : Bool) (j : Fin n) (ω : Ω) : G :=
  if input then (d j ω).1.2 else (d j ω).2.2

private theorem nativePoint_measurable {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j))
    (input : Bool) (j : Fin n) : Measurable (nativePoint d input j) := by
  cases input
  · exact measurable_snd.comp (measurable_snd.comp (hd j))
  · exact measurable_snd.comp (measurable_fst.comp (hd j))

private def nativeFirst {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j))
    (input : Bool) : List (Fin n) → Ω → G
  | [] => fun _ => 0
  | a::as => fun ω => if ω ∈ (nativeOrdinary d hd a).event then nativePoint d input a ω else nativeFirst d hd input as ω

private theorem nativeFirst_measurable {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j))
    (input : Bool) (as : List (Fin n)) : Measurable (nativeFirst d hd input as) := by
  induction as with
  | nil => exact measurable_const
  | cons a as ih => exact Measurable.ite (nativeOrdinary d hd a).measurableSet_event (nativePoint_measurable d hd input a) ih

def nativeCircleFirst {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j))
    (input : Bool) : Ω → G := nativeFirst d hd input (List.finRange n)

theorem nativeCircleFirst_measurable {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j))
    (input : Bool) : Measurable (nativeCircleFirst d hd input) := nativeFirst_measurable d hd input _

variable {I : Type} (f : (I → ℕ → Bool) → Ω) (hf : Measurable f)

private theorem readTag_exact (d : Ω → CircleTrainingRecord) (hd : Measurable d) (input : Bool) (k : ℕ) :
    (readTag d hd input k).read f hf =
      ((if input then (measuredCircleRecord (d ∘ f) (hd.comp hf)).inputTag else
        (measuredCircleRecord (d ∘ f) (hd.comp hf)).outputTag) =ᴮ bSet.of_nat k) := by
  cases input <;> exact (tagName_eq_checked_nat _ _ k).symm

private theorem readPointEq_exact (d e : Ω → CircleTrainingRecord) (hd : Measurable d) (he : Measurable e)
    (input : Bool) :
    (readPointEq d e hd he input).read f hf =
      ((if input then (measuredCircleRecord (d ∘ f) (hd.comp hf)).inputPoint else
        (measuredCircleRecord (d ∘ f) (hd.comp hf)).outputPoint) =ᴮ
      (if input then (measuredCircleRecord (e ∘ f) (he.comp hf)).inputPoint else
        (measuredCircleRecord (e ∘ f) (he.comp hf)).outputPoint)) := by
  cases input
  · exact (namedCircleParam_equality _ _ (measurable_snd.comp (measurable_snd.comp (hd.comp hf)))
      (measurable_snd.comp (measurable_snd.comp (he.comp hf)))).symm
  · exact (namedCircleParam_equality _ _ (measurable_snd.comp (measurable_fst.comp (hd.comp hf)))
      (measurable_snd.comp (measurable_fst.comp (he.comp hf)))).symm

private theorem nativeMarker_exact (c : Bool) (d : Ω → CircleTrainingRecord) (hd : Measurable d) :
    (nativeMarker c d hd).read f hf = (markerCandidate c (measuredCircleRecord (d ∘ f) (hd.comp hf))).1 := by
  simp only [nativeMarker,CircleMeasuredGuard.read_inter,readTag_exact,markerCandidate,NamedCircleRecord.markerValue,if_true,if_false,Bool.false_eq_true]

private theorem nativePair_exact (c : Bool) (d e : Ω → CircleTrainingRecord) (hd : Measurable d) (he : Measurable e) :
    (nativePair c d e hd he).read f hf = (pairCandidate c (measuredCircleRecord (d ∘ f) (hd.comp hf))
      (measuredCircleRecord (e ∘ f) (he.comp hf))).1 := by
  cases c <;> simp only [nativePair,CircleMeasuredGuard.read_inter,CircleMeasuredGuard.read_compl,readTag_exact,
    readPointEq_exact,pairCandidate,NamedCircleRecord.distinctOrdinaryValue,NamedCircleRecord.ordinaryValue,
    if_true,if_false,Bool.false_eq_true]

private theorem nativeAny_exact (xs : List (CircleMeasuredGuard Ω)) (ys : List (Candidate I))
    (h : List.Forall₂ (fun a b => a.read f hf = b.1) xs ys) :
    (nativeAny xs).read f hf = anyCandidate ys := by
  induction h with
  | nil => exact CircleMeasuredGuard.read_empty f hf
  | cons h _ ih => rw [nativeAny,anyCandidate,CircleMeasuredGuard.read_union,h,ih]

private theorem nativeCandidates_exact {n : ℕ} (c : Bool) (d : Fin n → Ω → CircleTrainingRecord)
    (hd : ∀ j, Measurable (d j)) :
    List.Forall₂ (fun (a : CircleMeasuredGuard Ω) (b : Candidate I) => a.read f hf = b.1) (nativeCandidates c d hd)
      (candidates c (fun j => measuredCircleRecord (d j ∘ f) ((hd j).comp hf))) := by
  unfold nativeCandidates candidates
  apply List.rel_append
  · exact (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
      (fun i _ => nativeMarker_exact f hf c (d i) (hd i)))))
  · let left (i j : Fin n) := nativePair c (d i) (d j) (hd i) (hd j)
    let right (i j : Fin n) := pairCandidate c (measuredCircleRecord (d i ∘ f) ((hd i).comp hf))
      (measuredCircleRecord (d j ∘ f) ((hd j).comp hf))
    have h (is : List (Fin n)) : List.Forall₂ (fun a b => a.read f hf = b.1)
        (is.flatMap (fun i => (List.finRange n).map (left i)))
        (is.flatMap (fun i => (List.finRange n).map (right i))) := by
      induction is with
      | nil => exact List.Forall₂.nil
      | cons i is ih =>
        simp only [List.flatMap_cons]
        apply List.rel_append _ ih
        exact (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
          (fun j _ => nativePair_exact f hf c (d i) (d j) (hd i) (hd j)))))
    exact h _

theorem nativeCircleRecognized_exact {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j))
    (fallback : Name I) :
    (nativeCircleRecognized d hd).read f hf =
      (namedCircleSignalOfRecords (fun j => measuredCircleRecord (d j ∘ f) ((hd j).comp hf)) fallback).recognized :=
  nativeAny_exact f hf _ _ (List.rel_append (nativeCandidates_exact f hf true d hd) (nativeCandidates_exact f hf false d hd))

theorem nativeCircleRecorded_exact {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j))
    (fallback : Name I) :
    (nativeCircleRecorded d hd).read f hf =
      (namedCircleSignalOfRecords (fun j => measuredCircleRecord (d j ∘ f) ((hd j).comp hf)) fallback).recorded := by
  apply nativeAny_exact f hf
  exact (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
    (fun j _ => readTag_exact f hf (d j) (hd j) true 2))))

private theorem nativeFirst_exact {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j))
    (input : Bool) (as : List (Fin n)) :
    let pick (x : NamedCircleRecord I) := if input then x.inputPoint else x.outputPoint
    let D (j : Fin n) := measuredCircleRecord (d j ∘ f) ((hd j).comp hf)
    (⊤ : B I) ≤ firstCandidate (namedCircleParam (fun _ => (0 : G)) measurable_const) (recordSelectList D pick as) =ᴮ
      namedCircleParam (nativeFirst d hd input as ∘ f) ((nativeFirst_measurable d hd input as).comp hf) := by
  induction as with
  | nil => exact bSet.bv_refl
  | cons a as ih =>
    let D (j : Fin n) := measuredCircleRecord (d j ∘ f) ((hd j).comp hf)
    let g := nativeOrdinary d hd a
    have hg : (D a).ordinaryValue = g.read f hf := (readTag_exact f hf (d a) (hd a) true 2).symm
    have hp : (⊤ : B I) ≤ (if input then (D a).inputPoint else (D a).outputPoint) =ᴮ
        namedCircleParam (nativePoint d input a ∘ f) ((nativePoint_measurable d hd input a).comp hf) := by
      cases input <;> exact bSet.bv_refl
    dsimp only [recordSelectList,List.map_cons,firstCandidate]
    exact bSet.bv_trans (chooseCircleName_congr (show GuardAgreement ⊤ _ _ from congrArg (⊤ ⊓ ·) hg) hp ih)
      (g.read_point_ite f hf (nativePoint d input a) (nativeFirst d hd input as)
        (nativePoint_measurable d hd input a) (nativeFirst_measurable d hd input as))

theorem nativeCircleFirst_exact {n : ℕ} (d : Fin n → Ω → CircleTrainingRecord) (hd : ∀ j, Measurable (d j))
    (input : Bool) :
    let o := namedCircleSignalOfRecords (fun j => measuredCircleRecord (d j ∘ f) ((hd j).comp hf))
      (namedCircleParam (fun _ => (0 : G)) measurable_const)
    (⊤ : B I) ≤ (if input then o.inputPoint else o.outputPoint) =ᴮ
      namedCircleParam (nativeCircleFirst d hd input ∘ f) ((nativeCircleFirst_measurable d hd input).comp hf) := by
  cases input
  · exact nativeFirst_exact f hf d hd false _
  · exact nativeFirst_exact f hf d hd true _

end MeasuredColumn

#print axioms nativeCircleRecognized_exact
#print axioms nativeCircleRecorded_exact
#print axioms nativeCircleFirst_exact

end A4MarkedCircle
