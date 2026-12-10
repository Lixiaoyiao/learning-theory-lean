import A4NamedCircleTrainingGood
import A4NamedCircleRecognition

/-! Outside the translated-prefix exception, the selected ordinary output
of a translated row avoids all true constant-target prefixes. -/

open LeanPapers.DirectSums.Risk A4Probability A4RationalCovers Lattice
open scoped bSet Flypitch Classical Cardinal

noncomputable section

namespace A4MarkedCircle

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra Coordinates
private abbrev Name := RandomRationalName Coordinates
private abbrev Index := smallLebesgueCutFamily.type
private abbrev Earlier (j : Index) := {i : Index // smallLebesgueCutRank i ≤ smallLebesgueCutRank j}

theorem basicTrainException_union_subset_prefixTrainException_union {r n : ℕ} (j : Index)
    (shift : Fin r → Name) :
    (⊤ : B) ≤ namedFamilyUnion (basicTrainException (I := Coordinates) (r := r) (n := n)) ⊆ᴮ
      namedFamilyUnion (prefixTrainException (n := n) j shift) := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction,top_inf_eq,namedFamilyUnion_mem,namedFamilyUnion_mem]
  apply iSup_le
  intro p
  exact le_iSup_of_le (.inl p) (le_rfl : (z ∈ᴮ basicTrainException p) ≤ _)

private theorem prefix_subset {i j : Index} (h : smallLebesgueCutRank i ≤ smallLebesgueCutRank j) (x : Name) :
    (x ∈ᴮ smallLebesgueCutPrefix i) ≤ (x ∈ᴮ smallLebesgueCutPrefix j) := by
  rw [smallLebesgueCutPrefix_mem_value,smallLebesgueCutPrefix_mem_value]
  exact iSup_le (fun k : Earlier i => le_iSup_of_le (⟨k.val,k.property.trans h⟩ : Earlier j) le_rfl)

theorem truePrefixHit_le_fixedPrefix {r : ℕ} (kind : Fin r → Bool) (target : Fin r → Name)
    (idx : Fin r → Index) (largest : Index) {Γ : B}
    (hIndex : ∀ i, kind i = true → Γ ≤ target i =ᴮ smallLebesgueCutFamily.func (idx i))
    (hMax : ∀ i, kind i = true → smallLebesgueCutRank (idx i) ≤ smallLebesgueCutRank largest) (x : Name) :
    Γ ⊓ truePrefixHit smallLebesgueCutPrefixRelation kind target x ≤ x ∈ᴮ smallLebesgueCutPrefix largest := by
  unfold truePrefixHit
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  by_cases hc : kind i = true
  · simp only [hc,if_true]
    have hMove := bSet.mem_congr (bSet.pair_congr (inf_le_left.trans (hIndex i hc)) bSet.bv_refl)
      bSet.bv_refl (inf_le_right : Γ ⊓ (bSet.pair (target i) x ∈ᴮ smallLebesgueCutPrefixRelation) ≤ _)
    exact (hMove.trans_eq (smallLebesgueCutPrefixRelation_row (idx i) x)).trans (prefix_subset (hMax i hc) x)
  · rw [if_neg hc,inf_bot_eq]
    exact bot_le

set_option maxHeartbeats 1200000 in
/-- The observation selected in a translated row cannot fall in any true
constant-target prefix, outside the actual named training exception. -/
theorem namedRecords_translated_avoids_truePrefix {r n : ℕ} {Γ : B}
    (D : Fin r → NamedCircleRecords Coordinates (n+1)) (kind : Fin r → Bool) (target : Fin r → Name)
    (idx : Fin r → Index) (largest : Index) (fallback : Name)
    (hInput : ∀ i j, Γ ≤ (D i j).inputName ∈ᴮ markedCircleInputCarrier Coordinates)
    (hFit : ∀ i, NamedRecordsFit (D i) (kind i) (target i) Γ)
    (hIndex : ∀ i, kind i = true → Γ ≤ target i =ᴮ smallLebesgueCutFamily.func (idx i))
    (hMax : ∀ i, kind i = true → smallLebesgueCutRank (idx i) ≤ smallLebesgueCutRank largest) :
    let z := circleTupleName r (fun i => circleTupleName (n+1) (fun j => (D i j).inputName))
    Γ ≤ (z ∈ᴮ namedFamilyUnion (prefixTrainException (n := n) largest target))ᶜ →
    ∀ i, kind i = false →
      let o := namedCircleSignalOfRecords (D i) fallback
      Γ ⊓ o.recorded ≤ (truePrefixHit smallLebesgueCutPrefixRelation kind target o.outputPoint)ᶜ := by
  let a i k := (D i k).inputName
  let z := circleTupleName r (fun i => circleTupleName (n+1) (a i))
  let X := namedFamilyUnion (prefixTrainException (n := n) largest target)
  change Γ ≤ (z ∈ᴮ X)ᶜ → _
  intro hSafe i hi
  let o := namedCircleSignalOfRecords (D i) fallback
  let hit := truePrefixHit smallLebesgueCutPrefixRelation kind target o.outputPoint
  change Γ ⊓ o.recorded ≤ hitᶜ
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  let Δ := (Γ ⊓ o.recorded) ⊓ hit
  let candidate (k : Fin (n+1)) := (D i k).ordinaryValue ⊓
    ((o.inputPoint =ᴮ (D i k).inputPoint) ⊓ (o.outputPoint =ᴮ (D i k).outputPoint))
  have hSelect : Δ ≤ ⨆ k, candidate k :=
    inf_le_left.trans (inf_le_right.trans (namedCircleSignal_recorded_pair (D i) fallback))
  refine (le_inf le_rfl hSelect).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro k
  let Θ := Δ ⊓ candidate k
  have hΓ : Θ ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hO : Θ ≤ (D i k).ordinaryValue := inf_le_right.trans inf_le_left
  have hY : Θ ≤ o.outputPoint =ᴮ (D i k).outputPoint := inf_le_right.trans (inf_le_right.trans inf_le_right)
  have hLabel : Θ ≤ (D i k).outputPoint =ᴮ circleAddName (D i k).inputPoint (target i) := by
    have h := (le_inf hΓ hO).trans ((hFit i).ordinary_point k)
    simpa only [hi,Bool.false_eq_true,if_false] using h
  have hPrefix : Θ ≤ o.outputPoint ∈ᴮ smallLebesgueCutPrefix largest :=
    (le_inf hΓ (inf_le_left.trans inf_le_right)).trans
      (truePrefixHit_le_fixedPrefix kind target idx largest hIndex hMax o.outputPoint)
  have hCalc : Θ ≤ circleAddName (D i k).inputPoint (target i) ∈ᴮ smallLebesgueCutPrefix largest :=
    bSet.mem_congr (bSet.bv_trans hY hLabel) bSet.bv_refl hPrefix
  let S := translatedPrefixHitEvent largest (target i)
  have hEntry : Θ ≤ a i k ∈ᴮ S := by
    rw [translatedPrefixHitEvent_mem]
    refine le_inf (hΓ.trans (hInput i k)) ?_
    exact le_iSup_of_le (D i k).inputPoint (le_inf (bSet.pair_congr hO bSet.bv_refl) hCalc)
  have hCell : Θ ≤ z ∈ᴮ markedCircleProductTrainCellEvent i k S :=
    (le_inf hΓ hEntry).trans (markedCircleProductTrainCellEvent_mem_tuple_on i k S a hInput).to_left
  have hIn : Θ ≤ z ∈ᴮ X := by
    unfold X
    rw [namedFamilyUnion_mem]
    exact le_iSup_of_le (.inr (i,k)) hCell
  exact (le_inf hIn (hΓ.trans hSafe)).trans inf_compl_eq_bot.le

#print axioms basicTrainException_union_subset_prefixTrainException_union
#print axioms truePrefixHit_le_fixedPrefix
#print axioms namedRecords_translated_avoids_truePrefix

end A4MarkedCircle
