import A4CHStageLegalitySemantics
import A4StagedComparisonLocal

/-! Validate the exact row data used by the comparison. A repeated row
is checked against the canonical base experiment for the same stage and sample count. -/

open Fol Lattice A4RiskSeries A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

open private stageRowValue from A4RiskStageValidation

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private def interp {n : ℕ} (xs : DVec (bSet B) n) (f : F n) : B :=
  boolean_realize_bounded_formula (S := V B) xs f .nil

def singleRowRequirements (P : F 45) (A : F 23) (d : DVec (bSet B) 19)
    (n k : ℕ) (xs : DVec (bSet B) 23) : B :=
  interp (iidSingleStageGeometryArguments (decodeStage xs) (bSet.of_nat k) (d.nth' 0) (d.nth' 4) (d.nth' 8))
    iidSingleStageGeometryFormula ⊓
    (interp (singleRowEnvironment d (d.nth' 17) (bSet.of_nat n) (bSet.of_nat k) xs) P ⊓ interp xs A)

def splitRowRequirements (P : F 68) (A : F 23) (d : DVec (bSet B) 19)
    (n r : ℕ) (xs base : DVec (bSet B) 23) : B :=
  interp (iidSplitStageGeometryArguments (decodeStage xs) (decodeStage base) (bSet.of_nat r))
    iidSplitStageGeometryFormula ⊓
    (interp (splitRowEnvironment d (d.nth' 18) (bSet.of_nat n) (bSet.of_nat r) xs base) P ⊓ interp xs A)

private theorem rowMem_singleCanonical {D : B} {s : bSet B}
    (K : ℕ → ModelRiskCutNames B) {n k : ℕ} (h : D ≤ namedIidCountBand s n k) :
    D ≤ bSet.pair (bSet.of_nat n) (packStage (stageFields (K k))) ∈ᴮ namedIidSingleStageTable s K := by
  rw [namedIidSingleStageTable,bSet.mem_unfold]
  exact le_iSup_of_le (n,k) (le_inf h bSet.bv_refl)

private theorem rowMem_productCanonical {D : B} {s r : bSet B}
    (K : ℕ → ℕ → ModelRiskCutNames B) {n k j : ℕ}
    (h : D ≤ namedIidCountBand s n k ⊓ namedIidCountBand r n j) :
    D ≤ bSet.pair (bSet.of_nat n) (packStage (stageFields (K k j))) ∈ᴮ namedIidProductStageTable s r K := by
  rw [namedIidProductStageTable,bSet.mem_unfold]
  exact le_iSup_of_le (n,k,j) (le_inf h bSet.bv_refl)

set_option maxHeartbeats 2200000 in
theorem legalStages_comparison_le {G : B} (P : F 45) (Q : F 68) (A : F 23)
    (data : DVec (bSet B) 19)
    (hs : G ≤ interp data (iidStageLegalityFormula P Q A))
    (single : ℕ → ModelRiskCutNames B) (product : ℕ → ℕ → ModelRiskCutNames B)
    (hSingle : ∀ (D : B) (n k : ℕ) (x : DVec (bSet B) 23), D ≤ G →
      D ≤ singleRowRequirements P A data n k x →
      D ≤ packStage x =ᴮ packStage (stageFields (single k)))
    (hProduct : ∀ (D : B) (n k r : ℕ) (x y : DVec (bSet B) 23), D ≤ G →
      D ≤ packStage y =ᴮ packStage (stageFields (single k)) →
      D ≤ splitRowRequirements Q A data n r x y →
      D ≤ packStage x =ᴮ packStage (stageFields (product k r))) :
    G ⊓ separatedStagesValue data ≤
      interp (.cons (data.nth' 10) (.cons (namedIidSingleStageTable (data.nth' 9) single)
        (.cons (namedIidProductStageTable (data.nth' 9) (data.nth' 10) product) .nil))) stagedLearningWithRepeat := by
  have hs' := hs.trans_eq (iidStageLegalityFormula_realize P Q A data)
  let singleT := data.nth' 17
  let productT := data.nth' 18
  let samples := data.nth' 9
  let repeats := data.nth' 10
  have hsoundsingle : G ≤ interp (.cons singleT data) (stageTableSoundFormula (singleStageRowFormula P A)) :=
    hs'.trans (inf_le_left.trans inf_le_right)
  have hsoundproduct : G ≤ interp (.cons productT data) (stageTableSoundFormula (splitStageRowFormula Q A)) :=
    hs'.trans inf_le_right
  have singleRead (n : ℕ) (x : DVec (bSet B) 23) :
      G ⊓ (bSet.pair (bSet.of_nat n) (packStage x) ∈ᴮ singleT) ≤
        ⨆ k : ℕ, namedIidCountBand samples n k ⊓ (packStage x =ᴮ packStage (stageFields (single k))) := by
    have ht0 := (stageRow_of_sound (singleStageRowFormula P A) data singleT hsoundsingle n x).trans_eq
      (singleStageRowFormula_realize P A data singleT (bSet.of_nat n) x)
    have ht : G ⊓ (bSet.pair (bSet.of_nat n) (packStage x) ∈ᴮ singleT) ≤
        ⨆ k : ℕ, namedIidCountBand samples n k ⊓ singleRowRequirements P A data n k x :=
      ht0.trans_eq (iSup_congr fun _ => inf_assoc _ _ _)
    refine (le_inf le_rfl ht).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro k
    apply le_iSup_of_le k
    let D := (G ⊓ (bSet.pair (bSet.of_nat n) (packStage x) ∈ᴮ singleT)) ⊓
      (namedIidCountBand samples n k ⊓ singleRowRequirements P A data n k x)
    change D ≤ _
    exact le_inf (inf_le_right.trans inf_le_left)
      (hSingle D n k x (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  change G ⊓ boolean_realize_bounded_formula (S := V B)
    (.cons repeats (.cons singleT (.cons productT .nil))) stagedLearningWithRepeat .nil ≤ _
  apply stagedLearningWithRepeat_mono_on
  · intro n q
    apply stageValue_le_with_row_transport
    intro x
    have hread0 := (stageRow_of_sound (splitStageRowFormula Q A) data productT hsoundproduct n x).trans_eq
      (splitStageRowFormula_realize Q A data productT (bSet.of_nat n) x)
    have hread : G ⊓ (bSet.pair (bSet.of_nat n) (packStage x) ∈ᴮ productT) ≤
        ⨆ r : ℕ, namedIidCountBand repeats n r ⊓
          ⨆ y : DVec (bSet B) 23, (bSet.pair (bSet.of_nat n) (packStage y) ∈ᴮ singleT) ⊓
            splitRowRequirements Q A data n r x y :=
      hread0.trans_eq (iSup_congr fun r => congrArg (namedIidCountBand repeats n r ⊓ ·)
        (iSup_congr fun _ => inf_assoc _ _ _))
    refine (le_inf le_rfl hread).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro r
    rw [← inf_assoc,inf_iSup_eq']
    apply iSup_le
    intro y
    let E := ((G ⊓ (bSet.pair (bSet.of_nat n) (packStage x) ∈ᴮ productT)) ⊓ namedIidCountBand repeats n r) ⊓
      ((bSet.pair (bSet.of_nat n) (packStage y) ∈ᴮ singleT) ⊓ splitRowRequirements Q A data n r x y)
    change E ≤ _
    have hEG : E ≤ G := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have ht : E ≤ ⨆ k : ℕ, namedIidCountBand samples n k ⊓ (packStage y =ᴮ packStage (stageFields (single k))) :=
      (le_inf hEG (inf_le_right.trans inf_le_left)).trans (singleRead n y)
    refine (le_inf le_rfl ht).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro k
    apply le_iSup_of_le (stageFields (product k r))
    let D := E ⊓ (namedIidCountBand samples n k ⊓ (packStage y =ᴮ packStage (stageFields (single k))))
    change D ≤ _
    have hR : D ≤ namedIidCountBand repeats n r := inf_le_left.trans (inf_le_left.trans inf_le_right)
    exact le_inf (rowMem_productCanonical product (le_inf (inf_le_right.trans inf_le_left) hR))
      (hProduct D n k r x y (inf_le_left.trans hEG) (inf_le_right.trans inf_le_right)
        (inf_le_left.trans (inf_le_right.trans inf_le_right)))
  · intro n q
    apply stageValue_le_with_row_transport
    intro x
    refine (singleRead n x).trans ?_
    apply iSup_le
    intro k
    exact le_iSup_of_le (stageFields (single k))
      (le_inf (rowMem_singleCanonical single inf_le_left) inf_le_right)

#print axioms legalStages_comparison_le
end A4CH
