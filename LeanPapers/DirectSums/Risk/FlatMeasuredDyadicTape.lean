import LeanPapers.DirectSums.Risk.MeasuredDyadicSchedule
import LeanPapers.DirectSums.Risk.MeasuredStageBlocks

/-! The iid sample and independent finite seed used by the dyadic menu. -/

open MeasureTheory
open scoped Classical BigOperators

noncomputable section
namespace LeanPapers.DirectSums.Risk

def dyadicBlockTotal (d j : ℕ) : ℕ := menuStageSampleSize (2*d) j

def dyadicDataSize (d J : ℕ) : ℕ := ∑ j : Fin J, dyadicBlockTotal d j.val

theorem dyadicDataSize_eq_menuScheduleSize (d J : ℕ) : dyadicDataSize d J = menuScheduleSize (2*d) J := by
  induction J with
  | zero => simp [dyadicDataSize,menuScheduleSize]
  | succ J ih =>
    unfold dyadicDataSize at ih ⊢
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin J, dyadicBlockTotal d j.val) + dyadicBlockTotal d J =
      menuScheduleSize (2*d) J + dyadicBlockTotal d J
    rw [ih]

abbrev DyadicRoundSeed (d J : ℕ) := (j : Fin J) → Fin ((menuStageBlockSize (2*d) j.val-1)+1)

def dyadicRoundLaw (d J : ℕ) : Measure (DyadicRoundSeed d J) :=
  Measure.pi (fun j : Fin J => uniformIndexLaw (menuStageBlockSize (2*d) j.val-1))

instance dyadicRoundLaw_isProbability (d J : ℕ) : IsProbabilityMeasure (dyadicRoundLaw d J) := by
  unfold dyadicRoundLaw
  infer_instance

private def dyadicSplit {Z : Type*} (d j : ℕ) (x : Fin (dyadicBlockTotal d j) → Z) :=
  (x ∘ Fin.castAdd ((menuStageBlockSize (2*d) j-1)+1), x ∘ Fin.natAdd (menuStageBlockSize (2*d) j))

def dyadicTapeFromSample {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (d J : ℕ)
    (q : LabeledSample X Y (dyadicDataSize d J) × DyadicRoundSeed d J) : MeasuredDyadicTape X Y d J :=
  fun j => (dyadicSplit d j.val (flatStageBlocks (fun i : Fin J => dyadicBlockTotal d i.val) q.1 j),q.2 j)

theorem measurable_dyadicTapeFromSample {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (d J : ℕ) : Measurable (dyadicTapeFromSample (X := X) (Y := Y) d J) := by
  apply measurable_pi_iff.mpr
  intro j
  let b := menuStageBlockSize (2*d) j.val
  let c := (b-1)+1
  have hf : Measurable (fun q : LabeledSample X Y (dyadicDataSize d J) × DyadicRoundSeed d J =>
      flatStageBlocks (fun i : Fin J => dyadicBlockTotal d i.val) q.1 j) :=
    (measurable_pi_apply j).comp ((flatStageBlocks (fun i : Fin J => dyadicBlockTotal d i.val)).measurable.comp measurable_fst)
  have hl : Measurable (fun x : Fin (b+c) → X×Y => x ∘ Fin.castAdd c) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (Fin.castAdd c i))
  have hr : Measurable (fun x : Fin (b+c) → X×Y => x ∘ Fin.natAdd b) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (Fin.natAdd b i))
  exact ((hl.prodMk hr).comp hf).prodMk ((measurable_pi_apply j).comp measurable_snd)

/-- Disjoint iid training blocks and independent round indices give exactly
the stage law used to prove contraction. -/
theorem measurePreserving_dyadicTapeFromSample {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (d J : ℕ) (D : Measure (X×Y)) [IsProbabilityMeasure D] :
    MeasurePreserving (dyadicTapeFromSample d J)
      ((Measure.pi (fun _ : Fin (dyadicDataSize d J) => D)).prod (dyadicRoundLaw d J))
      (measuredDyadicTapeLaw d J D) := by
  let C (j : Fin J) := Measure.pi (fun _ : Fin (dyadicBlockTotal d j.val) => D)
  let E (j : Fin J) := uniformIndexLaw (menuStageBlockSize (2*d) j.val-1)
  have hFlat := measurePreserving_flatStageBlocks (fun j : Fin J => dyadicBlockTotal d j.val) D
  have hPair := measurePreserving_pairStageBlocks C E
  have hSplit (j : Fin J) : MeasurePreserving (Prod.map (dyadicSplit (Z := X×Y) d j.val) id)
      ((C j).prod (E j)) (measuredDyadicStageLaw d j.val D) :=
    (iid_split_training_blocks D (menuStageBlockSize (2*d) j.val) _).prod (MeasurePreserving.id (E j))
  exact (measurePreserving_pi (fun j => (C j).prod (E j)) (fun j => measuredDyadicStageLaw d j.val D) hSplit).comp
    (hPair.comp (hFlat.prod (MeasurePreserving.id (dyadicRoundLaw d J))))

end LeanPapers.DirectSums.Risk
