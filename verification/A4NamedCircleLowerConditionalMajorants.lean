import A4NamedCircleLowerConditionalReading
import A4NamedCircleLowerScoreFailure

/-! Conditional Haar majorants for actual marker failures. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4SectionRisk MeasureTheory Set Filter Lattice
open scoped bSet Flypitch ENNReal unitInterval Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (J : Type) := J → Stream
private abbrev B (J : Type) := RandomRealProbabilityAlgebra J
private abbrev Name (J : Type) := RandomRationalName J

/-- Add the unsupported ordinary points to the exact conditional mass.
The added set is Haar-null for each site. -/
def conditionalSlotFailureMajorant {Ω : Type*} {n : ℕ} (i : Fin (n+1))
    (E : Set (Ω × Stream)) (p : Ω × G) : ℝ≥0∞ :=
  if p.2 ∈ fairBinaryCircleSlotUnsupported i then 1 else fairBinaryCircleSlotSectionMass i E p

theorem conditionalSlotFailureMajorant_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (i : Fin (n+1)) (E : Set (Ω × Stream)) (hE : MeasurableSet E) :
    Measurable (conditionalSlotFailureMajorant i E) :=
  Measurable.ite ((fairBinaryCircleSlotUnsupported_measurable i).preimage measurable_snd)
    measurable_const (fairBinaryCircleSlotSectionMass_measurable i E hE)

/-- Each actual named marker failure on the prescribed one-circle training
tuple forces the corresponding conditional majorant to be one. The
proof tests the same conditional decoder under every fixed uniform seed. -/
theorem namedMarkerFailure_le_conditionalSlotMajorant {J : Type}
    (A : Set (Sample J)) (hA : MeasurableSet A) (T rule t : Name J) {n : ℕ}
    (i : Fin (n+1)) (E : SectionData J)
    (hEvent : ∀ F : BinaryReading J,
      (ofSet A hA : B J) ⊓ markerFailureAtTraining T (n+1) rule t (namedMarkedCircleIIDReading (n+1) F) ≤
        ofSet ((fun ω => (ω,F.val ω)) ⁻¹' E.val)
          (E.property.preimage (measurable_id.prodMk F.property)))
    (x : Sample J → G) (hx : Measurable x) :
    (ofSet A hA : B J) ⊓ markerFailureAtTraining T (n+1) rule t
      (circleTupleName (n+1) (oneOrdinarySample i (namedCircleParam x hx))) ≤
      ofSet {ω | 1 ≤ conditionalSlotFailureMajorant i E.val (ω,x ω)}
        (measurableSet_le measurable_const
          ((conditionalSlotFailureMajorant_measurable i E.val E.property).comp (measurable_id.prodMk hx))) := by
  let Γ : B J := ofSet A hA
  let s := circleTupleName (n+1) (oneOrdinarySample i (namedCircleParam x hx))
  let H := Γ ⊓ markerFailureAtTraining T (n+1) rule t s
  let good : Set (Sample J) := x ⁻¹' (fairBinaryCircleSlotUnsupported i)ᶜ
  have hGood : MeasurableSet good := (fairBinaryCircleSlotUnsupported_measurable i).compl.preimage hx
  let Gc : B J := ofSet good hGood
  let Δ := H ⊓ Gc
  let test : Set (Sample J) := {ω | 1 ≤ conditionalSlotFailureMajorant i E.val (ω,x ω)}
  have ht : MeasurableSet test := measurableSet_le measurable_const
    ((conditionalSlotFailureMajorant_measurable i E.val E.property).comp (measurable_id.prodMk hx))
  have hOutside : H ⊓ Gcᶜ ≤ (ofSet test ht : B J) := by
    refine inf_le_right.trans ?_
    change (ofSet good hGood : B J)ᶜ ≤ ofSet test ht
    rw [← ofSet_compl]
    apply (ofSet_le_iff _ _).mpr
    apply Eventually.of_forall
    intro ω hw
    have hBad : x ω ∈ fairBinaryCircleSlotUnsupported i := not_not.mp hw
    change 1 ≤ conditionalSlotFailureMajorant i E.val (ω,x ω)
    simp only [conditionalSlotFailureMajorant,hBad,if_true,le_rfl]
  have hInside : Δ ≤ (ofSet test ht : B J) := by
    obtain ⟨C,hC,hRep⟩ := Δ.property
    have hRep' : (ofSet C hC : B J) = Δ := Subtype.ext hRep
    have hWithin : ∀ᵐ ω ∂randomRealProductMeasure J, ω ∈ C → x ω ∉ fairBinaryCircleSlotUnsupported i :=
      (ofSet_le_iff _ _).mp (hRep'.le.trans inf_le_right)
    obtain ⟨g,hg,hLaw,_⟩ := exists_fairBinaryCircleSlotSampler i
    have hRead := fairBinaryCircleSlotSampler_reads_on i g hg hLaw x hx C hC hWithin
    have hSeeds : ∀ᵐ u ∂(volume : Measure I), ∀ᵐ ω ∂randomRealProductMeasure J,
        ω ∈ C → (ω,g (x ω) u) ∈ E.val := by
      filter_upwards [hRead] with u hu
      let F : BinaryReading J := ⟨fun ω => g (x ω) u,hg.comp (hx.prodMk measurable_const)⟩
      have hM : Δ ≤ markerFailureAtTraining T (n+1) rule t (namedMarkedCircleIIDReading (n+1) F) :=
        bSet.bv_rw'' (bSet.bv_symm (hRep'.ge.trans hu)) (inf_le_left.trans inf_le_right)
          (markerFailureAtTraining_ext T (n+1) rule t)
      have h := (le_inf (inf_le_left.trans inf_le_left) hM).trans (hEvent F)
      exact (ofSet_le_iff _ _).mp (hRep'.le.trans h)
    let P : Set (Sample J × I) := {p | p.1 ∈ C → (p.1,g (x p.1) p.2) ∈ E.val}
    let eval (p : Sample J × I) := (p.1,g (x p.1) p.2)
    have heval : Measurable eval :=
      measurable_fst.prodMk (hg.comp ((hx.comp measurable_fst).prodMk measurable_snd))
    have hP : MeasurableSet P := by
      have he : P = (Prod.fst ⁻¹' C)ᶜ ∪ eval ⁻¹' E.val := by
        ext p
        simp [P,eval]
        tauto
      rw [he]
      exact (hC.preimage measurable_fst).compl.union (E.property.preimage heval)
    have hSwap := (Measure.ae_ae_comm hP).mpr hSeeds
    rw [← hRep']
    apply (ofSet_le_iff _ _).mpr
    filter_upwards [hSwap,hWithin] with ω hω hgood hmem
    have hG : Measurable (g (x ω)) := hg.comp (measurable_const.prodMk measurable_id)
    have hSlice : MeasurableSet (Prod.mk ω ⁻¹' E.val) :=
      E.property.preimage (measurable_const.prodMk measurable_id)
    have hAE : (g (x ω) ⁻¹' (Prod.mk ω ⁻¹' E.val)) =ᵐ[(volume : Measure I)] univ := by
      apply eventuallyEq_set.mpr
      exact hω.mono (fun u hu => iff_true_intro (hu hmem))
    have hOne : fairBinaryCircleSlotKernel i (x ω) (Prod.mk ω ⁻¹' E.val) = 1 := by
      rw [← hLaw,Measure.map_apply hG hSlice,measure_congr hAE,measure_univ]
    change 1 ≤ conditionalSlotFailureMajorant i E.val (ω,x ω)
    simp only [conditionalSlotFailureMajorant,hgood hmem,if_false,fairBinaryCircleSlotSectionMass,hOne,le_rfl]
  change H ≤ _
  have hSplit : H = (H ⊓ Gc) ⊔ (H ⊓ Gcᶜ) := by
    rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [hSplit]
  exact sup_le hInside hOutside

#print axioms namedMarkerFailure_le_conditionalSlotMajorant

end A4MarkedCircle
