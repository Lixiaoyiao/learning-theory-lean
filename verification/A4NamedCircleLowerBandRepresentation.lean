import A4NamedCircleLowerAdmissibleBand

/-! Joint measurable readings of the actual completed risk sublevels. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4SectionRisk
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- An actual completed training sublevel has a joint measurable
representative on the binary IID draw space. Both its membership and its
probability are the ones used by the admissible learner's risk formulas. -/
theorem markedCircleAdmissible_sublevel_represents {I : Type}
    (T : Name I) (n : ℕ) (rule t : Name I) (q : ℚ) {Γ : B I}
    (hRule : Γ ≤ (markedCircleRiskNames T n).admissible rule)
    (ht : Γ ≤ t ∈ᴮ (markedCircleRiskNames T n).targets) :
    ∃ U p : Name I, ∃ E : SectionData I, ∃ N : Name I,
      (Γ ≤ bSet.pair U p ∈ᴮ markedCircleIIDProbabilityGraph I n) ∧
      (Γ ≤ p =ᴮ namedBinarySectionProbability E.val E.property) ∧
      (Γ ≤ randomCodedNull N) ∧ ∀ F : BinaryReading I,
        let Δ := Γ ⊓ (binaryReadingName F ∈ᴮ N)ᶜ
        Δ ⊓ markedCircleSectionBelow T n rule t (namedMarkedCircleIIDReading n F) q =
          Δ ⊓ ofSet ((fun ω => (ω,F.val ω)) ⁻¹' E.val)
            (E.property.preimage (measurable_id.prodMk F.property)) := by
  obtain ⟨U,hU,hBand⟩ := markedCircleAdmissible_sublevel T n rule t q hRule ht
  let D := markedCircleIIDProbabilityGraph I n
  let P (p : Name I) := (p ∈ᴮ dedekindCutSpace I) ⊓ (bSet.pair U p ∈ᴮ D)
  have hTotal := (markedCircleIIDProbabilityGraph_is_function I n).trans (inf_le_left.trans inf_le_right)
  have hProb : Γ ≤ ⨆ p : Name I, P p :=
    (le_inf (le_top.trans (hTotal.trans (iInf_le _ U))) hU).trans bv_imp_elim
  obtain ⟨p,hp⟩ := bSet.exists_convert hProb (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  have hpG : Γ ≤ bSet.pair U p ∈ᴮ D := hp.trans inf_le_right
  let Q := binaryDecoderPreimage (markedCircleIIDDecodeGraph I n) U
  have hPre : Γ ≤ bSet.pair Q p ∈ᴮ completedBinaryProbabilityGraph I := by
    have h := hpG
    change Γ ≤ bSet.pair U p ∈ᴮ markedCircleIIDProbabilityGraph I n at h
    rw [markedCircleIIDProbabilityGraph,binaryPushforwardCompletedProbabilityGraph_pair] at h
    exact h.trans inf_le_right
  obtain ⟨E,N,hN,hOff,hReading⟩ := completedBinaryProbabilityGraph_represents hPre
  refine ⟨U,p,E,N,hpG,hReading,hN,fun F => ?_⟩
  let z := binaryReadingName F
  let s := namedMarkedCircleIIDReading n F
  let Δ := Γ ⊓ (z ∈ᴮ N)ᶜ
  have hz : (⊤ : B I) ≤ z ∈ᴮ binaryCarrier I := measuredBinaryPoint_mem_carrier F.val F.property
  have hEq : Δ ≤ bihimp (z ∈ᴮ Q) (z ∈ᴮ namedBinarySection E.val E.property) :=
    (le_inf ((le_inf (inf_le_left.trans (hOff.trans (iInf_le _ z))) (le_top.trans hz)).trans bv_imp_elim)
      inf_le_right).trans bv_imp_elim
  have hLocal : Δ ⊓ (z ∈ᴮ Q) = Δ ⊓ (z ∈ᴮ namedBinarySection E.val E.property) :=
    le_antisymm (le_inf inf_le_left (le_himp_iff.mp (hEq.trans inf_le_right)))
      (le_inf inf_le_left (le_himp_iff.mp (hEq.trans inf_le_left)))
  have hDecoder : (z ∈ᴮ Q) = (s ∈ᴮ U) := markedCircleIIDPreimage_mem_reading n U F
  change Δ ⊓ markedCircleSectionBelow T n rule t s q = _
  rw [← namedBinarySection_mem_measuredPoint E.val E.property F.val F.property]
  calc
    _ = (z ∈ᴮ N)ᶜ ⊓ (Γ ⊓ markedCircleSectionBelow T n rule t s q) := by unfold Δ; ac_rfl
    _ = (z ∈ᴮ N)ᶜ ⊓ (Γ ⊓ (s ∈ᴮ U)) := congrArg (fun v => (z ∈ᴮ N)ᶜ ⊓ v) (hBand s).symm
    _ = Δ ⊓ (z ∈ᴮ Q) := by rw [hDecoder]; unfold Δ; ac_rfl
    _ = _ := hLocal

#print axioms markedCircleAdmissible_sublevel_represents

end A4MarkedCircle
