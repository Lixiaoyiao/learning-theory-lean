import A4CHNamedProbabilityCanonical

/-! Completing any intermediate sigma algebra of a probability space
gives the same result if it is contained in the original completion
and carries the original completed masses. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {G : B} {X σ τ g h n m : bSet B}

private abbrev outer (p : NamedProbabilityCutReading G X σ g n) :=
  namedBorelOuterNull X σ p.mass

private abbrev completeFamily (p : NamedProbabilityCutReading G X σ g n) :=
  namedCompletedFamily X σ (outer p)

private theorem in_completion_of_measurable
    (p : NamedProbabilityCutReading G X σ g n) {D : B} {E : bSet B}
    (hD : D ≤ G) (hE : D ≤ E ∈ᴮ σ) : D ≤ E ∈ᴮ completeFamily p :=
  namedCompletedFamily_contains (hD.trans p.finite.sigma) hE (hD.trans (namedBorelOuterNull_empty p))

private theorem null_of_completion_mass_zero
    (p : NamedProbabilityCutReading G X σ g n) {D : B} {E : bSet B}
    (hD : D ≤ G) (hE : D ≤ E ∈ᴮ completeFamily p)
    (h₀ : D ≤ p.completion.reading.mass E =ᴮ checkedCut 0) :
    D ≤ E ∈ᴮ outer p :=
  (le_inf le_rfl h₀).trans (le_bihimp_iff.mp ((le_inf hD hE).trans (p.completion.reading.null_iff E))).2

set_option maxHeartbeats 1500000 in
/-- Canonical completions, null ideals, and masses are invariant under a
legal enlargement of the initial sigma algebra inside its completion. -/
theorem namedNestedCompletions_agree
    (μ : NamedProbabilityCutReading G X σ g n) (ν : NamedProbabilityCutReading G X τ h m)
    (hSub : G ≤ σ ⊆ᴮ τ) (hComp : G ≤ τ ⊆ᴮ completeFamily μ)
    (hMass : ∀ U, G ⊓ (U ∈ᴮ τ) ≤ ν.mass U =ᴮ μ.completion.reading.mass U) :
    (G ≤ completeFamily ν =ᴮ completeFamily μ) ∧
    (G ≤ outer ν =ᴮ outer μ) ∧
    ∀ U, G ⊓ (U ∈ᴮ completeFamily ν) ≤
      ν.completion.reading.mass U =ᴮ μ.completion.reading.mass U := by
  have hRestr {D : B} {E : bSet B} (hD : D ≤ G) (hE : D ≤ E ∈ᴮ σ) :
      D ≤ ν.mass E =ᴮ μ.mass E := bSet.bv_trans
    ((le_inf hD (bSet.mem_of_mem_subset (hD.trans hSub) hE)).trans (hMass E))
    ((le_inf hD hE).trans (μ.completion.preserves_borel_mass E))
  have hToComp {D : B} {E : bSet B} (hD : D ≤ G) (hE : D ≤ E ∈ᴮ τ) :
      D ≤ E ∈ᴮ completeFamily μ := bSet.mem_of_mem_subset (hD.trans hComp) hE
  have hToOuter {D : B} {E : bSet B} (hD : D ≤ G) (hE : D ≤ E ∈ᴮ τ)
      (hZ : D ≤ ν.mass E =ᴮ checkedCut 0) : D ≤ E ∈ᴮ outer μ :=
    null_of_completion_mass_zero μ hD (hToComp hD hE)
      (bSet.bv_trans (bSet.bv_symm ((le_inf hD hE).trans (hMass E))) hZ)
  have hNν : G ≤ outer ν ⊆ᴮ outer μ := by
    apply namedEvent_subset_of_mem
    intro U
    let D := G ⊓ (U ∈ᴮ outer ν)
    have hD : D ≤ G := inf_le_left
    obtain ⟨E,hE,hZ,hUE⟩ := exists_namedBorelOuterNull_cover ν hD (show D ≤ U ∈ᴮ outer ν from inf_le_right)
    obtain ⟨F,hF,hFz,hEF⟩ := exists_namedBorelOuterNull_cover μ hD (hToOuter hD hE hZ)
    exact namedBorelOuterNull_enter μ hD hF hFz (bSet.subset_trans' hUE hEF)
  have hNμ : G ≤ outer μ ⊆ᴮ outer ν := by
    apply namedEvent_subset_of_mem
    intro U
    let D := G ⊓ (U ∈ᴮ outer μ)
    have hD : D ≤ G := inf_le_left
    obtain ⟨E,hE,hZ,hUE⟩ := exists_namedBorelOuterNull_cover μ hD (show D ≤ U ∈ᴮ outer μ from inf_le_right)
    exact namedBorelOuterNull_enter ν hD (bSet.mem_of_mem_subset (hD.trans hSub) hE)
      (bSet.bv_trans (hRestr hD hE) hZ) hUE
  have hFν : G ≤ completeFamily ν ⊆ᴮ completeFamily μ := by
    apply namedEvent_subset_of_mem
    intro U
    let D := G ⊓ (U ∈ᴮ completeFamily ν)
    have hD : D ≤ G := inf_le_left
    have hU : D ≤ U ∈ᴮ completeFamily ν := inf_le_right
    obtain ⟨A,E,hA,hE,hZ,hOff⟩ := exists_namedCompletedBorel_rep ν hD hU
    obtain ⟨P,N,hP,hN,hNZ,hAP⟩ := exists_namedCompletedBorel_rep μ hD (hToComp hD hA)
    obtain ⟨M,hM,hMZ,hEM⟩ := exists_namedBorelOuterNull_cover μ hD (hToOuter hD hE hZ)
    have hσ := hD.trans μ.finite.sigma
    exact namedCompletedBorel_enter μ hD (sigmaEvent_subset (hD.trans ν.completion.reading.finite.sigma) hU)
      hP (namedUnion₂_sigma hσ hM hN) (namedBorelZero_union₂ μ hD hM hN hMZ hNZ)
      (namedAgreesOff_trans (namedAgreesOff_enlarge hOff hEM) hAP)
  have hFμ : G ≤ completeFamily μ ⊆ᴮ completeFamily ν := by
    apply namedEvent_subset_of_mem
    intro U
    let D := G ⊓ (U ∈ᴮ completeFamily μ)
    have hD : D ≤ G := inf_le_left
    have hU : D ≤ U ∈ᴮ completeFamily μ := inf_le_right
    obtain ⟨A,E,hA,hE,hZ,hOff⟩ := exists_namedCompletedBorel_rep μ hD hU
    exact namedCompletedBorel_enter ν hD (sigmaEvent_subset (hD.trans μ.completion.reading.finite.sigma) hU)
      (bSet.mem_of_mem_subset (hD.trans hSub) hA) (bSet.mem_of_mem_subset (hD.trans hSub) hE)
      (bSet.bv_trans (hRestr hD hE) hZ) hOff
  refine ⟨bSet.subset_ext hFν hFμ,bSet.subset_ext hNν hNμ,fun U => ?_⟩
  let D := G ⊓ (U ∈ᴮ completeFamily ν)
  have hD : D ≤ G := inf_le_left
  have hU : D ≤ U ∈ᴮ completeFamily ν := inf_le_right
  obtain ⟨A,E,hA,hE,hZ,hOff⟩ := exists_namedCompletedBorel_rep ν hD hU
  have hZeroν := bSet.bv_trans ((le_inf hD hE).trans (ν.completion.preserves_borel_mass E)) hZ
  have hZeroμ := bSet.bv_trans (bSet.bv_symm ((le_inf hD hE).trans (hMass E))) hZ
  have hνU := (ν.completion.reading.finite.on hD).eq_of_agreesOff hU
    (in_completion_of_measurable ν hD hA) (in_completion_of_measurable ν hD hE) hZeroν hOff
  have hμU := (μ.completion.reading.finite.on hD).eq_of_agreesOff
    (bSet.mem_of_mem_subset (hD.trans hFν) hU) (hToComp hD hA) (hToComp hD hE) hZeroμ hOff
  exact bSet.bv_trans hνU (bSet.bv_trans ((le_inf hD hA).trans (ν.completion.preserves_borel_mass A))
    (bSet.bv_trans ((le_inf hD hA).trans (hMass A)) (bSet.bv_symm hμU)))

#print axioms namedNestedCompletions_agree

end A4CH
