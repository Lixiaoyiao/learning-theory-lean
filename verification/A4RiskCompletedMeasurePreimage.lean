import A4CHNamedCompletedReferenceLaw
import A4NamedFunctionPreimageBorel
import A4RiskTrainingEventTransport

/-! A named measure-preserving map preserves completed events, their
probability lookups and the complete null ideal under inverse image. -/

open A4BooleanReal A4Borel Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedPreimage_subset {D : B} (f X U : bSet B) : D ≤ namedPreimage f X U ⊆ᴮ X := by
  apply namedEvent_subset_of_mem
  intro x
  rw [namedPreimage_mem]
  exact inf_le_right.trans inf_le_left

theorem namedBorelPreimage_agreesOff {D : B} {f X Y P Q N : bSet B}
    (hF : D ≤ bSet.is_function X Y f) (h : D ≤ namedAgreesOff P Q N) :
    D ≤ namedAgreesOff (namedPreimage f X P) (namedPreimage f X Q) (namedPreimage f X N) := by
  apply le_iInf
  intro x
  rw [← _root_.deduction]
  let C := D ⊓ (x ∈ᴮ namedPreimage f X N)ᶜ
  let E := C ⊓ (x ∈ᴮ X)
  have hED : E ≤ D := inf_le_left.trans inf_le_left
  have hX : E ≤ x ∈ᴮ X := inf_le_right
  obtain ⟨y,_,hxy⟩ := namedFunction_value_exists (hED.trans hF) hX
  have he (U : bSet B) : E ⊓ (x ∈ᴮ namedPreimage f X U) = E ⊓ (y ∈ᴮ U) :=
    namedPreimage_value_on (hED.trans (hF.trans (inf_le_left.trans inf_le_left))) hX hxy
  have hEN : E ≤ (y ∈ᴮ N)ᶜ := by
    rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le,← he N]
    exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) inf_le_right).trans compl_inf_eq_bot.le
  have hEq := namedAgreesOff_at (hED.trans h) hEN
  change C ≤ biimp (x ∈ᴮ namedPreimage f X P) (x ∈ᴮ namedPreimage f X Q)
  apply le_inf
  · rw [← _root_.deduction]
    have hx : C ⊓ (x ∈ᴮ namedPreimage f X P) ≤ x ∈ᴮ X :=
      bSet.mem_of_mem_subset (namedPreimage_subset f X P) inf_le_right
    have hA := le_inf inf_le_left hx
    have hP := ((le_inf hA inf_le_right).trans_eq (he P)).trans inf_le_right
    have hQ := (le_inf (hA.trans (hEq.trans biimp_mp)) hP).trans bv_imp_elim
    exact ((le_inf hA hQ).trans_eq (he Q).symm).trans inf_le_right
  · rw [← _root_.deduction]
    have hx : C ⊓ (x ∈ᴮ namedPreimage f X Q) ≤ x ∈ᴮ X :=
      bSet.mem_of_mem_subset (namedPreimage_subset f X Q) inf_le_right
    have hA := le_inf inf_le_left hx
    have hQ := ((le_inf hA inf_le_right).trans_eq (he Q)).trans inf_le_right
    have hP := (le_inf (hA.trans (hEq.trans biimp_mpr)) hQ).trans bv_imp_elim
    exact ((le_inf hA hP).trans_eq (he P).symm).trans inf_le_right

/-- The part of measure preservation involving just Borel events suffices
to give measure preservation of the completed laws. -/
theorem namedCompletedPreimage_measure {G D : B} {X Y σ τ gx gy nx ny f P : bSet B}
    (μ : NamedProbabilityCutReading G X σ gx nx) (ν : NamedProbabilityCutReading G Y τ gy ny)
    (hF : G ≤ bSet.is_function X Y f)
    (hB : ∀ (E : B) (U : bSet B), E ≤ G → E ≤ U ∈ᴮ τ →
      (E ≤ namedPreimage f X U ∈ᴮ σ) ∧ (E ≤ μ.mass (namedPreimage f X U) =ᴮ ν.mass U))
    (hD : D ≤ G) (hP : D ≤ P ∈ᴮ namedCompletedFamily Y τ (namedBorelOuterNull Y τ ν.mass)) :
    (D ≤ namedPreimage f X P ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) ∧
    (D ≤ μ.completion.reading.mass (namedPreimage f X P) =ᴮ ν.completion.reading.mass P) := by
  obtain ⟨Q,N,hQ,hN,h0,hOff⟩ := exists_namedCompletedBorel_rep ν hD hP
  let T := namedPreimage f X P
  let V := namedPreimage f X Q
  let M := namedPreimage f X N
  obtain ⟨hV,hVm⟩ := hB D Q hD hQ
  obtain ⟨hM,hMm⟩ := hB D N hD hN
  have hMz := bSet.bv_trans hMm h0
  have hE : D ≤ namedAgreesOff T V M := namedBorelPreimage_agreesOff (hD.trans hF) hOff
  have hT := namedCompletedBorel_enter μ hD (namedPreimage_subset f X P) hV hM hMz hE
  refine ⟨hT,?_⟩
  have mass_rep {X σ g N P Q N₀ : bSet B} (law : NamedProbabilityCutReading G X σ g N)
      (hP : D ≤ P ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ law.mass))
      (hQ : D ≤ Q ∈ᴮ σ) (hN : D ≤ N₀ ∈ᴮ σ) (hz : D ≤ law.mass N₀ =ᴮ checkedCut 0)
      (hOff : D ≤ namedAgreesOff P Q N₀) : D ≤ law.completion.reading.mass P =ᴮ law.mass Q := by
    let C := law.completion
    have hEmpty := hD.trans (namedBorelOuterNull_empty law)
    have hσ := hD.trans law.finite.sigma
    have hQ' := namedCompletedFamily_contains hσ hQ hEmpty
    have hN' := namedCompletedFamily_contains hσ hN hEmpty
    have hN₀ := bSet.bv_trans ((le_inf hD hN).trans (C.preserves_borel_mass N₀)) hz
    exact bSet.bv_trans ((C.reading.finite.on hD).eq_of_agreesOff hP hQ' hN' hN₀ hOff)
      ((le_inf hD hQ).trans (C.preserves_borel_mass Q))
  exact bSet.bv_trans (mass_rep μ hT hV hM hMz hE)
    (bSet.bv_trans hVm (bSet.bv_symm (mass_rep ν hP hQ hN h0 hOff)))

#print axioms namedCompletedPreimage_measure
end A4CH

