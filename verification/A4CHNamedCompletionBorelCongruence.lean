import A4CHNamedCompletedReferenceLaw

/-! The named completion depends only on the exact Borel event masses. -/

open A4BooleanReal A4CH Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {Γ : B} {X σ g h n m : bSet B}

theorem namedBorelOuterNull_congr_on_borel
    (μ : NamedProbabilityCutReading Γ X σ g n) (ν : NamedProbabilityCutReading Γ X σ h m)
    (he : ∀ U, Γ ⊓ (U ∈ᴮ σ) ≤ μ.mass U =ᴮ ν.mass U) :
    Γ ≤ namedBorelOuterNull X σ μ.mass =ᴮ namedBorelOuterNull X σ ν.mass := by
  have one {g h n m : bSet B} (μ : NamedProbabilityCutReading Γ X σ g n)
      (ν : NamedProbabilityCutReading Γ X σ h m)
      (he : ∀ U, Γ ⊓ (U ∈ᴮ σ) ≤ μ.mass U =ᴮ ν.mass U) :
      Γ ≤ namedBorelOuterNull X σ μ.mass ⊆ᴮ namedBorelOuterNull X σ ν.mass := by
    apply namedEvent_subset_of_mem
    intro U
    let D := Γ ⊓ (U ∈ᴮ namedBorelOuterNull X σ μ.mass)
    obtain ⟨N,hN,h0,hS⟩ := exists_namedBorelOuterNull_cover μ (inf_le_left : D ≤ Γ) inf_le_right
    exact namedBorelOuterNull_enter ν inf_le_left hN (bSet.bv_trans
      (bSet.bv_symm ((le_inf inf_le_left hN).trans (he N))) h0) hS
  exact bSet.subset_ext (one μ ν he) (one ν μ (fun U => bSet.bv_symm (he U)))

private theorem completion_enter_borel {D : B} (μ : NamedProbabilityCutReading Γ X σ g n)
    (hD : D ≤ Γ) {U : bSet B} (hU : D ≤ U ∈ᴮ σ) :
    D ≤ U ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass) :=
  namedCompletedBorel_enter μ hD (sigmaEvent_subset (hD.trans μ.finite.sigma) hU) hU
    (hD.trans μ.finite.empty_mem) (hD.trans μ.finite.empty) (namedAgreesOff_of_eq bSet.bv_refl)

theorem namedCompletionFamily_congr_on_borel
    (μ : NamedProbabilityCutReading Γ X σ g n) (ν : NamedProbabilityCutReading Γ X σ h m)
    (he : ∀ U, Γ ⊓ (U ∈ᴮ σ) ≤ μ.mass U =ᴮ ν.mass U) :
    Γ ≤ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass) =ᴮ
      namedCompletedFamily X σ (namedBorelOuterNull X σ ν.mass) := by
  have one {g h n m : bSet B} (μ : NamedProbabilityCutReading Γ X σ g n)
      (ν : NamedProbabilityCutReading Γ X σ h m)
      (he : ∀ U, Γ ⊓ (U ∈ᴮ σ) ≤ μ.mass U =ᴮ ν.mass U) :
      Γ ≤ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass) ⊆ᴮ
        namedCompletedFamily X σ (namedBorelOuterNull X σ ν.mass) := by
    apply namedEvent_subset_of_mem
    intro U
    let D := Γ ⊓ (U ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass))
    have hD : D ≤ Γ := inf_le_left
    have hU : D ≤ U ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass) := inf_le_right
    obtain ⟨V,N,hV,hN,h0,hEq⟩ := exists_namedCompletedBorel_rep μ hD hU
    have hSub : D ≤ U ⊆ᴮ X := bSet.bv_powerset_spec.mpr
      ((hU.trans_eq (namedCompletedFamily_mem _ _ _ U)).trans inf_le_left)
    exact namedCompletedBorel_enter ν hD hSub hV hN
      (bSet.bv_trans (bSet.bv_symm ((le_inf hD hN).trans (he N))) h0) hEq
  exact bSet.subset_ext (one μ ν he) (one ν μ (fun U => bSet.bv_symm (he U)))

set_option maxHeartbeats 1300000 in
theorem namedCompletionMass_congr_on_borel {D : B}
    (μ : NamedProbabilityCutReading Γ X σ g n) (ν : NamedProbabilityCutReading Γ X σ h m)
    (he : ∀ U, Γ ⊓ (U ∈ᴮ σ) ≤ μ.mass U =ᴮ ν.mass U)
    (hD : D ≤ Γ) (U : bSet B)
    (hU : D ≤ U ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) :
    D ≤ μ.completion.reading.mass U =ᴮ ν.completion.reading.mass U := by
  obtain ⟨V,N,hV,hN,h0,hEq⟩ := exists_namedCompletedBorel_rep μ hD hU
  let C := μ.completion
  let C' := ν.completion
  have h0' : D ≤ ν.mass N =ᴮ checkedCut 0 :=
    bSet.bv_trans (bSet.bv_symm ((le_inf hD hN).trans (he N))) h0
  have hU' : D ≤ U ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ ν.mass) :=
    bSet.mem_congr bSet.bv_refl (hD.trans (namedCompletionFamily_congr_on_borel μ ν he)) hU
  have hZ : D ≤ C.reading.mass N =ᴮ checkedCut 0 :=
    bSet.bv_trans ((le_inf hD hN).trans (C.preserves_borel_mass N)) h0
  have hZ' : D ≤ C'.reading.mass N =ᴮ checkedCut 0 :=
    bSet.bv_trans ((le_inf hD hN).trans (C'.preserves_borel_mass N)) h0'
  have hM : D ≤ C.reading.mass U =ᴮ C.reading.mass V :=
    (C.reading.finite.on hD).eq_of_agreesOff hU (completion_enter_borel μ hD hV)
      (completion_enter_borel μ hD hN) hZ hEq
  have hM' : D ≤ C'.reading.mass U =ᴮ C'.reading.mass V :=
    (C'.reading.finite.on hD).eq_of_agreesOff hU' (completion_enter_borel ν hD hV)
      (completion_enter_borel ν hD hN) hZ' hEq
  exact bSet.bv_trans hM (bSet.bv_trans ((le_inf hD hV).trans (C.preserves_borel_mass V))
    (bSet.bv_trans ((le_inf hD hV).trans (he V))
      (bSet.bv_symm (bSet.bv_trans hM' ((le_inf hD hV).trans (C'.preserves_borel_mass V))))))

set_option maxHeartbeats 1400000 in
theorem namedCompletionGraph_congr_on_borel
    (μ : NamedProbabilityCutReading Γ X σ g n) (ν : NamedProbabilityCutReading Γ X σ h m)
    (he : ∀ U, Γ ⊓ (U ∈ᴮ σ) ≤ μ.mass U =ᴮ ν.mass U) :
    Γ ≤ μ.completion.graph =ᴮ ν.completion.graph := by
  have one {g h n m : bSet B} (μ : NamedProbabilityCutReading Γ X σ g n)
      (ν : NamedProbabilityCutReading Γ X σ h m)
      (he : ∀ U, Γ ⊓ (U ∈ᴮ σ) ≤ μ.mass U =ᴮ ν.mass U) :
      Γ ≤ μ.completion.graph ⊆ᴮ ν.completion.graph := by
    apply namedEvent_subset_of_mem
    intro z
    let D := Γ ⊓ (z ∈ᴮ μ.completion.graph)
    have hD : D ≤ Γ := inf_le_left
    have hFn := μ.completion.is_probability.function
    have hz := bSet.mem_of_mem_subset (hD.trans (hFn.trans inf_le_right))
      (inf_le_right : D ≤ z ∈ᴮ μ.completion.graph)
    obtain ⟨U,hU,p,_,hp⟩ := bSet.mem_prod_iff₂.mp hz
    have hU' := bSet.mem_congr bSet.bv_refl (hD.trans (namedCompletionFamily_congr_on_borel μ ν he)) hU
    have hOld : D ≤ bSet.pair U p ∈ᴮ μ.completion.graph := bSet.mem_congr hp bSet.bv_refl inf_le_right
    have heP : D ≤ p =ᴮ μ.completion.reading.mass U :=
      bSet.eq_of_is_func_of_eq (hD.trans (hFn.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl hOld
        ((le_inf hD hU).trans (μ.completion.reading.lookup U))
    have hEq := bSet.bv_trans hp (bSet.pair_congr bSet.bv_refl 
      (bSet.bv_trans heP (namedCompletionMass_congr_on_borel μ ν he hD U hU)))
    exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl
      ((le_inf hD hU').trans (ν.completion.reading.lookup U))
  exact bSet.subset_ext (one μ ν he) (one ν μ (fun U => bSet.bv_symm (he U)))

#print axioms namedBorelOuterNull_congr_on_borel
#print axioms namedCompletionFamily_congr_on_borel
#print axioms namedCompletionGraph_congr_on_borel

end A4CH

