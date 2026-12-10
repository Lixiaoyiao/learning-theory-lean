import A4CHNamedProbabilityCanonical
import A4CHNamedProductStripGenerators

/-! Rectangles of completed factors are measurable in the completion of
the original product. Their probability is the product of completed
factor probabilities. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedRectangle_agreesOff {D : B} {X Y U V P Q N M : bSet B}
    (hU : D ≤ U ⊆ᴮ X) (hV : D ≤ V ⊆ᴮ Y) (hP : D ≤ P ⊆ᴮ X) (hQ : D ≤ Q ⊆ᴮ Y)
    (h₁ : D ≤ namedAgreesOff U P N) (h₂ : D ≤ namedAgreesOff V Q M) :
    D ≤ namedAgreesOff (bSet.prod U V) (bSet.prod P Q)
      (namedUnion₂ (bSet.prod N Y) (bSet.prod X M)) := by
  let K := namedUnion₂ (bSet.prod N Y) (bSet.prod X M)
  have direction {U V P Q : bSet B}
      (hU : D ≤ U ⊆ᴮ X) (hV : D ≤ V ⊆ᴮ Y)
      (h₁ : D ≤ namedAgreesOff U P N) (h₂ : D ≤ namedAgreesOff V Q M) (z : bSet B) :
      (D ⊓ (z ∈ᴮ K)ᶜ) ⊓ (z ∈ᴮ bSet.prod U V) ≤ z ∈ᴮ bSet.prod P Q := by
    let E := (D ⊓ (z ∈ᴮ K)ᶜ) ⊓ (z ∈ᴮ bSet.prod U V)
    obtain ⟨x,hx,y,hy,he⟩ := bSet.mem_prod_iff₂.mp (inf_le_right : E ≤ z ∈ᴮ bSet.prod U V)
    have hD : E ≤ D := inf_le_left.trans inf_le_left
    have hnotK : E ≤ (z ∈ᴮ K)ᶜ := inf_le_left.trans inf_le_right
    have hX := bSet.mem_of_mem_subset (hD.trans hU) hx
    have hY := bSet.mem_of_mem_subset (hD.trans hV) hy
    have hRefute {a : B} (h : E ⊓ a ≤ z ∈ᴮ K) : E ≤ aᶜ := by
      rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
      exact (le_inf h (inf_le_left.trans hnotK)).trans inf_compl_eq_bot.le
    have hN : E ≤ (x ∈ᴮ N)ᶜ := hRefute (by
      rw [namedUnion₂_mem]
      exact le_sup_of_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans he))
        bSet.bv_refl (bSet.prod_mem inf_le_right (inf_le_left.trans hY))))
    have hM : E ≤ (y ∈ᴮ M)ᶜ := hRefute (by
      rw [namedUnion₂_mem]
      exact le_sup_of_le_right (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans he))
        bSet.bv_refl (bSet.prod_mem (inf_le_left.trans hX) inf_le_right)))
    have hPx := (le_inf ((namedAgreesOff_at (hD.trans h₁) hN).trans biimp_mp) hx).trans bv_imp_elim
    have hQy := (le_inf ((namedAgreesOff_at (hD.trans h₂) hM).trans biimp_mp) hy).trans bv_imp_elim
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (bSet.prod_mem hPx hQy)
  apply le_iInf
  intro z
  rw [← deduction]
  apply le_inf <;> rw [← deduction]
  · exact direction hU hV h₁ h₂ z
  · exact direction hP hQ (namedAgreesOff_symm h₁) (namedAgreesOff_symm h₂) z

set_option maxHeartbeats 1700000 in
/-- The original product completion carries a rectangle of any two actual
completed marginal events, with the expected multiplication formula. -/
theorem namedCompletedProduct_rectangle {G D : B} {X Y σ τ g h b z m k : bSet B}
    (μ : NamedProbabilityCutReading G X σ g z) (ν : NamedProbabilityCutReading G Y τ h m)
    (ρ : NamedProbabilityCutReading G (bSet.prod X Y) (namedProductBorel X Y σ τ) b k)
    (hRect : NamedRectangleProductLaw G σ τ μ.mass ν.mass ρ.mass)
    (U V : bSet B) (hD : D ≤ G)
    (hU : D ≤ U ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass))
    (hV : D ≤ V ∈ᴮ namedCompletedFamily Y τ (namedBorelOuterNull Y τ ν.mass)) :
    (D ≤ bSet.prod U V ∈ᴮ namedCompletedFamily (bSet.prod X Y) (namedProductBorel X Y σ τ)
      (namedBorelOuterNull (bSet.prod X Y) (namedProductBorel X Y σ τ) ρ.mass)) ∧
    (D ≤ ρ.completion.reading.mass (bSet.prod U V) =ᴮ
      nonnegativeMulCut (μ.completion.reading.mass U) (ν.completion.reading.mass V)) := by
  let j := namedProductBorel X Y σ τ
  let W := bSet.prod U V
  let C := ρ.completion
  obtain ⟨A,N,hA,hN,hN₀,hUN⟩ := exists_namedCompletedBorel_rep μ hD hU
  obtain ⟨F,M,hF,hM,hM₀,hVM⟩ := exists_namedCompletedBorel_rep ν hD hV
  let K := namedUnion₂ (bSet.prod N Y) (bSet.prod X M)
  have hσ : D ≤ sigmaFamilyValue X σ := hD.trans μ.finite.sigma
  have hτ : D ≤ sigmaFamilyValue Y τ := hD.trans ν.finite.sigma
  have hX : D ≤ X ∈ᴮ σ := hD.trans (sigmaFamilyValue_ambient μ.finite.sigma)
  have hY : D ≤ Y ∈ᴮ τ := hD.trans (sigmaFamilyValue_ambient ν.finite.sigma)
  have hS : D ≤ bSet.prod A F ∈ᴮ j := namedProductBorel_rectangle_measurable hσ hτ hA hF
  have hL : D ≤ bSet.prod N Y ∈ᴮ j := namedProductBorel_rectangle_measurable hσ hτ hN hY
  have hR : D ≤ bSet.prod X M ∈ᴮ j := namedProductBorel_rectangle_measurable hσ hτ hX hM
  have hJ : D ≤ sigmaFamilyValue (bSet.prod X Y) j := hD.trans ρ.finite.sigma
  have hK : D ≤ K ∈ᴮ j := namedUnion₂_sigma hJ hL hR
  have hL₀ : D ≤ ρ.mass (bSet.prod N Y) =ᴮ checkedCut 0 := by
    refine bSet.bv_trans ((le_inf (le_inf hD hN) hY).trans (hRect N Y)) ?_
    have h := nonnegativeMulCut_congr_on hN₀ (hD.trans ν.one)
    exact bSet.bv_trans h (le_top.trans (by
      simpa only [zero_mul] using (nonnegativeMulCut_checked (B := B) 0 1 le_rfl zero_le_one)))
  have hR₀ : D ≤ ρ.mass (bSet.prod X M) =ᴮ checkedCut 0 := by
    refine bSet.bv_trans ((le_inf (le_inf hD hX) hM).trans (hRect X M)) ?_
    have h := nonnegativeMulCut_congr_on (hD.trans μ.one) hM₀
    exact bSet.bv_trans h (le_top.trans (by
      simpa only [mul_zero] using (nonnegativeMulCut_checked (B := B) 1 0 zero_le_one le_rfl)))
  have hK₀ : D ≤ ρ.mass K =ᴮ checkedCut 0 := namedBorelZero_union₂ ρ hD hL hR hL₀ hR₀
  have hUS : D ≤ U ⊆ᴮ X := sigmaEvent_subset (hD.trans μ.completion.reading.finite.sigma) hU
  have hVS : D ≤ V ⊆ᴮ Y := sigmaEvent_subset (hD.trans ν.completion.reading.finite.sigma) hV
  have hOff := namedRectangle_agreesOff hUS hVS (sigmaEvent_subset hσ hA) (sigmaEvent_subset hτ hF) hUN hVM
  have hW := namedCompletedBorel_enter ρ hD (bSet.prod_subset hUS hVS) hS hK hK₀ hOff
  have patch {T σ p n : bSet B} (x : NamedProbabilityCutReading G T σ p n) {U A N : bSet B}
      (hU : D ≤ U ∈ᴮ namedCompletedFamily T σ (namedBorelOuterNull T σ x.mass))
      (hA : D ≤ A ∈ᴮ σ) (hN : D ≤ N ∈ᴮ σ) (hz : D ≤ x.mass N =ᴮ checkedCut 0)
      (ho : D ≤ namedAgreesOff U A N) : D ≤ x.completion.reading.mass U =ᴮ x.mass A := by
    let L := x.completion
    have hs := hD.trans x.finite.sigma
    have h₀ := hD.trans (namedBorelOuterNull_empty x)
    exact bSet.bv_trans ((L.reading.finite.on hD).eq_of_agreesOff hU
      (namedCompletedFamily_contains hs hA h₀) (namedCompletedFamily_contains hs hN h₀)
      (bSet.bv_trans ((le_inf hD hN).trans (L.preserves_borel_mass N)) hz) ho)
      ((le_inf hD hA).trans (L.preserves_borel_mass A))
  refine ⟨hW,bSet.bv_trans (patch ρ hW hS hK hK₀ hOff) ?_⟩
  exact bSet.bv_trans ((le_inf (le_inf hD hA) hF).trans (hRect A F))
    (nonnegativeMulCut_congr_on (bSet.bv_symm (patch μ hU hA hN hN₀ hUN))
      (bSet.bv_symm (patch ν hV hF hM hM₀ hVM)))

set_option maxHeartbeats 1350000 in
/-- The product sigma algebra of the completed factors is contained in
the completion of the original Borel product. -/
theorem namedCompletedProduct_contains_product {G : B} {X Y σ τ g h b z m k : bSet B}
    (μ : NamedProbabilityCutReading G X σ g z) (ν : NamedProbabilityCutReading G Y τ h m)
    (ρ : NamedProbabilityCutReading G (bSet.prod X Y) (namedProductBorel X Y σ τ) b k)
    (hRect : NamedRectangleProductLaw G σ τ μ.mass ν.mass ρ.mass) :
    G ≤ namedProductBorel X Y (namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass))
        (namedCompletedFamily Y τ (namedBorelOuterNull Y τ ν.mass)) ⊆ᴮ
      namedCompletedFamily (bSet.prod X Y) (namedProductBorel X Y σ τ)
        (namedBorelOuterNull (bSet.prod X Y) (namedProductBorel X Y σ τ) ρ.mass) := by
  let S := namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)
  let T := namedCompletedFamily Y τ (namedBorelOuterNull Y τ ν.mass)
  let j := namedProductBorel X Y σ τ
  let C := namedCompletedFamily (bSet.prod X Y) j (namedBorelOuterNull (bSet.prod X Y) j ρ.mass)
  change G ≤ generatedBorelName _ (namedRectangleGenerators X Y S T) ⊆ᴮ C
  apply generatedBorelName_minimal _ ρ.completion.reading.finite.sigma
  apply namedEvent_subset_of_mem
  intro W
  rw [namedRectangleGenerators_mem,inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro A
  rw [inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro F
  let D := G ⊓ ((W ∈ᴮ bSet.bv_powerset (bSet.prod X Y)) ⊓
    (((A ∈ᴮ S) ⊓ (F ∈ᴮ T)) ⊓ (W =ᴮ bSet.prod A F)))
  change D ≤ W ∈ᴮ C
  have hA : D ≤ A ∈ᴮ S := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))
  have hF : D ≤ F ∈ᴮ T := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
  exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans (inf_le_right.trans inf_le_right))) bSet.bv_refl
    (namedCompletedProduct_rectangle μ ν ρ hRect A F inf_le_left hA hF).1

#print axioms namedCompletedProduct_rectangle
#print axioms namedCompletedProduct_contains_product

end A4CH
