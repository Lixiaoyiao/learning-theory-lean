import A4CHNamedCanonicalSectionIntegral
import A4CHNamedFiniteRectangleIntegral
import A4CHNamedRectangleAlgebra
import A4CHNamedProductMonotoneIntegral
import A4CHNamedProductComplementIntegral

/-! Fubini for every event of the actual named product Borel sigma
algebra, from the genuine rectangle probability identity. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {G : B} {S X σ τ tg tn xg xn jg jn : bSet B}

private abbrev prodBorel (S X σ τ : bSet B) :=
  generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ)

variable (train : NamedProbabilityCutReading G S σ tg tn)
variable (test : NamedProbabilityCutReading G X τ xg xn)
variable (joint : NamedProbabilityCutReading G (bSet.prod S X) (prodBorel S X σ τ) jg jn)

private def sectionIntegralEquation (H : bSet B) : B :=
  G ⊓ (namedCanonicalSectionIntegral (S := S) test train.mass H =ᴮ joint.mass H)

private theorem sectionIntegralEquation_ext : bSet.B_ext (sectionIntegralEquation train test joint) := by
  intro H K
  let D := (H =ᴮ K) ⊓ sectionIntegralEquation train test joint H
  have hG : D ≤ G := inf_le_right.trans inf_le_left
  have hi := namedCanonicalSectionIntegral_congr (S := S) train.finite test hG (show D ≤ H =ᴮ K from inf_le_left)
  have hj := (le_inf hG (show D ≤ H =ᴮ K from inf_le_left)).trans (joint.finite.congr _ _)
  exact le_inf hG (bSet.bv_trans (bSet.bv_symm hi) (bSet.bv_trans (inf_le_right.trans inf_le_right) hj))

private def namedFubiniClass : bSet B :=
  bSet.subset.mk (u := namedProductSectionScoreFamily (S := S) test σ)
    (fun i => sectionIntegralEquation train test joint ((namedProductSectionScoreFamily (S := S) test σ).func i))

private theorem namedFubiniClass_mem (H : bSet B) :
    (H ∈ᴮ namedFubiniClass train test joint) =
      (H ∈ᴮ namedProductSectionScoreFamily (S := S) test σ) ⊓ sectionIntegralEquation train test joint H :=
  comprehension_mem_value _ _ (sectionIntegralEquation_ext train test joint) H

private theorem namedFubiniClass_enter {D : B} (hDG : D ≤ G) {H : bSet B}
    (hH : D ≤ H ∈ᴮ prodBorel S X σ τ) (f : NamedUnitTrainingScore D S σ)
    (hVal : ∀ s, D ⊓ (s ∈ᴮ S) ≤ f.value s =ᴮ test.mass (namedRelationSection X H s))
    (hI : D ≤ f.namedIntegral train.mass =ᴮ joint.mass H) :
    D ≤ H ∈ᴮ namedFubiniClass train test joint := by
  rw [namedFubiniClass_mem]
  exact le_inf (namedProductSectionScoreFamily_enter test hDG (hDG.trans train.finite.sigma) hH f hVal)
    (le_inf hDG (bSet.bv_trans (namedCanonicalSectionIntegral_eq_of_score train.finite test hDG f hVal) hI))

private theorem namedFubiniClass_read {D : B} (hDG : D ≤ G) {H : bSet B}
    (hH : D ≤ H ∈ᴮ namedFubiniClass train test joint) :
    ∃ f : NamedUnitTrainingScore D S σ,
      (D ≤ H ∈ᴮ prodBorel S X σ τ) ∧
      (∀ s, D ⊓ (s ∈ᴮ S) ≤ namedRelationSection X H s ∈ᴮ τ) ∧
      (∀ s, f.value s = test.mass (namedRelationSection X H s)) ∧
      (∀ s, D ⊓ (s ∈ᴮ S) ≤ bSet.pair (namedRelationSection X H s) (f.value s) ∈ᴮ xg) ∧
      D ≤ f.namedIntegral train.mass =ᴮ joint.mass H := by
  have hF := (hH.trans_eq (namedFubiniClass_mem train test joint H)).trans inf_le_left
  have hI := (hH.trans_eq (namedFubiniClass_mem train test joint H)).trans (inf_le_right.trans inf_le_right)
  have hB : D ≤ H ∈ᴮ prodBorel S X σ τ :=
    (hF.trans_eq (namedProductSectionScoreFamily_mem test σ H)).trans inf_le_left
  let f := namedProductSectionScore test hDG (hDG.trans train.finite.sigma) hF
  have hSec (s : bSet B) : D ⊓ (s ∈ᴮ S) ≤ namedRelationSection X H s ∈ᴮ τ :=
    namedProductBorel_testSection_measurable (inf_le_left.trans (hDG.trans train.finite.sigma))
      (inf_le_left.trans (hDG.trans test.finite.sigma)) (inf_le_left.trans hB) inf_le_right
  have hInt := namedCanonicalSectionIntegral_eq_of_score train.finite test hDG f
    (fun s => bSet.bv_refl : ∀ s, D ⊓ (s ∈ᴮ S) ≤ f.value s =ᴮ test.mass (namedRelationSection X H s))
  exact ⟨f,hB,hSec,fun _ => rfl,namedProductSectionScore_lookup test hDG (hDG.trans train.finite.sigma) hF,
    bSet.bv_trans (bSet.bv_symm hInt) hI⟩

set_option maxHeartbeats 2000000 in
/-- Every genuine named product Borel event has a measurable section
probability, and its section integral is its actual named joint mass. -/
theorem namedProductBorel_section_integral
    (hRect : NamedRectangleProductLaw G σ τ train.mass test.mass joint.mass)
    (hTest : G ≤ bSet.is_func xg) (H : bSet B) (hH : G ≤ H ∈ᴮ prodBorel S X σ τ) :
    ∃ f : NamedUnitTrainingScore G S σ,
      (∀ s, G ⊓ (s ∈ᴮ S) ≤ namedRelationSection X H s ∈ᴮ τ) ∧
      (∀ s, f.value s = test.mass (namedRelationSection X H s)) ∧
      (∀ s, G ⊓ (s ∈ᴮ S) ≤ bSet.pair (namedRelationSection X H s) (f.value s) ∈ᴮ xg) ∧
      G ≤ f.namedIntegral train.mass =ᴮ joint.mass H := by
  let M := namedFubiniClass train test joint
  have hM : G ≤ M ⊆ᴮ bSet.bv_powerset (bSet.prod S X) := by
    apply namedEvent_subset_of_mem
    intro U
    have hF := (inf_le_right.trans_eq (namedFubiniClass_mem train test joint U) (a := G ⊓ (U ∈ᴮ M))).trans inf_le_left
    have hB := (hF.trans_eq (namedProductSectionScoreFamily_mem test σ U)).trans inf_le_left
    exact bSet.mem_of_mem_subset (inf_le_left.trans (joint.finite.sigma.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))) hB
  have hComp : G ≤ namedMonotoneComplementValue (bSet.prod S X) M := by
    apply le_iInf
    intro U
    rw [← deduction]
    let D := G ⊓ (U ∈ᴮ M)
    have hDG : D ≤ G := inf_le_left
    obtain ⟨f,hU,hSec,hVal,_,hEq⟩ := namedFubiniClass_read train test joint hDG (show D ≤ U ∈ᴮ M from inf_le_right)
    obtain ⟨g,hV,_,hNew,hInt⟩ := NamedProbabilityCutReading.section_integral_from_complement (train.on hDG) (test.on hDG) (joint.on hDG)
      hU f hSec (fun s => by rw [hVal s]; exact bSet.bv_refl) hEq
    exact namedFubiniClass_enter train test joint hDG hV g (fun s => by rw [hNew s]; exact bSet.bv_refl) hInt
  have hInc : G ≤ namedIncreasingClosureValue M := by
    apply le_iInf
    intro E
    rw [← deduction]
    let D := G ⊓ ((⨅ n, E n ∈ᴮ M) ⊓ namedIncreasingValue E)
    have hDG : D ≤ G := inf_le_left
    have hStep (n : ℕ) : D ≤ E n ⊆ᴮ E (n+1) := inf_le_right.trans (inf_le_right.trans (iInf_le _ n))
    have hMono (i j : ℕ) (hij : i ≤ j) : D ≤ E i ⊆ᴮ E j := by
      induction hij with
      | refl => exact bSet.subset_self
      | @step n _ ih => exact bSet.subset_trans' ih (hStep n)
    have hRead (n : ℕ) := namedFubiniClass_read train test joint hDG
      (inf_le_right.trans (inf_le_left.trans (iInf_le (fun n => E n ∈ᴮ M) n)))
    choose f hf using hRead
    obtain ⟨hu,_,hv,he⟩ := (train.on hDG).section_integral_from_below (test.on hDG) (joint.on hDG) E
      (fun n => (hf n).1) hMono (fun n => (hf n).2.1) f
      (fun n s => by rw [(hf n).2.2.1 s]; exact bSet.bv_refl)
      (fun n => (hf n).2.2.2.2)
    exact namedFubiniClass_enter train test joint hDG hu _ hv he
  have hFinite (D : B) (n : ℕ) (A C : Fin n → bSet B) (hDG : D ≤ G)
      (hA : ∀ i, D ≤ A i ∈ᴮ σ) (hC : ∀ i, D ≤ C i ∈ᴮ τ) : D ≤ namedRectUnion A C ∈ᴮ M := by
    have hScore := namedFiniteRectUnion_score_family (test.on hDG) ((train.on hDG).finite.sigma) A C hA hC bSet.bv_refl
    have hB : D ≤ namedRectUnion A C ∈ᴮ prodBorel S X σ τ :=
      (hScore.trans_eq (namedProductSectionScoreFamily_mem (test.on hDG) σ _)).trans inf_le_left
    obtain ⟨f,hVal,hEq⟩ := namedFiniteRectUnion_section_integral
      (train.on hDG) (test.on hDG) (joint.on hDG)
      (fun U V => (inf_le_inf_right _ (inf_le_inf_right _ hDG)).trans (hRect U V))
      A C hA hC bSet.bv_refl (hDG.trans hTest)
    exact namedFubiniClass_enter train test joint hDG hB f (fun s => by rw [hVal s]; exact bSet.bv_refl) hEq
  have hClass := namedProductBorel_subset_of_monotone_rectangles train.finite.sigma test.finite.sigma hM hComp hInc hFinite
  obtain ⟨f,_,hSec,hVal,hLook,hEq⟩ := namedFubiniClass_read train test joint le_rfl (bSet.mem_of_mem_subset hClass hH)
  exact ⟨f,hSec,hVal,hLook,hEq⟩

#print axioms namedProductBorel_section_integral

end A4CH
