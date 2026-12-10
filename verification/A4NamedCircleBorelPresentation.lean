import A4NamedCircleFunctionalTargets
import A4CHCountableBorelPresentationFormula
import A4CHNamedProbabilityContinuityFormula

/-! Countable, point-separating Borel presentations of the actual
marked-circle input and label spaces. -/

open Fol Lattice A4Borel A4CH A4RationalCovers
open LeanPapers.DirectSums.Risk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- Finite tags times the internal circle reals, common to both carriers. -/
def circleTaggedCarrier (I : Type) (k : ℕ) : Name I := bSet.prod (finiteTagCarrier I k) (circleParamSpace I)

def circleRationalSlice (I : Type) (q : ℚ) : Name I :=
  bSet.subset.mk (u := circleParamSpace I) (fun i => rationalNameTag q ∈ᴮ (circleParamSpace I).func i)

theorem circleRationalSlice_mem {I : Type} (q : ℚ) (p : Name I) :
    (p ∈ᴮ circleRationalSlice I q) = (p ∈ᴮ circleParamSpace I) ⊓ (rationalNameTag q ∈ᴮ p) :=
  comprehension_mem_value _ _ bSet.B_ext_mem_right p

def circleTaggedTest (I : Type) (k : ℕ) : ℕ ⊕ ℚ → Name I
  | .inl n => bSet.prod (namedRelativeInter (finiteTagCarrier I k) (finiteTagCarrier I k) {bSet.of_nat n})
      (circleParamSpace I)
  | .inr q => bSet.prod (finiteTagCarrier I k) (circleRationalSlice I q)

private theorem circleTaggedTest_subset {I : Type} {Γ : B I} (k : ℕ) (a : ℕ ⊕ ℚ) :
    Γ ≤ circleTaggedTest I k a ⊆ᴮ circleTaggedCarrier I k := by
  cases a with
  | inl n =>
    apply bSet.prod_subset _ bSet.subset_self
    apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeInter_mem]
    exact inf_le_right.trans inf_le_left
  | inr q => exact bSet.prod_subset bSet.subset_self bSet.subset.mk_subset

private def decodedCircleTest (n : ℕ) : ℕ ⊕ ℚ := (Encodable.decode n).getD (.inl 0)

private theorem decodedCircleTest_encode (a : ℕ ⊕ ℚ) :
    decodedCircleTest (Encodable.encode a) = a := by simp [decodedCircleTest,Encodable.encodek]

def circleTaggedEnumeration (I : Type) (k : ℕ) : Name I :=
  namedNaturalSequence (circleTaggedTest I k ∘ decodedCircleTest)

def circleTaggedGenerators (I : Type) (k : ℕ) : Name I :=
  bSet.image bSet.omega (bSet.bv_powerset (circleTaggedCarrier I k)) (circleTaggedEnumeration I k)

def circleTaggedBorel (I : Type) (k : ℕ) : Name I :=
  generatedBorelName (circleTaggedCarrier I k) (circleTaggedGenerators I k)

private theorem circleTaggedEnumeration_typed (I : Type) (k : ℕ) :
    (⊤ : B I) ≤ bSet.is_function bSet.omega (bSet.bv_powerset (circleTaggedCarrier I k))
      (circleTaggedEnumeration I k) := by
  let E := circleTaggedTest I k ∘ decodedCircleTest
  refine le_inf (namedNaturalSequence_typed E (fun i => bSet.bv_powerset_spec.mp (circleTaggedTest_subset k _))) ?_
  rw [bSet.subset_unfold]
  apply le_iInf
  intro i
  rw [← _root_.deduction]
  exact bSet.prod_mem (le_top.trans bSet.of_nat_mem_omega) (bSet.bv_powerset_spec.mp (circleTaggedTest_subset k _))

private theorem circleTaggedGenerator_test {I : Type} {Γ : B I} (k : ℕ) (a : ℕ ⊕ ℚ) :
    Γ ≤ circleTaggedTest I k a ∈ᴮ circleTaggedGenerators I k := by
  let n := Encodable.encode a
  have h : (⊤ : B I) ≤ bSet.pair (bSet.of_nat n) (circleTaggedTest I k a) ∈ᴮ circleTaggedEnumeration I k := by
    simpa only [circleTaggedEnumeration,Function.comp_apply,n,decodedCircleTest_encode] using
      (namedNaturalSequence_pair (circleTaggedTest I k ∘ decodedCircleTest) n)
  exact bSet.mem_image_iff.mpr ⟨bSet.bv_powerset_spec.mp (circleTaggedTest_subset k a),le_iSup_of_le (bSet.of_nat n)
    (le_inf (le_top.trans bSet.of_nat_mem_omega) (le_top.trans h))⟩

private theorem circleTaggedGenerator_range (I : Type) (k : ℕ) :
    (⊤ : B I) ≤ generatorRangeValue (circleTaggedGenerators I k) (circleTaggedEnumeration I k) := by
  apply le_iInf
  intro U
  refine le_inf (_root_.deduction.mp ?_) (_root_.deduction.mp ?_)
  · exact (bSet.mem_image_iff.mp inf_le_right).2
  · refine inf_le_right.trans (iSup_le fun n => ?_)
    exact bSet.mem_image_iff.mpr ⟨bSet.mem_right_of_prod_mem
      (bSet.mem_of_mem_subset ((circleTaggedEnumeration_typed I k).trans inf_le_right |>.trans' le_top) inf_le_right),
      le_iSup_of_le n le_rfl⟩

private theorem circleParam_subset_rational {I : Type} {Γ : B I} {p : Name I}
    (hp : Γ ≤ p ∈ᴮ circleParamSpace I) : Γ ≤ p ⊆ᴮ rationalNameCarrier I :=
  bSet.bv_powerset_spec.mpr (bSet.mem_of_mem_subset bSet.subset.mk_subset
    (bSet.mem_of_mem_subset bSet.subset.mk_subset hp))

private theorem circleParam_eq_of_rational_tests {I : Type} {Γ : B I} {p q : Name I}
    (hp : Γ ≤ p ∈ᴮ circleParamSpace I) (hq : Γ ≤ q ∈ᴮ circleParamSpace I)
    (h : ∀ a : ℚ, Γ ≤ biimp (rationalNameTag a ∈ᴮ p) (rationalNameTag a ∈ᴮ q)) :
    Γ ≤ p =ᴮ q := by
  have step {p q : Name I} (hp : Γ ≤ p ∈ᴮ circleParamSpace I)
      (h : ∀ a : ℚ, Γ ≤ (rationalNameTag a ∈ᴮ p) ⟹ (rationalNameTag a ∈ᴮ q)) : Γ ≤ p ⊆ᴮ q := by
    apply namedEvent_subset_of_mem
    intro z
    have hz : Γ ⊓ (z ∈ᴮ p) ≤ z ∈ᴮ rationalNameCarrier I :=
      bSet.mem_of_mem_subset (inf_le_left.trans (circleParam_subset_rational hp)) inf_le_right
    have hBand : (z ∈ᴮ rationalNameCarrier I) ≤ ⨆ a : ℚ, z =ᴮ rationalNameTag a := by
      change (z ∈ᴮ modelRationalNameCarrier (B I)) ≤ ⨆ a : ℚ, z =ᴮ modelRationalNameTag a
      rw [← modelRationalNameCarrier_exists (fun a => z =ᴮ a) bSet.B_ext_bv_eq_right]
      exact le_iSup_of_le z (le_inf le_rfl bSet.bv_refl)
    refine (le_inf le_rfl (hz.trans hBand)).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro a
    have hm := bSet.mem_congr inf_le_right bSet.bv_refl
      (inf_le_left.trans inf_le_right :
        (Γ ⊓ (z ∈ᴮ p)) ⊓ (z =ᴮ rationalNameTag a) ≤ _)
    exact bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl
      ((le_inf (inf_le_left.trans (inf_le_left.trans (h a))) hm).trans bv_imp_elim)
  exact bSet.subset_ext (step hp (fun a => (h a).trans biimp_mp)) (step hq (fun a => (h a).trans biimp_mpr))

private theorem circleTaggedTest_rational_iff {I : Type} {Γ : B I} (k : ℕ) (a : ℚ)
    (z t p : Name I) (hz : Γ ≤ z =ᴮ bSet.pair t p) (ht : Γ ≤ t ∈ᴮ finiteTagCarrier I k)
    (hp : Γ ≤ p ∈ᴮ circleParamSpace I) :
    Γ ⊓ (z ∈ᴮ circleTaggedTest I k (.inr a)) = Γ ⊓ (rationalNameTag a ∈ᴮ p) := by
  let V := circleTaggedTest I k (.inr a)
  apply le_antisymm
  · have h : Γ ⊓ (z ∈ᴮ V) ≤ p ∈ᴮ circleRationalSlice I a :=
      bSet.mem_right_of_prod_mem (bSet.mem_congr (inf_le_left.trans hz) bSet.bv_refl inf_le_right)
    exact le_inf inf_le_left (h.trans ((circleRationalSlice_mem a p).le.trans inf_le_right))
  · refine le_inf inf_le_left ?_
    exact bSet.mem_congr (bSet.bv_symm (inf_le_left.trans hz)) bSet.bv_refl (bSet.prod_mem
      (inf_le_left.trans ht) ((le_inf (inf_le_left.trans hp) inf_le_right).trans_eq (circleRationalSlice_mem a p).symm))

private theorem circleTaggedGenerators_separate (I : Type) (k : ℕ) :
    (⊤ : B I) ≤ separatesPointsValue (circleTaggedGenerators I k) (circleTaggedCarrier I k) := by
  apply le_iInf
  intro x
  rw [← _root_.deduction]
  apply le_iInf
  intro y
  rw [← _root_.deduction,← _root_.deduction]
  let H := ⨅ U : Name I, (U ∈ᴮ circleTaggedGenerators I k) ⟹ biimp (x ∈ᴮ U) (y ∈ᴮ U)
  let D := (((⊤ : B I) ⊓ (x ∈ᴮ circleTaggedCarrier I k)) ⊓ (y ∈ᴮ circleTaggedCarrier I k)) ⊓ H
  have hx : D ≤ x ∈ᴮ circleTaggedCarrier I k := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hy : D ≤ y ∈ᴮ circleTaggedCarrier I k := inf_le_left.trans inf_le_right
  obtain ⟨t,ht,p,hp,hx'⟩ := bSet.mem_prod_iff₂.mp hx
  obtain ⟨u,hu,q,hq,hy'⟩ := bSet.mem_prod_iff₂.mp hy
  have hAgree (a : ℕ ⊕ ℚ) : D ≤ biimp (x ∈ᴮ circleTaggedTest I k a) (y ∈ᴮ circleTaggedTest I k a) :=
    (le_inf (inf_le_right.trans (iInf_le _ _)) (circleTaggedGenerator_test k a)).trans bv_imp_elim
  have hTag : D ≤ t =ᴮ u := by
    rw [bSet.mem_unfold] at ht
    refine (le_inf le_rfl ht).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    let A := D ⊓ ((finiteTagCarrier I k).bval i ⊓ (t =ᴮ (finiteTagCarrier I k).func i))
    have hT : A ≤ t =ᴮ bSet.of_nat i.val := inf_le_right.trans inf_le_right
    let E := namedRelativeInter (finiteTagCarrier I k) (finiteTagCarrier I k) ({bSet.of_nat i.val} : Name I)
    let V := circleTaggedTest I k (.inl i.val)
    have hMem : A ≤ t ∈ᴮ E := by
      rw [namedRelativeInter_mem]
      exact le_inf (inf_le_left.trans ht) (le_inf (inf_le_left.trans ht)
        (bSet.mem_singleton_of_eq (bSet.bv_symm hT)))
    have hX : A ≤ x ∈ᴮ V := bSet.mem_congr (bSet.bv_symm (inf_le_left.trans hx')) bSet.bv_refl
      (bSet.prod_mem hMem (inf_le_left.trans hp))
    have hY : A ≤ y ∈ᴮ V := (le_inf (inf_le_left.trans ((hAgree (.inl i.val)).trans biimp_mp)) hX).trans bv_imp_elim
    have hU : A ≤ u ∈ᴮ E :=
      bSet.mem_left_of_prod_mem (bSet.mem_congr (inf_le_left.trans hy') bSet.bv_refl hY)
    rw [namedRelativeInter_mem] at hU
    exact bSet.bv_trans hT (bSet.bv_symm (bSet.eq_mem_singleton
      (hU.trans (inf_le_right.trans inf_le_right))))
  have hPoint : D ≤ p =ᴮ q := by
    apply circleParam_eq_of_rational_tests hp hq
    intro a
    let V := circleTaggedTest I k (.inr a)
    have hX := circleTaggedTest_rational_iff k a x t p hx' ht hp
    have hY := circleTaggedTest_rational_iff k a y u q hy' hu hq
    refine le_inf (_root_.deduction.mp ?_) (_root_.deduction.mp ?_)
    · have hX' : D ⊓ (rationalNameTag a ∈ᴮ p) ≤ x ∈ᴮ V := (hX.symm.le).trans inf_le_right
      exact ((le_inf inf_le_left ((le_inf (inf_le_left.trans ((hAgree (.inr a)).trans biimp_mp)) hX').trans
        bv_imp_elim)).trans_eq hY).trans inf_le_right
    · have hY' : D ⊓ (rationalNameTag a ∈ᴮ q) ≤ y ∈ᴮ V := (hY.symm.le).trans inf_le_right
      exact ((le_inf inf_le_left ((le_inf (inf_le_left.trans ((hAgree (.inr a)).trans biimp_mpr)) hY').trans
        bv_imp_elim)).trans_eq hX).trans inf_le_right
  exact bSet.bv_trans hx' (bSet.bv_trans (bSet.pair_congr hTag hPoint) (bSet.bv_symm hy'))

/-- The actual circle input and output spaces have an explicit
countable Borel presentation, in the legal experiment's syntax. -/
theorem circleTaggedBorel_presentation (I : Type) (k : ℕ) :
    (⊤ : B I) ≤ boolean_realize_bounded_formula (S := V (B I))
      (.cons (circleTaggedBorel I k) (.cons (circleTaggedCarrier I k)
        (.cons (circleTaggedGenerators I k) (.cons (circleTaggedEnumeration I k) .nil))))
      countableBorelPresentationFormula .nil := by
  rw [countableBorelPresentationFormula_realize]
  exact le_inf (le_inf (circleTaggedEnumeration_typed I k) (circleTaggedGenerator_range I k))
    (le_inf bSet.bv_refl (circleTaggedGenerators_separate I k))

theorem circleTaggedTest_borel {I : Type} {Γ : B I} (k : ℕ) (a : ℕ ⊕ ℚ) :
    Γ ≤ circleTaggedTest I k a ∈ᴮ circleTaggedBorel I k :=
  bSet.mem_of_mem_subset (generatedBorelName_contains bSet.image_subset) (circleTaggedGenerator_test k a)

#print axioms circleTaggedBorel_presentation

end A4MarkedCircle

