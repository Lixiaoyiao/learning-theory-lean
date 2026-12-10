import A4NamedCircleRiskData

/-! Negating a strict lower-cut formula produces an actual admissible rule
with all positive-mesh excess-risk witnesses excluded at the chosen rational. -/

open Fol Lattice A4SectionRisk A4GridNaturalGraphs
open LeanPapers.DirectSums.Risk
open scoped Flypitch bSet

noncomputable section

namespace A4SectionRisk
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem modelAdmissible_ext (d : ModelRiskCutNames B) : bSet.B_ext d.admissible := by
  let args := DVec.cons d.obsGraph (DVec.cons d.labelGraph (DVec.cons d.obsCarrier (DVec.cons d.labelCarrier
    (DVec.cons d.targets (DVec.cons d.training (DVec.cons d.testing (DVec.cons d.trainNull
    (DVec.cons d.testComplete (DVec.cons d.trainComplete (DVec.cons d.testMeasure
    (DVec.cons d.rationals (DVec.cons d.reals (DVec.cons d.realRatLess DVec.nil)))))))))))))
  have h (rule : bSet B) : d.admissible rule =
      boolean_realize_bounded_formula (S := V B) (DVec.cons rule args) admissibleRuleFormula DVec.nil :=
    (admissibleRuleFormula_realize rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier d.targets
      d.training d.testing d.trainNull d.testComplete d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess).symm
  intro r s
  rw [h r,h s]
  exact B_ext_left_realize_bounded_formula admissibleRuleFormula args r s

private theorem modelBelow_rule_ext (d : ModelRiskCutNames B) (t m q : bSet B) :
    bSet.B_ext (fun r => d.below r t m q) := by
  let args := DVec.cons d.obsGraph (DVec.cons d.labelGraph (DVec.cons d.obsCarrier (DVec.cons d.labelCarrier
    (DVec.cons t (DVec.cons d.training (DVec.cons d.testing (DVec.cons d.testMeasure
    (DVec.cons d.reals (DVec.cons d.floor (DVec.cons m (DVec.cons d.trainMeasure
    (DVec.cons d.natOrder (DVec.cons d.succ (DVec.cons d.addWeight (DVec.cons d.natZero
    (DVec.cons d.realZero (DVec.cons d.gridLess (DVec.cons q DVec.nil))))))))))))))))))
  have h (r : bSet B) : d.below r t m q =
      boolean_realize_bounded_formula (S := V B) (DVec.cons r args) gridBelowFormula DVec.nil :=
    (gridBelowFormula_realize r d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor m d.trainMeasure d.natOrder d.succ d.addWeight d.natZero d.realZero d.gridLess q).symm
  intro r s
  change (r =ᴮ s) ⊓ d.below r t m q ≤ d.below s t m q
  rw [h r,h s]
  exact B_ext_left_realize_bounded_formula gridBelowFormula args r s

/-- The witness predicate used in the lower cut, with a fixed threshold
and no quantification over rules. -/
private def lowerWitness (d : ModelRiskCutNames B) (q r : bSet B) : B :=
  ⨆ t : bSet B, (t ∈ᴮ d.targets) ⊓ ⨆ m : bSet B,
    (m ∈ᴮ bSet.omega) ⊓ (((m =ᴮ d.natZero)ᶜ) ⊓ d.below r t m q)

private theorem lowerWitness_ext (d : ModelRiskCutNames B) (q : bSet B) :
    bSet.B_ext (lowerWitness d q) :=
  bSet.B_ext_iSup (h := fun t => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun m => bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_inf bSet.B_ext_const (modelBelow_rule_ext d t m q)))))

/-- The negated lower cut yields one internal admissible rule on the
original Boolean condition, rather than a different rule per target. -/
theorem exists_admissible_noGrid_of_not_lower {Γ : B} (d : ModelRiskCutNames B) {l q : bSet B}
    (hQ : Γ ≤ q ∈ᴮ d.rationals) (hLt : Γ ≤ bSet.pair l q ∈ᴮ d.ratLess)
    (hNeg : Γ ≤ (riskLowerValue d l)ᶜ) :
    ∃ rule : bSet B, Γ ≤ d.admissible rule ∧
      ∀ t m : bSet B, ((Γ ⊓ (t ∈ᴮ d.targets)) ⊓
          ((m ∈ᴮ bSet.omega) ⊓ ((m =ᴮ d.natZero)ᶜ))) ≤ (d.below rule t m q)ᶜ := by
  let W := lowerWitness d q
  let all := ⨅ r : bSet B, d.admissible r ⟹ W r
  have hAll : Γ ≤ allᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hPos : Γ ⊓ all ≤ riskLowerValue d l :=
      le_iSup_of_le q (le_inf (inf_le_left.trans hQ) (le_inf (inf_le_left.trans hLt) inf_le_right))
    exact (le_inf hPos (inf_le_left.trans hNeg)).trans_eq inf_compl_eq_bot
  have hExists : Γ ≤ ⨆ r : bSet B, d.admissible r ⊓ (W r)ᶜ := by
    simpa only [all,compl_iInf,neg_imp] using hAll
  obtain ⟨rule,hr⟩ := bSet.exists_convert hExists
    (bSet.B_ext_inf (modelAdmissible_ext d) (bSet.B_ext_neg (h := lowerWitness_ext d q)))
  refine ⟨rule,hr.trans inf_le_left,fun t m => ?_⟩
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  let Δ := ((Γ ⊓ (t ∈ᴮ d.targets)) ⊓
    ((m ∈ᴮ bSet.omega) ⊓ ((m =ᴮ d.natZero)ᶜ))) ⊓ d.below rule t m q
  have hW : Δ ≤ W rule := le_iSup_of_le t (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
    (le_iSup_of_le m (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
      (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right))))
  exact (le_inf hW (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (hr.trans inf_le_right))))).trans_eq
    inf_compl_eq_bot

#print axioms exists_admissible_noGrid_of_not_lower
end A4SectionRisk

namespace A4MarkedCircle
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem markedCircle_admissible_noGrid_of_not_lower {I : Type} {Γ : B I}
    (T : Name I) (n : ℕ) {l q : ℚ} (hlq : l < q)
    (hNeg : Γ ≤ (riskLowerValue (markedCircleRiskNames T n) (rationalNameTag l))ᶜ) :
    let d := markedCircleRiskNames T n
    ∃ rule : Name I, Γ ≤ d.admissible rule ∧
      ∀ (t : Name I) (m : ℕ), 0 < m →
        Γ ⊓ (t ∈ᴮ d.targets) ≤ (d.below rule t (bSet.of_nat m) (rationalNameTag q))ᶜ := by
  let d := markedCircleRiskNames T n
  have hQ : Γ ≤ (rationalNameTag q : Name I) ∈ᴮ d.rationals :=
    le_top.trans (bSet.mem_mk' (rationalNameCarrier I) q)
  have hLt : Γ ≤ bSet.pair (rationalNameTag l) (rationalNameTag q) ∈ᴮ d.ratLess := by
    change Γ ≤ bSet.pair (rationalNameTag l) (rationalNameTag q) ∈ᴮ ratLessGraph I
    rw [ratLessGraph_mem,if_pos hlq]
    exact le_top
  obtain ⟨rule,hr,hMesh⟩ := exists_admissible_noGrid_of_not_lower d hQ hLt hNeg
  refine ⟨rule,hr,fun t m hm => ?_⟩
  have hP : (⊤ : B I) ≤ ((bSet.of_nat m : Name I) =ᴮ d.natZero)ᶜ := by
    change ⊤ ≤ ((bSet.of_nat m : Name I) =ᴮ bSet.of_nat 0)ᶜ
    rw [bSet.of_nat_inj' (Nat.ne_of_gt hm),compl_bot]
  exact (le_inf le_rfl (le_inf bSet.of_nat_mem_omega (le_top.trans hP))).trans (hMesh t (bSet.of_nat m))

#print axioms markedCircle_admissible_noGrid_of_not_lower
end A4MarkedCircle


