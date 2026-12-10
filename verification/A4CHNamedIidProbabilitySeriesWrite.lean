import A4CHNamedIidProbabilitySeriesLaw

/-! Actual iid laws supply internal witnesses to the same recursive
first-order specification. -/

open A4Borel A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def NamedIidProductSeries.encodeProbabilitySeries {G : B} {X σ graph nulls : bSet B}
    {μ : NamedProbabilityCutReading G X σ graph nulls} (P : NamedIidProductSeries μ) :
    NamedIidProbabilitySeriesNames B :=
  canonicalIidProbabilitySeriesNames (namedNaturalSequence (fun i => namedIidCarrier i X))
    (namedNaturalSequence (fun i => namedIidCylinderSigma i (namedIidCarrier i X) σ))
    (namedNaturalSequence P.graph) (namedNaturalSequence P.nulls) X σ graph

private theorem namedNatTotalGraphValue_of_sequence (G : B) (A : ℕ → bSet B) :
    G ≤ namedNatTotalGraphValue (namedNaturalSequence A) :=
  le_inf (le_top.trans (namedNaturalSequence_functional A))
    (le_iInf fun n => le_iSup_of_le (A n) (le_top.trans (namedNaturalSequence_pair A n)))

private theorem namedSequence_lookup_eq {D : B} (A : ℕ → bSet B) (n : ℕ) {i y : bSet B}
    (hi : D ≤ bSet.of_nat n =ᴮ i) (hy : D ≤ bSet.pair i y ∈ᴮ namedNaturalSequence A) :
    D ≤ A n =ᴮ y :=
  bSet.eq_of_is_func_of_eq (le_top.trans (namedNaturalSequence_functional A))
    hi (le_top.trans (namedNaturalSequence_pair A n)) hy

set_option maxHeartbeats 1500000 in
private theorem NamedIidProductSeries.checkedStepFormula {G : B} {X σ graph nulls : bSet B}
    {μ : NamedProbabilityCutReading G X σ graph nulls} (P : NamedIidProductSeries μ)
    (hμ : G ≤ bSet.is_func graph) (n : ℕ) :
    G ≤ boolean_realize_bounded_formula (S := V B)
      (namedProductProbabilityArguments X (namedIidCarrier n X) σ
        (namedIidCylinderSigma n (namedIidCarrier n X) σ)
        (namedIidCylinderSigma (n+1) (namedIidCarrier (n+1) X) σ)
        graph (P.graph n) (P.graph (n+1)) (namedProbabilityCutProductGraph B))
      namedProductProbabilityFormula .nil := by
  let Y := namedIidCarrier n X
  let τ := namedIidCylinderSigma n Y σ
  let Z := namedIidCarrier (n+1) X
  let ρ := namedIidCylinderSigma (n+1) Z σ
  let J := namedProductBorel X Y σ τ
  have he : G ≤ ρ =ᴮ J := namedIidCylinderSigma_succ_eq_product n μ.finite.sigma
  let law := namedProbabilityCutGraph_congr_sigma he (P.probability (n+1))
  obtain ⟨ν⟩ := law.exists_reading
  have hF := law.function.trans (inf_le_left.trans inf_le_left)
  have hT := (P.probability n).function.trans (inf_le_left.trans inf_le_left)
  have hRect : NamedRectangleProductLaw G σ τ μ.mass (P.reading n).mass ν.mass := by
    intro U W
    let D := (G ⊓ (U ∈ᴮ σ)) ⊓ (W ∈ᴮ τ)
    let R := bSet.prod U W
    have hD : D ≤ G := inf_le_left.trans inf_le_left
    have hJ : D ≤ R ∈ᴮ J := namedProductBorel_rectangle_measurable (hD.trans μ.finite.sigma)
      (hD.trans (P.reading n).finite.sigma) (inf_le_left.trans inf_le_right) inf_le_right
    have hρ : D ≤ R ∈ᴮ ρ := bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hD.trans he)) hJ
    have hm := bSet.eq_of_is_func_of_eq (hD.trans hF) bSet.bv_refl
      ((le_inf hD hJ).trans (ν.lookup R)) ((le_inf hD hρ).trans ((P.reading (n+1)).lookup R))
    exact bSet.bv_trans hm (P.rectangles n U W)
  rw [namedProductProbabilityFormula_realize]
  exact le_inf he ((namedRectangleMassValue_iff_law μ (P.reading n) ν hμ hT hF
    (namedProbabilityCutProductGraph_table G)).mpr hRect)

set_option maxHeartbeats 2600000 in
/-- A verified actual iid series gives four internal natural-indexed
functions realizing the literal recursive probability formula. -/
theorem NamedIidProductSeries.satisfies_probability_series_formula {G : B} {X σ graph nulls : bSet B}
    {μ : NamedProbabilityCutReading G X σ graph nulls}
    (P : NamedIidProductSeries μ) (hμ : G ≤ bSet.is_func graph) :
    G ≤ boolean_realize_bounded_formula (S := V B)
      P.encodeProbabilitySeries.arguments namedIidProbabilitySeriesFormula .nil := by
  rw [namedIidProbabilitySeriesFormula_realize]
  let d := P.encodeProbabilitySeries
  let C (n : ℕ) := namedIidCarrier n X
  let S (n : ℕ) := namedIidCylinderSigma n (C n) σ
  let Q := P.graph
  let N := P.nulls
  have hTot := le_inf (le_inf (namedNatTotalGraphValue_of_sequence G C) (namedNatTotalGraphValue_of_sequence G S))
    (le_inf (namedNatTotalGraphValue_of_sequence G Q) (namedNatTotalGraphValue_of_sequence G N))
  refine le_inf (le_inf hTot ?_) ?_
  · apply le_iInf
    intro n
    apply le_iInf
    intro Z
    apply le_iInf
    intro τ
    apply le_iInf
    intro g
    apply le_iInf
    intro K
    rw [← _root_.deduction]
    let D := G ⊓ (namedIidSeriesRowValue (bSet.of_nat n) Z τ g d.carriers d.families d.graphs ⊓
      (bSet.pair (bSet.of_nat n) K ∈ᴮ d.nulls))
    have hD : D ≤ G := inf_le_left
    have heZ : D ≤ C n =ᴮ Z := namedSequence_lookup_eq C n bSet.bv_refl
      (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
    have heτ : D ≤ S n =ᴮ τ := namedSequence_lookup_eq S n bSet.bv_refl
      (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    have heg : D ≤ Q n =ᴮ g := namedSequence_lookup_eq Q n bSet.bv_refl
      (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have heK : D ≤ N n =ᴮ K := namedSequence_lookup_eq N n bSet.bv_refl
      (inf_le_right.trans inf_le_right)
    let a := namedProbabilityLawArguments (C n) (S n) (Q n) d.reals d.zero d.one (N n) d.add
    let b := namedProbabilityLawArguments Z τ g d.reals d.zero d.one K d.add
    have ha : D ≤ boolean_realize_bounded_formula (S := V B) a namedProbabilityLawFormula .nil :=
      hD.trans (namedProbabilityCutGraph_iff_canonicalLawFormula.mp (P.probability n))
    have hArgs : D ≤ ⨅ i : Fin 8, (V B).eq (a.nth' i) (b.nth' i) := by
      apply le_iInf
      intro i
      fin_cases i <;> first | exact heZ | exact heτ | exact heg | exact heK | exact bSet.bv_refl
    have h0 : D ≤ ((bSet.of_nat n : bSet B) =ᴮ bSet.of_nat 0 ⟹ (τ =ᴮ bSet.bv_powerset Z)) := by
      rw [← _root_.deduction]
      by_cases hn : n = 0
      · subst n
        have hz : G ≤ S 0 =ᴮ bSet.bv_powerset (C 0) :=
          namedSingleton_sigma_eq_powerset (P.probability 0).sigma
        exact bSet.bv_trans (bSet.bv_symm (inf_le_left.trans heτ))
          (bSet.bv_trans (inf_le_left.trans (hD.trans hz)) (bSet.bv_powerset_congr (inf_le_left.trans heZ)))
      · rw [bSet.of_nat_inj' hn,inf_bot_eq]
        exact bot_le
    exact le_inf (le_inf (bSet.bv_symm heZ) h0)
      ((le_inf hArgs ha).trans (boolean_realize_bounded_formula_congr
        (inferInstance : Nonempty (V B)) a b namedProbabilityLawFormula .nil))
  · apply le_iInf
    intro n
    apply le_iInf
    intro m
    apply le_iInf
    intro Z
    apply le_iInf
    intro τ
    apply le_iInf
    intro g
    apply le_iInf
    intro W
    apply le_iInf
    intro ρ
    apply le_iInf
    intro h
    rw [← _root_.deduction]
    let D := G ⊓ (((m =ᴮ bSet.of_nat (n+1)) ⊓ namedIidSeriesRowValue (bSet.of_nat n) Z τ g d.carriers d.families d.graphs)
      ⊓ namedIidSeriesRowValue m W ρ h d.carriers d.families d.graphs)
    have hD : D ≤ G := inf_le_left
    have hm : D ≤ bSet.of_nat (n+1) =ᴮ m :=
      bSet.bv_symm (inf_le_right.trans (inf_le_left.trans inf_le_left))
    have hPrev : D ≤ namedIidSeriesRowValue (bSet.of_nat n) Z τ g d.carriers d.families d.graphs :=
      inf_le_right.trans (inf_le_left.trans inf_le_right)
    have hNext : D ≤ namedIidSeriesRowValue m W ρ h d.carriers d.families d.graphs :=
      inf_le_right.trans inf_le_right
    have heZ : D ≤ C n =ᴮ Z := namedSequence_lookup_eq C n bSet.bv_refl
      (hPrev.trans (inf_le_left.trans inf_le_left))
    have heτ : D ≤ S n =ᴮ τ := namedSequence_lookup_eq S n bSet.bv_refl
      (hPrev.trans (inf_le_left.trans inf_le_right))
    have heg : D ≤ Q n =ᴮ g := namedSequence_lookup_eq Q n bSet.bv_refl (hPrev.trans inf_le_right)
    have heW : D ≤ C (n+1) =ᴮ W := namedSequence_lookup_eq C (n+1) hm
      (hNext.trans (inf_le_left.trans inf_le_left))
    have heρ : D ≤ S (n+1) =ᴮ ρ := namedSequence_lookup_eq S (n+1) hm
      (hNext.trans (inf_le_left.trans inf_le_right))
    have heh : D ≤ Q (n+1) =ᴮ h := namedSequence_lookup_eq Q (n+1) hm (hNext.trans inf_le_right)
    let a := namedProductProbabilityArguments X (C n) σ (S n) (S (n+1)) graph (Q n) (Q (n+1)) d.mul
    let b := namedProductProbabilityArguments X Z σ τ ρ graph g h d.mul
    have ha : D ≤ boolean_realize_bounded_formula (S := V B) a namedProductProbabilityFormula .nil :=
      hD.trans (P.checkedStepFormula hμ n)
    have hArgs : D ≤ ⨅ i : Fin 9, (V B).eq (a.nth' i) (b.nth' i) := by
      apply le_iInf
      intro i
      fin_cases i <;> first | exact heZ | exact heτ | exact heg | exact heρ | exact heh | exact bSet.bv_refl
    exact le_inf (bSet.bv_trans (bSet.bv_symm heW) (bSet.prod_congr bSet.bv_refl heZ))
      ((le_inf hArgs ha).trans (boolean_realize_bounded_formula_congr
        (inferInstance : Nonempty (V B)) a b namedProductProbabilityFormula .nil))

#print axioms NamedIidProductSeries.satisfies_probability_series_formula
end A4CH
