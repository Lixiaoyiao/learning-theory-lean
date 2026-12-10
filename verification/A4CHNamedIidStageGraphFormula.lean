import A4CHNamedIidProbabilitySeriesWrite

/-! Read the carrier, sigma algebra and Borel probability graph at a
single stage of an actual first-order iid probability series. -/

open A4Borel A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i
private def look {n : ℕ} (g x y : T n) : F n := mem' (pair' x y) g

/-- Arguments are stage carrier, stage sigma algebra, stage probability,
stage index, base carrier, base sigma algebra, base probability, and
the real, zero, unit, addition and multiplication names. -/
def namedIidStageGraphFormula : F 12 :=
  bd_ex (bd_ex (bd_ex (bd_ex (bd_and
    (PaperFormula.instantiate namedIidProbabilitySeriesFormula
      (.cons (v 3) (.cons (v 2) (.cons (v 1) (.cons (v 0) (.cons (v 8) (.cons (v 9)
        (.cons (v 10) (.cons (v 15) (.cons (v 11) (.cons (v 12) (.cons (v 13) (.cons (v 14) .nil)))))))))))))
    (bd_and (bd_and (look (v 3) (v 7) (v 4)) (look (v 2) (v 7) (v 5))) (look (v 1) (v 7) (v 6)))))))

def namedIidStageGraphArguments (Z τ h n X σ g : bSet B) : DVec (bSet B) 12 :=
  .cons Z (.cons τ (.cons h (.cons n (.cons X (.cons σ (.cons g (.cons (roundedCutCarrier B)
    (.cons (checkedCut 0) (.cons (checkedCut 1)
      (.cons (namedProbabilityCutAdditionGraph B) (.cons (namedProbabilityCutProductGraph B) .nil)))))))))))

def namedIidStageGraphValue (Z τ h n X σ g : bSet B) : B :=
  ⨆ C : bSet B, ⨆ F : bSet B, ⨆ M : bSet B, ⨆ N : bSet B,
    boolean_realize_bounded_formula (S := V B) (canonicalIidProbabilitySeriesNames C F M N X σ g).arguments
      namedIidProbabilitySeriesFormula .nil ⊓ namedIidSeriesRowValue n Z τ h C F M

theorem namedIidStageGraphFormula_realize (Z τ h n X σ g : bSet B) :
    boolean_realize_bounded_formula (S := V B) (namedIidStageGraphArguments Z τ h n X σ g)
      namedIidStageGraphFormula .nil = namedIidStageGraphValue Z τ h n X σ g := by
  simp only [namedIidStageGraphFormula,namedIidStageGraphArguments,namedIidStageGraphValue,
    namedIidSeriesRowValue,canonicalIidProbabilitySeriesNames,NamedIidProbabilitySeriesNames.arguments,look,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_exists]
  rfl

theorem namedProbabilityCutGraph_restrict_condition {G D : B} {X σ g N : bSet B}
    (P : NamedProbabilityCutGraph G X σ g N) (h : D ≤ G) : NamedProbabilityCutGraph D X σ g N :=
  ⟨h.trans P.sigma,h.trans P.function,h.trans P.ambient,h.trans P.zero,h.trans P.one,
    fun U m => (inf_le_inf_right _ h).trans (P.bounds U m),
    fun E U W p q r hE => P.disjointAdd E U W p q r (hE.trans h),
    fun E U r p hE => P.countableAdd E U r p (hE.trans h),
    fun U m => (inf_le_inf_right _ h).trans (P.null_iff U m)⟩

def NamedIidProductSeries.restrictCondition {G D : B} {X σ g N : bSet B}
    {μ : NamedProbabilityCutReading G X σ g N} (P : NamedIidProductSeries μ) (h : D ≤ G) :
    NamedIidProductSeries (μ.on h) :=
  ⟨P.graph,P.nulls,fun n => (P.reading n).on h,
    fun n => namedProbabilityCutGraph_restrict_condition (P.probability n) h,
    fun n U W => (inf_le_inf_right _ (inf_le_inf_right _ h)).trans (P.rectangles n U W)⟩

set_option maxHeartbeats 2200000 in
/-- On any Boolean condition, a checked iid stage with the given
marginal is exactly the corresponding row of the chosen actual series. -/
theorem namedIidStageGraphFormula_iff_reference_checked {G D : B} {X σ g N : bSet B}
    {μ : NamedProbabilityCutReading G X σ g N} (P : NamedIidProductSeries μ)
    (hμ : G ≤ bSet.is_func g) (hDG : D ≤ G) (n : ℕ) (Z τ h : bSet B) :
    (D ≤ boolean_realize_bounded_formula (S := V B)
      (namedIidStageGraphArguments Z τ h (bSet.of_nat n) X σ g) namedIidStageGraphFormula .nil) ↔
      D ≤ (Z =ᴮ namedIidCarrier n X) ⊓
        ((τ =ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ) ⊓ (h =ᴮ P.graph n)) := by
  rw [namedIidStageGraphFormula_realize]
  constructor
  · intro hf
    refine (le_inf le_rfl hf).trans ?_
    simp only [namedIidStageGraphValue,inf_iSup_eq']
    apply iSup_le
    intro C
    apply iSup_le
    intro F
    apply iSup_le
    intro M
    apply iSup_le
    intro Ns
    let d := canonicalIidProbabilitySeriesNames C F M Ns X σ g
    let A := boolean_realize_bounded_formula (S := V B) d.arguments namedIidProbabilitySeriesFormula .nil
    let E := D ⊓ (A ⊓ namedIidSeriesRowValue (bSet.of_nat n) Z τ h C F M)
    have hE : E ≤ G := inf_le_left.trans hDG
    have hA : E ≤ A := inf_le_right.trans inf_le_left
    obtain ⟨Q⟩ := exists_namedIidProbabilitySeriesRows_of_formula d hA
    let T := Q.toIidProductSeries (μ.on hE)
    let T' := P.restrictCondition hE
    have hTop := (hA.trans_eq (namedIidProbabilitySeriesFormula_realize d)).trans (inf_le_left.trans inf_le_left)
    have hC : E ≤ bSet.is_func C := hTop.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
    have hF : E ≤ bSet.is_func F := hTop.trans (inf_le_left.trans (inf_le_right.trans inf_le_left))
    have hRow : E ≤ namedIidSeriesRowValue (bSet.of_nat n) Z τ h C F M := inf_le_right.trans inf_le_right
    have hZ : E ≤ Z =ᴮ Q.carrier n := bSet.eq_of_is_func_of_eq hC bSet.bv_refl
      (hRow.trans (inf_le_left.trans inf_le_left)) (Q.carrier_row n)
    have hτ : E ≤ τ =ᴮ Q.borel n := bSet.eq_of_is_func_of_eq hF bSet.bv_refl
      (hRow.trans (inf_le_left.trans inf_le_right)) (Q.borel_row n)
    have hg : E ≤ h =ᴮ Q.graph n := bSet.eq_of_is_func_of_eq Q.graphFunction bSet.bv_refl
      (hRow.trans inf_le_right) (Q.graph_row n)
    exact le_inf (bSet.bv_trans hZ (Q.carrier_eq n))
      (le_inf (bSet.bv_trans hτ (Q.borel_eq (hE.trans μ.finite.sigma) n))
        (bSet.bv_trans hg (T.graph_eq T' n)))
  · intro he
    let d := P.encodeProbabilitySeries
    have hA : D ≤ boolean_realize_bounded_formula (S := V B) d.arguments namedIidProbabilitySeriesFormula .nil :=
      hDG.trans (P.satisfies_probability_series_formula hμ)
    change D ≤ ⨆ C : bSet B, ⨆ F : bSet B, ⨆ M : bSet B, ⨆ N : bSet B,
      boolean_realize_bounded_formula (S := V B) (canonicalIidProbabilitySeriesNames C F M N X σ g).arguments
        namedIidProbabilitySeriesFormula .nil ⊓ namedIidSeriesRowValue (bSet.of_nat n) Z τ h C F M
    apply le_iSup_of_le d.carriers
    apply le_iSup_of_le d.families
    apply le_iSup_of_le d.graphs
    apply le_iSup_of_le d.nulls
    exact le_inf hA (le_inf (le_inf
      (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm (he.trans inf_le_left))) bSet.bv_refl
        (le_top.trans (namedNaturalSequence_pair (fun n => namedIidCarrier n X) n)))
      (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm (he.trans (inf_le_right.trans inf_le_left)))) bSet.bv_refl
        (le_top.trans (namedNaturalSequence_pair (fun n => namedIidCylinderSigma n (namedIidCarrier n X) σ) n))))
      (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm (he.trans (inf_le_right.trans inf_le_right)))) bSet.bv_refl
        (le_top.trans (namedNaturalSequence_pair P.graph n))))

#print axioms namedIidStageGraphFormula_iff_reference_checked
end A4CH
