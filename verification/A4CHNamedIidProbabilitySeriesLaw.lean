import A4CHNamedIidProbabilitySeriesRows
import A4CHNamedIidProductSeries

/-! Read a legal first-order iid probability series into the canonical
finite carriers and product laws, including arbitrary mixed stage names. -/

open A4Borel A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedSingleton_sigma_eq_powerset {G : B} {x σ : bSet B}
    (hσ : G ≤ sigmaFamilyValue ({x} : bSet B) σ) :
    G ≤ σ =ᴮ bSet.bv_powerset ({x} : bSet B) := by
  let X : bSet B := {x}
  have hT : G ≤ σ ⊆ᴮ bSet.bv_powerset X := hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  apply bSet.subset_ext hT
  apply namedEvent_subset_of_mem
  intro A
  let D := G ⊓ (A ∈ᴮ bSet.bv_powerset X)
  let p := x ∈ᴮ A
  have hS : D ≤ A ⊆ᴮ X := bSet.bv_powerset_spec.mpr inf_le_right
  have ht : D ⊓ p ≤ A =ᴮ X := by
    refine bSet.subset_ext (inf_le_left.trans hS) ?_
    apply namedEvent_subset_of_mem
    intro z
    exact bSet.mem_congr (bSet.bv_symm (bSet.eq_mem_singleton inf_le_right)) bSet.bv_refl
      (inf_le_left.trans inf_le_right)
  have hf : D ⊓ pᶜ ≤ A =ᴮ (∅ : bSet B) := by
    refine bSet.subset_ext ?_ bSet.empty_subset
    apply namedEvent_subset_of_mem
    intro z
    have hz := bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hS))
      (inf_le_right : (D ⊓ pᶜ) ⊓ (z ∈ᴮ A) ≤ z ∈ᴮ A)
    have hp := bSet.mem_congr (bSet.eq_mem_singleton hz) bSet.bv_refl
      (inf_le_right : (D ⊓ pᶜ) ⊓ (z ∈ᴮ A) ≤ z ∈ᴮ A)
    exact ((le_inf hp (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le).trans bot_le
  change D ≤ A ∈ᴮ σ
  rw [show D = (D ⊓ p) ⊔ (D ⊓ pᶜ) by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq] ]
  exact sup_le (bSet.mem_congr (bSet.bv_symm ht) bSet.bv_refl
    (inf_le_left.trans (inf_le_left.trans (sigmaFamilyValue_ambient hσ))))
    (bSet.mem_congr (bSet.bv_symm hf) bSet.bv_refl
      (inf_le_left.trans (inf_le_left.trans (hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))))

private theorem namedProductBorel_congr_factor {G : B} {X σ Z W τ ρ : bSet B}
    (hZ : G ≤ Z =ᴮ W) (hτ : G ≤ τ =ᴮ ρ) :
    G ≤ namedProductBorel X Z σ τ =ᴮ namedProductBorel X W σ ρ := by
  let J := namedProductBorel X Z σ τ
  let a := DVec.cons J (DVec.cons X (DVec.cons Z (DVec.cons σ (DVec.cons τ DVec.nil))))
  let b := DVec.cons J (DVec.cons X (DVec.cons W (DVec.cons σ (DVec.cons ρ DVec.nil))))
  have ha : G ≤ boolean_realize_bounded_formula (S := V B) a namedProductBorelFamilyFormula .nil :=
    bSet.bv_refl.trans_eq (namedProductBorelFamilyFormula_realize X Z σ τ J).symm
  have he : G ≤ ⨅ j : Fin 5, (V B).eq (a.nth' j) ((b).nth' j) := by
    apply le_iInf
    intro i
    fin_cases i <;> first | exact hZ | exact hτ | exact bSet.bv_refl
  exact ((le_inf he ha).trans (boolean_realize_bounded_formula_congr
    (inferInstance : Nonempty (V B)) a b namedProductBorelFamilyFormula .nil)).trans_eq
      (namedProductBorelFamilyFormula_realize X W σ ρ J)

theorem namedProbabilityCutGraph_congr_carrier {G : B} {X Z σ graph N : bSet B}
    (he : G ≤ X =ᴮ Z) (h : NamedProbabilityCutGraph G X σ graph N) :
    NamedProbabilityCutGraph G Z σ graph N := by
  let a := namedProbabilityLawArguments X σ graph (roundedCutCarrier B) (checkedCut 0) (checkedCut 1) N
    (namedProbabilityCutAdditionGraph B)
  let b := namedProbabilityLawArguments Z σ graph (roundedCutCarrier B) (checkedCut 0) (checkedCut 1) N
    (namedProbabilityCutAdditionGraph B)
  have ha : G ≤ boolean_realize_bounded_formula (S := V B) a namedProbabilityLawFormula .nil :=
    namedProbabilityCutGraph_iff_canonicalLawFormula.mp h
  have hEq : G ≤ ⨅ i : Fin 8, (V B).eq (a.nth' i) (b.nth' i) := by
    apply le_iInf
    intro i
    fin_cases i <;> first | exact he | exact bSet.bv_refl
  exact namedProbabilityCutGraph_iff_canonicalLawFormula.mpr ((le_inf hEq ha).trans
    (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) a b namedProbabilityLawFormula .nil))

theorem NamedIidProbabilitySeriesRows.borel_eq {G : B} {d : NamedIidProbabilitySeriesNames B}
    (P : NamedIidProbabilitySeriesRows G d) (hσ : G ≤ sigmaFamilyValue d.input d.inputBorel)
    (n : ℕ) : G ≤ P.borel n =ᴮ namedIidCylinderSigma n (namedIidCarrier n d.input) d.inputBorel := by
  induction n with
  | zero =>
    let C := namedIidCylinderSigma 0 (namedIidCarrier 0 d.input) d.inputBorel
    have hC : G ≤ C =ᴮ bSet.bv_powerset ({∅} : bSet B) :=
      namedSingleton_sigma_eq_powerset (le_top.trans (namedIidCylinderSigma_sigma 0 _ _))
    exact bSet.bv_trans P.zero_eq (bSet.bv_trans (bSet.bv_powerset_congr (P.carrier_eq 0)) (bSet.bv_symm hC))
  | succ n ih =>
    exact bSet.bv_trans (P.successorBorel n)
      (bSet.bv_trans (namedProductBorel_congr_factor (P.carrier_eq n) ih)
        (bSet.bv_symm (namedIidCylinderSigma_succ_eq_product n hσ)))

set_option maxHeartbeats 2300000 in
/-- The actual row lookups supply an iid series of probability graphs
with the canonical carriers, measurable families and rectangle law. -/
def NamedIidProbabilitySeriesRows.toIidProductSeries {G : B}
    {C F M N X σ graph nulls : bSet B}
    (P : NamedIidProbabilitySeriesRows G (canonicalIidProbabilitySeriesNames C F M N X σ graph))
    (μ : NamedProbabilityCutReading G X σ graph nulls) : NamedIidProductSeries μ := by
  have hσ := μ.finite.sigma
  have hBorel (n : ℕ) : G ≤ P.borel n =ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ := P.borel_eq hσ n
  have hLaw (n : ℕ) : NamedProbabilityCutGraph G (namedIidCarrier n X)
      (namedIidCylinderSigma n (namedIidCarrier n X) σ) (P.graph n) (P.zeroFamily n) :=
    namedProbabilityCutGraph_congr_sigma (hBorel n)
      (namedProbabilityCutGraph_congr_carrier (P.carrier_eq n)
        (namedProbabilityCutGraph_of_canonicalLawFormula (P.probabilityFormula n)))
  let ν (n : ℕ) := Classical.choice (hLaw n).exists_reading
  refine ⟨P.graph,P.zeroFamily,ν,hLaw,?_⟩
  intro n U W
  let Y := namedIidCarrier n X
  let τ := namedIidCylinderSigma n Y σ
  let D := (G ⊓ (U ∈ᴮ σ)) ⊓ (W ∈ᴮ τ)
  let R := bSet.prod U W
  let p := μ.mass U
  let q := (ν n).mass W
  let r := (ν (n+1)).mass R
  have hDG : D ≤ G := inf_le_left.trans inf_le_left
  have hU : D ≤ U ∈ᴮ σ := inf_le_left.trans inf_le_right
  have hW : D ≤ W ∈ᴮ τ := inf_le_right
  have hW' : D ≤ W ∈ᴮ P.borel n := bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hDG.trans (hBorel n))) hW
  have hR : D ≤ R ∈ᴮ namedIidCylinderSigma (n+1) (namedIidCarrier (n+1) X) σ :=
    bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hDG.trans (namedIidCylinderSigma_succ_eq_product n hσ)))
      (namedProductBorel_rectangle_measurable (hDG.trans hσ) (hDG.trans (ν n).finite.sigma) hU hW)
  have hp : D ≤ bSet.pair U p ∈ᴮ graph := (le_inf hDG hU).trans (μ.lookup U)
  have hq : D ≤ bSet.pair W q ∈ᴮ P.graph n := (le_inf hDG hW).trans ((ν n).lookup W)
  have hr : D ≤ bSet.pair R r ∈ᴮ P.graph (n+1) := (le_inf hDG hR).trans ((ν (n+1)).lookup R)
  have he := (hDG.trans (P.successorRectangles n)).trans (iInf_le _ U) |>.trans (iInf_le _ W) |>.trans
    (iInf_le _ R) |>.trans (iInf_le _ p) |>.trans (iInf_le _ q) |>.trans (iInf_le _ r)
  have hMul : D ≤ bSet.pair (bSet.pair p q) r ∈ᴮ namedProbabilityCutProductGraph B :=
    (le_inf he (le_inf (le_inf (le_inf hU hW') bSet.bv_refl) (le_inf (le_inf hp hq) hr))).trans bv_imp_elim
  exact bSet.bv_symm ((le_inf hDG hMul).trans ((namedProbabilityCutProductGraph_table G).sound p q r))

/-- The graph named by stage zero is the law concentrated on the empty record. -/
theorem NamedIidProbabilitySeriesRows.zero_eq_dirac {G : B}
    {C F M N X σ graph nulls : bSet B}
    (P : NamedIidProbabilitySeriesRows G (canonicalIidProbabilitySeriesNames C F M N X σ graph))
    (μ : NamedProbabilityCutReading G X σ graph nulls) :
    ∃ g N : bSet B, ∃ ν : NamedProbabilityCutReading G (namedIidCarrier 0 X)
      (namedIidCylinderSigma 0 (namedIidCarrier 0 X) σ) g N,
      (∀ U, ν.mass U = namedDiracCutMass ∅ U) ∧ G ≤ P.graph 0 =ᴮ g := by
  let Q := P.toIidProductSeries μ
  let W := namedIidCarrier 0 X
  let τ := namedIidCylinderSigma 0 W σ
  have hσ : G ≤ sigmaFamilyValue W τ := le_top.trans (namedIidCylinderSigma_sigma 0 _ _)
  have h0 : G ≤ (∅ : bSet B) ∈ᴮ W := bSet.mem_singleton_of_eq bSet.bv_refl
  obtain ⟨g,N,ν,hm,hν⟩ := namedDiracProbability_exists hσ ∅ h0
  exact ⟨g,N,ν,hm,namedSingletonProbabilityGraph_unique (Q.reading 0) ν
    (Q.probability 0).function hν.function⟩

/-- Every output of a legal graph series agrees, on each of the
internal stage's natural bands, with the actual canonical iid graph. -/
theorem namedIidProbabilitySeriesFormula_canonical_lookup {G D : B}
    {C F M N X σ graph nulls stage result : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) (hμ : G ≤ bSet.is_func graph)
    (h : G ≤ boolean_realize_bounded_formula (S := V B)
      (canonicalIidProbabilitySeriesNames C F M N X σ graph).arguments namedIidProbabilitySeriesFormula .nil)
    (hDG : D ≤ G) (hs : D ≤ stage ∈ᴮ bSet.omega) (hR : D ≤ bSet.pair stage result ∈ᴮ M) :
    D ≤ ⨆ n : ℕ, (stage =ᴮ bSet.of_nat n) ⊓ (result =ᴮ (μ.iidProductSeries hμ).graph n) := by
  obtain ⟨P⟩ := exists_namedIidProbabilitySeriesRows_of_formula _ h
  let Q := P.toIidProductSeries μ
  have hi : D ≤ ⨆ n : ℕ, stage =ᴮ bSet.of_nat n := by
    rw [← omega_indexed_exists (fun i => stage =ᴮ i) bSet.B_ext_bv_eq_right]
    exact le_iSup_of_le stage (le_inf hs bSet.bv_refl)
  refine (le_inf le_rfl hi).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro n
  apply le_iSup_of_le n
  have hEq : D ⊓ (stage =ᴮ bSet.of_nat n) ≤ result =ᴮ P.graph n :=
    bSet.eq_of_is_func_of_eq (inf_le_left.trans (hDG.trans P.graphFunction)) inf_le_right
      (inf_le_left.trans hR) (inf_le_left.trans (hDG.trans (P.graph_row n)))
  exact le_inf inf_le_right (bSet.bv_trans hEq (inf_le_left.trans (hDG.trans (Q.graph_eq (μ.iidProductSeries hμ) n))))

#print axioms NamedIidProbabilitySeriesRows.toIidProductSeries
#print axioms NamedIidProbabilitySeriesRows.zero_eq_dirac
#print axioms namedIidProbabilitySeriesFormula_canonical_lookup
end A4CH
