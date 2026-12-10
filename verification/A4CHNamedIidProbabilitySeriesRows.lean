import A4CHNamedIidProbabilitySeriesFormula

/-! Decode all fields of an internal iid probability series while
retaining the actual lookups and the Boolean conditions on each row. -/

open A4Borel A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def canonicalIidProbabilitySeriesNames (carriers families graphs nulls X σ μ : bSet B) :
    NamedIidProbabilitySeriesNames B :=
  ⟨carriers,families,graphs,nulls,X,σ,μ,namedProbabilityCutProductGraph B,roundedCutCarrier B,
    checkedCut 0,checkedCut 1,namedProbabilityCutAdditionGraph B⟩

structure NamedIidProbabilitySeriesRows (G : B) (d : NamedIidProbabilitySeriesNames B) where
  carrier : ℕ → bSet B
  borel : ℕ → bSet B
  graph : ℕ → bSet B
  zeroFamily : ℕ → bSet B
  carrier_row : ∀ n, G ≤ bSet.pair (bSet.of_nat n) (carrier n) ∈ᴮ d.carriers
  borel_row : ∀ n, G ≤ bSet.pair (bSet.of_nat n) (borel n) ∈ᴮ d.families
  graph_row : ∀ n, G ≤ bSet.pair (bSet.of_nat n) (graph n) ∈ᴮ d.graphs
  zeroFamily_row : ∀ n, G ≤ bSet.pair (bSet.of_nat n) (zeroFamily n) ∈ᴮ d.nulls
  graphFunction : G ≤ bSet.is_func d.graphs
  carrier_eq : ∀ n, G ≤ carrier n =ᴮ namedIidCarrier n d.input
  zero_eq : G ≤ borel 0 =ᴮ bSet.bv_powerset (carrier 0)
  probabilityFormula : ∀ n, G ≤ boolean_realize_bounded_formula (S := V B)
    (namedProbabilityLawArguments (carrier n) (borel n) (graph n) d.reals d.zero d.one (zeroFamily n) d.add)
    namedProbabilityLawFormula .nil
  successorBorel : ∀ n, G ≤ borel (n+1) =ᴮ namedProductBorel d.input (carrier n) d.inputBorel (borel n)
  successorRectangles : ∀ n, G ≤ namedRectangleMassValue d.inputBorel (borel n) d.inputMeasure
    (graph n) (graph (n+1)) d.mul

private theorem namedNatTotalGraphValue_row {G : B} {g : bSet B}
    (h : G ≤ namedNatTotalGraphValue g) (n : ℕ) : ∃ y : bSet B, G ≤ bSet.pair (bSet.of_nat n) y ∈ᴮ g :=
  bSet.exists_convert ((h.trans inf_le_right).trans (iInf_le _ n)) bSet.B_ext_pair_mem_right

set_option maxHeartbeats 1600000 in
theorem exists_namedIidProbabilitySeriesRows_of_value {G : B} (d : NamedIidProbabilitySeriesNames B)
    (h : G ≤ namedIidProbabilitySeriesValue d) : Nonempty (NamedIidProbabilitySeriesRows G d) := by
  have hTot := h.trans (inf_le_left.trans inf_le_left)
  choose C hC using namedNatTotalGraphValue_row (hTot.trans (inf_le_left.trans inf_le_left))
  choose S hS using namedNatTotalGraphValue_row (hTot.trans (inf_le_left.trans inf_le_right))
  choose M hM using namedNatTotalGraphValue_row (hTot.trans (inf_le_right.trans inf_le_left))
  choose N hN using namedNatTotalGraphValue_row (hTot.trans (inf_le_right.trans inf_le_right))
  have hRow (n : ℕ) : G ≤ namedIidSeriesRowValue (bSet.of_nat n) (C n) (S n) (M n) d.carriers d.families d.graphs :=
    le_inf (le_inf (hC n) (hS n)) (hM n)
  have hLegal (n : ℕ) := (le_inf
    ((h.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ n) |>.trans
      (iInf_le _ (C n)) |>.trans (iInf_le _ (S n)) |>.trans (iInf_le _ (M n)) |>.trans (iInf_le _ (N n)))
    (le_inf (hRow n) (hN n))).trans bv_imp_elim
  have hStep (n : ℕ) := (le_inf
    ((h.trans inf_le_right).trans (iInf_le _ n) |>.trans (iInf_le _ (bSet.of_nat (n+1))) |>.trans
      (iInf_le _ (C n)) |>.trans (iInf_le _ (S n)) |>.trans (iInf_le _ (M n)) |>.trans
      (iInf_le _ (C (n+1))) |>.trans (iInf_le _ (S (n+1))) |>.trans (iInf_le _ (M (n+1))))
    (le_inf (le_inf bSet.bv_refl (hRow n)) (hRow (n+1)))).trans bv_imp_elim
  have hProduct (n : ℕ) :=
    ((hStep n).trans inf_le_right).trans_eq
      (namedProductProbabilityFormula_realize d.input (C n) d.inputBorel (S n) (S (n+1))
        d.inputMeasure (M n) (M (n+1)) d.mul)
  exact ⟨⟨C,S,M,N,hC,hS,hM,hN,hTot.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)),
    fun n => (hLegal n).trans (inf_le_left.trans inf_le_left),
    (le_inf ((hLegal 0).trans (inf_le_left.trans inf_le_right)) bSet.bv_refl).trans bv_imp_elim,
    fun n => (hLegal n).trans inf_le_right,
    fun n => (hProduct n).trans inf_le_left,
    fun n => (hProduct n).trans inf_le_right⟩⟩

theorem exists_namedIidProbabilitySeriesRows_of_formula {G : B} (d : NamedIidProbabilitySeriesNames B)
    (h : G ≤ boolean_realize_bounded_formula (S := V B) d.arguments namedIidProbabilitySeriesFormula .nil) :
    Nonempty (NamedIidProbabilitySeriesRows G d) :=
  exists_namedIidProbabilitySeriesRows_of_value d (h.trans_eq (namedIidProbabilitySeriesFormula_realize d))

#print axioms exists_namedIidProbabilitySeriesRows_of_formula
end A4CH
