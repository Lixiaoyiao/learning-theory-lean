import A4CHNamedTrainingTransportFormula
import A4CHNamedIidProductSeriesCylinders
import A4CHNamedProductProbabilityFormula

/-! The literal probability graph for finite function records is the
pushforward of the actual nested iid law, evaluated by the first-order
inverse-image formula. -/

open A4Borel A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

/-- A measurable function-record event has the same mass as its inverse
image. The arguments are function-record and nested probability graphs,
function-record sigma algebra and carrier, nested carrier, and size. -/
def namedTrainingPushforwardFormula : F 6 :=
  bd_all (bd_all (bd_all (bd_imp (bd_and
    (bd_and (mem' (v 2) (v 5))
      (PaperFormula.instantiate trainingRecordPullbackFormula (.cons (v 1) (.cons (v 2) (.cons (v 7)
        (.cons (v 6) (.cons (v 8) .nil)))))))
    (mem' (pair' (v 1) (v 0)) (v 4))) (mem' (pair' (v 2) (v 0)) (v 3)))))

def namedTrainingPushforwardArguments (g h W S Z n : bSet B) : DVec (bSet B) 6 :=
  .cons g (.cons h (.cons W (.cons S (.cons Z (.cons n .nil)))))

def namedTrainingPushforwardValue (n : ℕ) (X W g h : bSet B) : B :=
  ⨅ U : bSet B, ⨅ R : bSet B, ⨅ p : bSet B,
    (((U ∈ᴮ W) ⊓ (R =ᴮ namedTrainingArrayPullback n X U)) ⊓ (bSet.pair R p ∈ᴮ h)) ⟹
      (bSet.pair U p ∈ᴮ g)

theorem namedTrainingPushforwardFormula_realize_checked (n : ℕ) (X W g h : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (namedTrainingPushforwardArguments g h W (namedIidTrainingTuple X n) (namedIidCarrier n X) (bSet.of_nat n))
      namedTrainingPushforwardFormula .nil = namedTrainingPushforwardValue n X W g h := by
  simp only [namedTrainingPushforwardFormula,namedTrainingPushforwardArguments,namedTrainingPushforwardValue,
    PaperFormula.realize_instantiate,DVec.map,trainingRecordPullbackFormula_realize_checked,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_forall]

set_option maxHeartbeats 1600000 in
/-- A legal graph satisfying the literal pushforward formula is exactly
the graph-layout iid law. -/
theorem namedTrainingPushforwardValue_iff_reference {G : B} {n : ℕ}
    {X σ h hn g gn : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) h hn)
    (hf : G ≤ bSet.is_func h)
    (law : NamedProbabilityCutGraph G (namedIidTrainingTuple X n) (namedTrainingGraphBorel n X σ) g gn) :
    (G ≤ namedTrainingPushforwardValue n X (namedTrainingGraphBorel n X σ) g h) ↔
      G ≤ g =ᴮ namedTrainingGraphMeasure ν := by
  let S := namedIidTrainingTuple X n
  let W := namedTrainingGraphBorel n X σ
  let Z := namedIidCarrier n X
  let τ := namedIidCylinderSigma n Z σ
  let m := namedTrainingGraphReading ν
  let gm := namedTrainingGraphMeasure ν
  let mLaw := namedTrainingGraphReading_is_probability ν
  obtain ⟨actual⟩ := law.exists_reading
  have hG := law.function.trans (inf_le_left.trans inf_le_left)
  constructor
  · intro H
    apply namedProbabilityGraph_eq_of_borel_masses actual m law.function mLaw.function
    intro U
    let D := G ⊓ (U ∈ᴮ W)
    let P := namedTrainingArrayPullback n X U
    have hDG : D ≤ G := inf_le_left
    have hU : D ≤ U ∈ᴮ W := inf_le_right
    have hP : D ≤ P ∈ᴮ τ := (hU.trans_eq (namedTrainingGraphBorel_mem n X σ U)).trans inf_le_right
    have hMass : D ≤ bSet.pair P (ν.mass P) ∈ᴮ h := (le_inf hDG hP).trans (ν.lookup P)
    have H' := hDG.trans (H.trans (iInf_le _ U) |>.trans (iInf_le _ P) |>.trans (iInf_le _ (ν.mass P)))
    exact bSet.eq_of_is_func_of_eq (hDG.trans hG) bSet.bv_refl (actual.lookup U)
      ((le_inf H' (le_inf (le_inf hU bSet.bv_refl) hMass)).trans bv_imp_elim)
  · intro he
    apply le_iInf
    intro U
    apply le_iInf
    intro R
    apply le_iInf
    intro p
    rw [← _root_.deduction]
    let P := namedTrainingArrayPullback n X U
    let D := G ⊓ (((U ∈ᴮ W) ⊓ (R =ᴮ P)) ⊓ (bSet.pair R p ∈ᴮ h))
    have hDG : D ≤ G := inf_le_left
    have hU : D ≤ U ∈ᴮ W := inf_le_right.trans (inf_le_left.trans inf_le_left)
    have hR : D ≤ R =ᴮ P := inf_le_right.trans (inf_le_left.trans inf_le_right)
    have hP : D ≤ P ∈ᴮ τ := (hU.trans_eq (namedTrainingGraphBorel_mem n X σ U)).trans inf_le_right
    have hp : D ≤ bSet.pair P p ∈ᴮ h :=
      bSet.mem_congr (bSet.pair_congr hR bSet.bv_refl) bSet.bv_refl (inf_le_right.trans inf_le_right)
    have hMass : D ≤ ν.mass P =ᴮ p := bSet.eq_of_is_func_of_eq (hDG.trans hf) bSet.bv_refl
      ((le_inf hDG hP).trans (ν.lookup P)) hp
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl hMass) (bSet.bv_symm (hDG.trans he))
      ((le_inf hDG hU).trans (m.lookup U))

theorem namedTrainingPushforwardFormula_iff_reference_checked {G : B} {n : ℕ}
    {X σ h hn g gn : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) h hn)
    (hf : G ≤ bSet.is_func h)
    (law : NamedProbabilityCutGraph G (namedIidTrainingTuple X n) (namedTrainingGraphBorel n X σ) g gn) :
    (G ≤ boolean_realize_bounded_formula (S := V B)
      (namedTrainingPushforwardArguments g h (namedTrainingGraphBorel n X σ)
        (namedIidTrainingTuple X n) (namedIidCarrier n X) (bSet.of_nat n)) namedTrainingPushforwardFormula .nil) ↔
      G ≤ g =ᴮ namedTrainingGraphMeasure ν := by
  rw [namedTrainingPushforwardFormula_realize_checked]
  exact namedTrainingPushforwardValue_iff_reference ν hf law

#print axioms namedTrainingPushforwardFormula_iff_reference_checked
end A4CH
