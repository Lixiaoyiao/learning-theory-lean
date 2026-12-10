import A4CHNamedNestedTupleEncoding
import A4CHNamedTrainingGraphProbability

/-! The actual first-order inverse image of a finite function-record
event in the nested iid sample space. -/

open A4Borel Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

private def trainingRecordEncoding (w n s : bSet B) : B :=
  boolean_realize_bounded_formula (S := V B) (.cons w (.cons n (.cons s .nil)))
    nestedTupleEncodingFormula .nil

def trainingRecordPullbackValue (R U Z S n : bSet B) : B :=
  ⨅ w : bSet B, biimp (w ∈ᴮ R) ((w ∈ᴮ Z) ⊓ ⨆ s : bSet B, ((s ∈ᴮ S) ⊓ (s ∈ᴮ U)) ⊓ trainingRecordEncoding w n s)

/-- The nested event is the inverse image of the finite function-record
event. The arguments are the inverse image, event, nested carrier,
function-record carrier, and sample size. -/
def trainingRecordPullbackFormula : F 5 :=
  bd_all (bd_biimp (mem' (v 0) (v 1)) (bd_and (mem' (v 0) (v 3)) (bd_ex
    (bd_and (bd_and (mem' (v 0) (v 5)) (mem' (v 0) (v 3)))
      (PaperFormula.instantiate nestedTupleEncodingFormula (.cons (v 1) (.cons (v 6) (.cons (v 0) .nil))))))))

theorem trainingRecordPullbackFormula_realize (R U Z S n : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons R (.cons U (.cons Z (.cons S (.cons n .nil)))))
      trainingRecordPullbackFormula .nil = trainingRecordPullbackValue R U Z S n := by
  simp only [trainingRecordPullbackFormula,trainingRecordPullbackValue,trainingRecordEncoding,bd_biimp,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_forall,V_exists]

private theorem trainingRecordPullback_lookup_known {n : ℕ} (X U w : bSet B)
    (D : B) (v : Fin n → bSet B) (hD : D ≤ w ∈ᴮ namedIidCarrier n X)
    (hEq : D ≤ w =ᴮ atomicTupleName n v) :
    D ⊓ (w ∈ᴮ namedTrainingArrayPullback n X U) = D ⊓ (namedTrainingArrayGraph v ∈ᴮ U) := by
  let V := namedTrainingArrayPullback n X U
  have hv : D ≤ atomicTupleName n v ∈ᴮ namedIidCarrier n X := bSet.mem_congr hEq bSet.bv_refl hD
  have h : D ⊓ (w ∈ᴮ V) = D ⊓ (atomicTupleName n v ∈ᴮ V) :=
    le_antisymm (le_inf inf_le_left (bSet.mem_congr (inf_le_left.trans hEq) bSet.bv_refl inf_le_right))
      (le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans hEq)) bSet.bv_refl inf_le_right))
  rw [h,namedTrainingArrayPullback_mem_tuple,← inf_assoc,inf_eq_left.mpr hv]

set_option maxHeartbeats 1300000 in
private theorem trainingRecordEncoding_preimage (n : ℕ) (X U w : bSet B) :
    ((w ∈ᴮ namedIidCarrier n X) ⊓ ⨆ s : bSet B, ((s ∈ᴮ namedIidTrainingTuple X n) ⊓ (s ∈ᴮ U)) ⊓
      trainingRecordEncoding w (bSet.of_nat n) s) = (w ∈ᴮ namedTrainingArrayPullback n X U) := by
  let Z := namedIidCarrier n X
  let S := namedIidTrainingTuple X n
  let D := w ∈ᴮ Z
  let V := namedTrainingArrayPullback n X U
  obtain ⟨a,ha,hEq⟩ := namedIidCylinder_exists_tuple n (fun _ => X) w (show D ≤ _ from le_rfl)
  have he := trainingRecordPullback_lookup_known X U w D a le_rfl hEq
  have hv : (w ∈ᴮ V) ≤ D := by
    rw [namedTrainingArrayPullback_mem]
    exact inf_le_left
  rw [← inf_eq_right.mpr hv,he]
  change D ⊓ (⨆ s : bSet B, ((s ∈ᴮ S) ⊓ (s ∈ᴮ U)) ⊓
    trainingRecordEncoding w (bSet.of_nat n) s) = _
  rw [inf_iSup_eq']
  apply le_antisymm
  · apply iSup_le
    intro s
    let H := D ⊓ (((s ∈ᴮ S) ⊓ (s ∈ᴮ U)) ⊓ trainingRecordEncoding w (bSet.of_nat n) s)
    have hs : H ≤ s ∈ᴮ S := inf_le_right.trans (inf_le_left.trans inf_le_left)
    obtain ⟨b,_,hb⟩ := namedTrainingArrayGraph_exists hs
    have hW : H ≤ w =ᴮ atomicTupleName n b :=
      ((le_inf le_rfl (inf_le_right.trans inf_le_right : H ≤ trainingRecordEncoding w (bSet.of_nat n) s)).trans_eq
        (nestedTupleEncodingFormula_realize_checked n w s b hb)).trans inf_le_right
    have hAB := bSet.bv_trans (bSet.bv_symm (inf_le_left.trans hEq)) hW
    have hG := namedTrainingArrayGraph_congr a b (fun i => hAB.trans (atomicTupleName_component_eq_on n a b i))
    exact le_inf inf_le_left (bSet.mem_congr (bSet.bv_trans hb (bSet.bv_symm hG)) bSet.bv_refl
      (inf_le_right.trans (inf_le_left.trans inf_le_right)))
  · let s := namedTrainingArrayGraph a
    let H := D ⊓ (s ∈ᴮ U)
    have hs : H ≤ s ∈ᴮ S := inf_le_left.trans (namedTrainingArrayGraph_typed a ha)
    have hW : H ≤ trainingRecordEncoding w (bSet.of_nat n) s :=
      ((le_inf le_rfl (inf_le_left.trans hEq)).trans_eq
        (nestedTupleEncodingFormula_realize_checked n w s a (show H ≤ s =ᴮ _ from bSet.bv_refl)).symm).trans inf_le_right
    exact le_iSup_of_le s (le_inf inf_le_left (le_inf (le_inf hs inf_le_right) hW))

/-- The first-order operation has the same named inverse image as the
function-record transport of the actual iid probability. -/
theorem trainingRecordPullbackFormula_realize_checked (n : ℕ) (X R U : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons R (.cons U (.cons (namedIidCarrier n X) (.cons (namedIidTrainingTuple X n) (.cons (bSet.of_nat n) .nil)))))
      trainingRecordPullbackFormula .nil = (R =ᴮ namedTrainingArrayPullback n X U) := by
  rw [trainingRecordPullbackFormula_realize,trainingRecordPullbackValue]
  simp only [trainingRecordEncoding_preimage]
  exact iidStage_membership_iff_eq _ _

def namedTrainingGraphBorelFormula : F 5 :=
  bd_all (bd_biimp (mem' (v 0) (v 1)) (bd_and (mem' (v 0) (Powerset (v 2))) (bd_ex
    (bd_and (mem' (v 0) (v 5)) (PaperFormula.instantiate trainingRecordPullbackFormula
      (.cons (v 0) (.cons (v 1) (.cons (v 4) (.cons (v 3) (.cons (v 6) .nil))))))))))

/-- The candidate (sigma) algebra contains exactly the events with
Borel inverse images in the nested iid carrier. -/
theorem namedTrainingGraphBorelFormula_realize_checked (n : ℕ) (X σ W : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons W (.cons (namedIidTrainingTuple X n) (.cons (namedIidCarrier n X)
        (.cons (namedIidCylinderSigma n (namedIidCarrier n X) σ) (.cons (bSet.of_nat n) .nil)))))
      namedTrainingGraphBorelFormula .nil = (W =ᴮ namedTrainingGraphBorel n X σ) := by
  simp only [namedTrainingGraphBorelFormula,bd_biimp,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula,boolean_realize_bounded_term,boolean_realize_bounded_term_Powerset',DVec.nth,V_forall,V_exists]
  rw [← iidStage_membership_iff_eq]
  apply iInf_congr
  intro U
  simp only [trainingRecordPullbackFormula_realize_checked,namedTrainingGraphBorel_mem]
  have h :
      (⨆ R : bSet B, (R ∈ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ) ⊓ (R =ᴮ namedTrainingArrayPullback n X U)) =
        (namedTrainingArrayPullback n X U ∈ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ) :=
    le_antisymm (iSup_le fun R => bSet.mem_congr inf_le_right bSet.bv_refl inf_le_left)
      (le_iSup_of_le (namedTrainingArrayPullback n X U) (le_inf le_rfl bSet.bv_refl))
  rw [h]

#print axioms trainingRecordPullbackFormula_realize_checked
#print axioms namedTrainingGraphBorelFormula_realize_checked
end A4CH
