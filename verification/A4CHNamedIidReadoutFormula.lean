import A4CHNamedIidStageFormula

/-! The coordinate definition of the observation graph, with no
restriction on the Boolean names used for targets or records. -/

open Fol Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev Tm (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : Tm n := bd_var i

private def coordinateEvaluationFormula : F 4 :=
  bd_ex (bd_ex (bd_and
    (bd_and (mem' (pair' (v 2) (v 1)) (v 4)) (mem' (pair' (v 2) (v 0)) (v 5)))
    (mem' (pair' (v 1) (v 0)) (v 3))))

/-- Arguments are the index set, target, training record, and output
label record. The graph equations hold at each record coordinate. -/
def iidObservationCoordinatesFormula : F 4 :=
  bd_all (bd_imp (mem' (v 0) (v 1))
    (PaperFormula.instantiate coordinateEvaluationFormula
      (.cons (v 0) (.cons (v 2) (.cons (v 3) (.cons (v 4) .nil))))))

def iidObservationCoordinatesValue (f s a : bSet B) (n : ℕ) : B :=
  ⨅ i : Fin n, ⨆ x : bSet B, ⨆ y : bSet B,
    ((bSet.pair (bSet.of_nat i.val) x ∈ᴮ s) ⊓ (bSet.pair (bSet.of_nat i.val) y ∈ᴮ a)) ⊓
      (bSet.pair x y ∈ᴮ f)

private theorem checkedFin_indexed_forall (n : ℕ) (P : bSet B → B) (hP : bSet.B_ext P) :
    (⨅ i : bSet B, (i ∈ᴮ bSet.of_nat n) ⟹ P i) = ⨅ j : Fin n, P (bSet.of_nat j.val) := by
  apply le_antisymm
  · apply le_iInf
    intro j
    exact (le_inf (iInf_le _ (bSet.of_nat j.val)) (bSet.of_nat_mem_of_lt' j.isLt)).trans bv_imp_elim
  · apply le_iInf
    intro i
    rw [← _root_.deduction]
    let K := bSet.check'' (fun j : Fin n => (bSet.of_nat j.val : bSet B))
    have hK : (i ∈ᴮ bSet.of_nat n) = (i ∈ᴮ K) := le_antisymm
      (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (checkedFin_eq_checkedNat n)) le_rfl)
      (bSet.mem_congr bSet.bv_refl (checkedFin_eq_checkedNat n) le_rfl)
    rw [hK,bSet.mem_unfold,inf_iSup_eq']
    apply iSup_le
    intro j
    exact (le_inf (bSet.bv_symm (inf_le_right.trans inf_le_right)) (inf_le_left.trans (iInf_le _ j))).trans
      (hP (bSet.of_nat j.val) i)

theorem iidObservationCoordinatesFormula_realize_checked (f s a : bSet B) (n : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat n) (.cons f (.cons s (.cons a .nil)))) iidObservationCoordinatesFormula .nil =
      iidObservationCoordinatesValue f s a n := by
  simp only [iidObservationCoordinatesFormula,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,DVec.nth,V_forall]
  rw [checkedFin_indexed_forall n _ (B_ext_left_realize_bounded_formula coordinateEvaluationFormula
    (.cons f (.cons s (.cons a .nil))))]
  simp only [coordinateEvaluationFormula,iidObservationCoordinatesValue,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_exists]

private theorem trainingArrayCoordinates_eval {Γ : B} {n : ℕ} (f s a : bSet B) (u w : Fin n → bSet B)
    (hu : Γ ≤ s =ᴮ namedTrainingArrayGraph u)
    (hw : Γ ≤ a =ᴮ namedTrainingArrayGraph w) :
    Γ ⊓ iidObservationCoordinatesValue f s a n =
      Γ ⊓ ⨅ i : Fin n, bSet.pair (u i) (w i) ∈ᴮ f := by
  apply le_antisymm
  · refine le_inf inf_le_left (le_iInf fun i => ?_)
    refine (le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans ?_
    simp only [inf_iSup_eq']
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    let D := Γ ⊓ (((bSet.pair (bSet.of_nat i.val) x ∈ᴮ s) ⊓ (bSet.pair (bSet.of_nat i.val) y ∈ᴮ a)) ⊓
      (bSet.pair x y ∈ᴮ f))
    have hx : D ≤ x =ᴮ u i := by
      rw [← namedTrainingArrayGraph_mem_pair u i]
      exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans hu) (inf_le_right.trans (inf_le_left.trans inf_le_left))
    have hy : D ≤ y =ᴮ w i := by
      rw [← namedTrainingArrayGraph_mem_pair w i]
      exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans hw) (inf_le_right.trans (inf_le_left.trans inf_le_right))
    exact bSet.mem_congr (bSet.pair_congr hx hy) bSet.bv_refl (inf_le_right.trans inf_le_right)
  · refine le_inf inf_le_left (le_iInf fun i => le_iSup_of_le (u i) (le_iSup_of_le (w i) ?_))
    refine le_inf (le_inf ?_ ?_) (inf_le_right.trans (iInf_le _ i))
    · exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hu))
        (le_top.trans (bSet.bv_refl.trans_eq (namedTrainingArrayGraph_mem_pair u i (u i)).symm))
    · exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hw))
        (le_top.trans (bSet.bv_refl.trans_eq (namedTrainingArrayGraph_mem_pair w i (w i)).symm))

/-- On every typed row, the coordinate formula is exactly the internal
training observation graph lookup. -/
theorem iidObservationCoordinates_eq_lookup {Γ : B} (n : ℕ) (H X Y f s a : bSet B)
    (hH : Γ ≤ H ⊆ᴮ bSet.functions X Y)
    (hf : Γ ≤ f ∈ᴮ H)
    (hs : Γ ≤ s ∈ᴮ namedIidTrainingTuple X n)
    (ha : Γ ≤ a ∈ᴮ namedIidTrainingTuple Y n) :
    Γ ⊓ iidObservationCoordinatesValue f s a n =
      Γ ⊓ (bSet.pair (bSet.pair f s) a ∈ᴮ namedTrainingObservationGraph n H X Y) := by
  obtain ⟨u,hu,huEq⟩ := namedTrainingArrayGraph_exists hs
  obtain ⟨w,hw,hwEq⟩ := namedTrainingArrayGraph_exists ha
  rw [trainingArrayCoordinates_eval f s a u w huEq hwEq]
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hwEq))) bSet.bv_refl
      (namedTrainingObservationGraph_evaluates n H X Y f s u w
        (inf_le_left.trans hf) (inf_le_left.trans hs) (inf_le_left.trans huEq)
        (fun i => inf_le_left.trans (hw i)) (fun i => inf_le_right.trans (iInf_le _ i)))
  · refine le_inf inf_le_left (le_iInf fun i => ?_)
    have hFun := bSet.mem_functions_iff.mp (bSet.mem_of_mem_subset hH hf)
    choose b hb hApp using fun i => namedFunction_value_exists hFun (hu i)
    have hB := namedTrainingObservationGraph_evaluates n H X Y f s u b hf hs huEq hb hApp
    let D := Γ ⊓ (bSet.pair (bSet.pair f s) a ∈ᴮ namedTrainingObservationGraph n H X Y)
    have he : D ≤ a =ᴮ namedTrainingArrayGraph b := bSet.eq_of_is_func_of_eq
      (inf_le_left.trans ((namedTrainingObservationGraph_is_function n H X Y hH).trans
        (inf_le_left.trans inf_le_left))) bSet.bv_refl inf_le_right (inf_le_left.trans hB)
    have hwi := (bSet.bv_trans (bSet.bv_symm (inf_le_left.trans hwEq)) he).trans
      (namedTrainingArrayGraph_component_eq w b i)
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm hwi)) bSet.bv_refl
      (inf_le_left.trans (hApp i))

private def labeledRowFormula (training : Bool) : F 6 :=
  bd_ex (bd_ex (bd_ex (bd_ex
    (bd_and
      (bd_and (bd_and (mem' (v 3) (v 6))
        (PaperFormula.instantiate iidStageTypedFunctionFormula (.cons (v 2) (.cons (v 5) (.cons (v 7) .nil)))))
        (mem' (v 1) (v 7)))
      (bd_and (if training then
        PaperFormula.instantiate iidStageTypedFunctionFormula (.cons (v 0) (.cons (v 5) (.cons (v 8) .nil)))
        else mem' (v 0) (v 8))
        (bd_and (if training then
          PaperFormula.instantiate iidObservationCoordinatesFormula
            (.cons (v 5) (.cons (v 3) (.cons (v 2) (.cons (v 0) .nil))))
          else mem' (pair' (v 1) (v 0)) (v 3))
          (bd_equal (v 4) (pair' (pair' (v 3) (pair' (v 2) (v 1))) (v 0)))))))))

/-- Arguments are the proposed graph, stage, target family, input
carrier, and label carrier. Choose training for the observation graph,
and testing for the ordinary target label graph. -/
def iidStageReadoutFormula (training : Bool) : F 5 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate (labeledRowFormula training)
      (.cons (v 0) (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) (.cons (v 1) .nil))))))))

private def labeledRowValue (training : Bool) (n : ℕ) (H X Y z : bSet B) : B :=
  ⨆ f : bSet B, ⨆ s : bSet B, ⨆ x : bSet B, ⨆ a : bSet B,
    (((f ∈ᴮ H) ⊓ (s ∈ᴮ namedIidTrainingTuple X n)) ⊓ (x ∈ᴮ X)) ⊓
      ((a ∈ᴮ (if training then namedIidTrainingTuple Y n else Y)) ⊓
        ((if training then iidObservationCoordinatesValue f s a n else (bSet.pair x a ∈ᴮ f)) ⊓
          (z =ᴮ bSet.pair (bSet.pair f (bSet.pair s x)) a)))

private theorem labeledRowFormula_realize_checked (training : Bool) (n : ℕ) (z H X Y G : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons z (.cons (bSet.of_nat n) (.cons H (.cons X (.cons Y (.cons G .nil))))))
      (labeledRowFormula training) .nil = labeledRowValue training n H X Y z := by
  have hTyped (a U : bSet B) : bSet.is_function (bSet.of_nat n) U a = (a ∈ᴮ namedIidTrainingTuple U n) := by
    rw [← iidStage_memOfFunctions]
    exact le_antisymm
      (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (namedIidTrainingTuple_eq_functions_nat U n)) le_rfl)
      (bSet.mem_congr bSet.bv_refl (namedIidTrainingTuple_eq_functions_nat U n) le_rfl)
  cases training <;> simp only [labeledRowFormula,labeledRowValue,Bool.false_eq_true,if_false,if_true,
    PaperFormula.realize_instantiate,DVec.map,iidStageTypedFunctionFormula_realize,iidObservationCoordinatesFormula_realize_checked,
    boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',boolean_realize_bounded_term,
    DVec.nth,V_exists,V_eq,hTyped]

def canonicalReadoutGraph (training : Bool) (n : ℕ) (H X Y : bSet B) : bSet B :=
  if training then namedJointObservationGraph n H X Y else namedJointLabelGraph H (namedIidTrainingTuple X n) X Y

private theorem labeledRow_eval {Γ : B} (training : Bool) (n : ℕ) (H X Y f s x a : bSet B)
    (hH : Γ ≤ H ⊆ᴮ bSet.functions X Y)
    (hf : Γ ≤ f ∈ᴮ H) (hs : Γ ≤ s ∈ᴮ namedIidTrainingTuple X n) (hx : Γ ≤ x ∈ᴮ X)
    (ha : Γ ≤ a ∈ᴮ (if training then namedIidTrainingTuple Y n else Y)) :
    Γ ⊓ (if training then iidObservationCoordinatesValue f s a n else (bSet.pair x a ∈ᴮ f)) =
      Γ ⊓ (bSet.pair (bSet.pair f (bSet.pair s x)) a ∈ᴮ canonicalReadoutGraph training n H X Y) := by
  cases training
  · apply le_antisymm
    · exact le_inf inf_le_left (namedJointLabelGraph_evaluates H (namedIidTrainingTuple X n) X Y f s x a
        (inf_le_left.trans hf) (inf_le_left.trans hs) (inf_le_left.trans hx) (inf_le_left.trans ha) inf_le_right)
    · exact le_inf inf_le_left (inf_le_right.trans (namedJointLabelGraph_test_only H (namedIidTrainingTuple X n) X Y f s x a))
  · change Γ ⊓ iidObservationCoordinatesValue f s a n =
      Γ ⊓ (bSet.pair (bSet.pair f (bSet.pair s x)) a ∈ᴮ namedJointObservationGraph n H X Y)
    rw [iidObservationCoordinates_eq_lookup n H X Y f s a hH hf hs ha,
      namedJointObservationGraph,namedJointReadoutGraph_lookup]
    exact le_antisymm
      (le_inf inf_le_left (le_inf
        (le_inf (bSet.prod_mem (inf_le_left.trans hf) (bSet.prod_mem (inf_le_left.trans hs) (inf_le_left.trans hx)))
          (inf_le_left.trans ha)) inf_le_right))
      (le_inf inf_le_left (inf_le_right.trans inf_le_right))

private theorem canonicalReadoutGraph_subset {Γ : B} (training : Bool) (n : ℕ) (H X Y : bSet B)
    (hH : Γ ≤ H ⊆ᴮ bSet.functions X Y) :
    Γ ≤ canonicalReadoutGraph training n H X Y ⊆ᴮ
      bSet.prod (bSet.prod H (bSet.prod (namedIidTrainingTuple X n) X))
        (if training then namedIidTrainingTuple Y n else Y) := by
  cases training
  · exact (namedJointLabelGraph_is_function H (namedIidTrainingTuple X n) X Y hH).trans inf_le_right
  · exact (namedJointObservationGraph_is_function n H X Y hH).trans inf_le_right

set_option maxHeartbeats 1600000 in
private theorem labeledRowValue_eq_mem {Γ : B} (training : Bool) (n : ℕ) (H X Y z : bSet B)
    (hH : Γ ≤ H ⊆ᴮ bSet.functions X Y) :
    Γ ⊓ labeledRowValue training n H X Y z = Γ ⊓ (z ∈ᴮ canonicalReadoutGraph training n H X Y) := by
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    unfold labeledRowValue
    simp only [inf_iSup_eq']
    apply iSup_le
    intro f
    apply iSup_le
    intro s
    apply iSup_le
    intro x
    apply iSup_le
    intro a
    let D := Γ ⊓ ((((f ∈ᴮ H) ⊓ (s ∈ᴮ namedIidTrainingTuple X n)) ⊓ (x ∈ᴮ X)) ⊓
      ((a ∈ᴮ (if training then namedIidTrainingTuple Y n else Y)) ⊓
        ((if training then iidObservationCoordinatesValue f s a n else (bSet.pair x a ∈ᴮ f)) ⊓
          (z =ᴮ bSet.pair (bSet.pair f (bSet.pair s x)) a))))
    have hIn : D ≤ (((f ∈ᴮ H) ⊓ (s ∈ᴮ namedIidTrainingTuple X n)) ⊓ (x ∈ᴮ X)) :=
      inf_le_right.trans inf_le_left
    have hOut := (inf_le_right.trans inf_le_right : D ≤ _)
    have hE := labeledRow_eval training n H X Y f s x a (inf_le_left.trans hH)
      (hIn.trans (inf_le_left.trans inf_le_left)) (hIn.trans (inf_le_left.trans inf_le_right))
      (hIn.trans inf_le_right) (hOut.trans inf_le_left)
    exact bSet.mem_congr (bSet.bv_symm (hOut.trans (inf_le_right.trans inf_le_right))) bSet.bv_refl
      (((le_inf le_rfl (hOut.trans (inf_le_right.trans inf_le_left))).trans_eq hE).trans inf_le_right)
  · refine le_inf inf_le_left ?_
    let D := Γ ⊓ (z ∈ᴮ canonicalReadoutGraph training n H X Y)
    have hTyped := bSet.mem_of_mem_subset
      (inf_le_left.trans (canonicalReadoutGraph_subset training n H X Y hH)) (inf_le_right : D ≤ _)
    obtain ⟨k,hk,a,ha,he⟩ := bSet.mem_prod_iff₂.mp hTyped
    obtain ⟨f,hf,u,hu,hkEq⟩ := bSet.mem_prod_iff₂.mp hk
    obtain ⟨s,hs,x,hx,huEq⟩ := bSet.mem_prod_iff₂.mp hu
    have heq : D ≤ z =ᴮ bSet.pair (bSet.pair f (bSet.pair s x)) a :=
      bSet.bv_trans he (bSet.pair_congr (bSet.bv_trans hkEq (bSet.pair_congr bSet.bv_refl huEq)) bSet.bv_refl)
    have hr : D ≤ bSet.pair (bSet.pair f (bSet.pair s x)) a ∈ᴮ canonicalReadoutGraph training n H X Y :=
      bSet.mem_congr heq bSet.bv_refl inf_le_right
    have hE := labeledRow_eval training n H X Y f s x a (inf_le_left.trans hH) hf hs hx ha
    exact le_iSup_of_le f (le_iSup_of_le s (le_iSup_of_le x (le_iSup_of_le a
      (le_inf (le_inf (le_inf hf hs) hx) (le_inf ha (le_inf
        (((le_inf le_rfl hr).trans_eq hE.symm).trans inf_le_right) heq))))))

set_option maxHeartbeats 2000000 in
/-- The uniform first-order formula for each readout graph recognizes
the actual existing graph on any band where the targets are typed. -/
theorem iidStageReadoutFormula_realize_checked {Γ : B} (training : Bool) (n : ℕ) (G H X Y : bSet B)
    (hH : Γ ≤ H ⊆ᴮ bSet.functions X Y) :
    Γ ⊓ boolean_realize_bounded_formula (S := V B)
      (.cons G (.cons (bSet.of_nat n) (.cons H (.cons X (.cons Y .nil)))))
      (iidStageReadoutFormula training) .nil = Γ ⊓ (G =ᴮ canonicalReadoutGraph training n H X Y) := by
  simp only [iidStageReadoutFormula,PaperFormula.realize_instantiate,DVec.map,labeledRowFormula_realize_checked,
    bd_biimp,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_forall]
  rw [← iidStage_membership_iff_eq]
  have bind (l r : bSet B → B) (h : ∀ z, Γ ⊓ l z = Γ ⊓ r z) :
      Γ ⊓ (⨅ z : bSet B, biimp (z ∈ᴮ G) (l z)) ≤
        Γ ⊓ (⨅ z : bSet B, biimp (z ∈ᴮ G) (r z)) := by
    refine le_inf inf_le_left (le_iInf fun z => ?_)
    have he : Γ ⊓ (⨅ z : bSet B, biimp (z ∈ᴮ G) (l z)) ≤ biimp (z ∈ᴮ G) (l z) :=
      inf_le_right.trans (iInf_le (fun z => biimp (z ∈ᴮ G) (l z)) z)
    refine le_inf (_root_.deduction.mp ?_) (_root_.deduction.mp ?_)
    · exact ((le_inf (inf_le_left.trans inf_le_left)
        ((le_inf (inf_le_left.trans (he.trans inf_le_left)) inf_le_right).trans bv_imp_elim)).trans_eq
          (h z)).trans inf_le_right
    · exact (le_inf (inf_le_left.trans (he.trans inf_le_right))
        (((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans_eq (h z).symm).trans inf_le_right)).trans bv_imp_elim
  exact le_antisymm (bind _ _ (fun z => labeledRowValue_eq_mem training n H X Y z hH))
    (bind _ _ (fun z => (labeledRowValue_eq_mem training n H X Y z hH).symm))

#print axioms iidObservationCoordinates_eq_lookup
#print axioms iidStageReadoutFormula_realize_checked

end A4CH

