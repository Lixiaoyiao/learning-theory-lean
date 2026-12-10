import A4CHNamedGraphOfValues
import A4CHNamedTrainingGraphSingleton

/-! The actual mutually inverse maps between right-nested tuples and
finite function graphs. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem atomicTupleName_congr_on {D : B} (n : ℕ) (a b : Fin n → bSet B)
    (h : ∀ i, D ≤ a i =ᴮ b i) : D ≤ atomicTupleName n a =ᴮ atomicTupleName n b := by
  induction n with
  | zero => exact bSet.bv_refl
  | succ n ih => exact bSet.pair_congr (h 0) (ih _ _ (fun i => h i.succ))

private def trainingRecordMapValue (n : ℕ) (z s : bSet B) : B :=
  ⨆ a : Fin n → bSet B, (z =ᴮ atomicTupleName n a) ⊓ (s =ᴮ namedTrainingArrayGraph a)

private theorem trainingRecordMapValue_left (n : ℕ) (s : bSet B) :
    bSet.B_ext (fun z => trainingRecordMapValue n z s) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)

private theorem trainingRecordMapValue_right (n : ℕ) (z : bSet B) :
    bSet.B_ext (trainingRecordMapValue n z) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)

/-- Send a right-nested record to the named graph of its coordinates. -/
def namedTrainingRecordMap (n : ℕ) (X : bSet B) : bSet B :=
  namedGraphOfValues (namedIidCarrier n X) (namedIidTrainingTuple X n) (trainingRecordMapValue n)

/-- Send a named finite graph to the right-nested record of its values. -/
def namedTrainingRecordInverse (n : ℕ) (X : bSet B) : bSet B :=
  namedGraphOfValues (namedIidTrainingTuple X n) (namedIidCarrier n X) (fun s z => trainingRecordMapValue n z s)

theorem namedTrainingRecordMap_inverse_lookup (n : ℕ) (X z s : bSet B) :
    (bSet.pair z s ∈ᴮ namedTrainingRecordMap n X) =
      (bSet.pair s z ∈ᴮ namedTrainingRecordInverse n X) := by
  rw [namedTrainingRecordMap,namedTrainingRecordInverse,
    namedGraphOfValues_mem _ _ _ (trainingRecordMapValue_left n) (trainingRecordMapValue_right n),
    namedGraphOfValues_mem _ _ _ (trainingRecordMapValue_right n) (trainingRecordMapValue_left n)]
  rw [inf_comm (z ∈ᴮ namedIidCarrier n X)]

theorem namedTrainingRecordMap_evaluates {D : B} (n : ℕ) (X : bSet B) (a : Fin n → bSet B)
    (ha : ∀ i, D ≤ a i ∈ᴮ X) :
    D ≤ bSet.pair (atomicTupleName n a) (namedTrainingArrayGraph a) ∈ᴮ namedTrainingRecordMap n X := by
  rw [namedTrainingRecordMap,namedGraphOfValues_mem _ _ _ (trainingRecordMapValue_left n)
    (trainingRecordMapValue_right n)]
  refine le_inf (le_inf ?_ (namedTrainingArrayGraph_typed a ha))
    (le_iSup_of_le a (le_inf bSet.bv_refl bSet.bv_refl))
  exact (le_iInf ha).trans_eq (namedIidCylinder_mem_tuple n (fun _ => X) a).symm

theorem namedTrainingRecordInverse_evaluates {D : B} (n : ℕ) (X : bSet B) (a : Fin n → bSet B)
    (ha : ∀ i, D ≤ a i ∈ᴮ X) :
    D ≤ bSet.pair (namedTrainingArrayGraph a) (atomicTupleName n a) ∈ᴮ namedTrainingRecordInverse n X :=
  (namedTrainingRecordMap_evaluates n X a ha).trans_eq (namedTrainingRecordMap_inverse_lookup n X _ _)

private theorem trainingRecordMap_eq_array {D : B} (n : ℕ) (z s : bSet B) (a : Fin n → bSet B)
    (ha : D ≤ z =ᴮ atomicTupleName n a) (hr : D ≤ trainingRecordMapValue n z s) :
    D ≤ s =ᴮ namedTrainingArrayGraph a := by
  refine (le_inf le_rfl hr).trans ?_
  unfold trainingRecordMapValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro b
  let E := D ⊓ ((z =ᴮ atomicTupleName n b) ⊓ (s =ᴮ namedTrainingArrayGraph b))
  have hEq : E ≤ atomicTupleName n a =ᴮ atomicTupleName n b :=
    bSet.bv_trans (bSet.bv_symm (inf_le_left.trans ha)) (inf_le_right.trans inf_le_left)
  exact bSet.bv_trans (inf_le_right.trans inf_le_right) (namedTrainingArrayGraph_congr b a
    (fun i => bSet.bv_symm (hEq.trans (atomicTupleName_component_eq_on n a b i))))

private theorem trainingRecordMap_eq_tuple {D : B} (n : ℕ) (z s : bSet B) (a : Fin n → bSet B)
    (ha : D ≤ s =ᴮ namedTrainingArrayGraph a) (hr : D ≤ trainingRecordMapValue n z s) :
    D ≤ z =ᴮ atomicTupleName n a := by
  refine (le_inf le_rfl hr).trans ?_
  unfold trainingRecordMapValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro b
  let E := D ⊓ ((z =ᴮ atomicTupleName n b) ⊓ (s =ᴮ namedTrainingArrayGraph b))
  have hEq : E ≤ namedTrainingArrayGraph b =ᴮ namedTrainingArrayGraph a :=
    bSet.bv_trans (bSet.bv_symm (inf_le_right.trans inf_le_right)) (inf_le_left.trans ha)
  exact bSet.bv_trans (inf_le_right.trans inf_le_left) (atomicTupleName_congr_on n b a
    (fun i => hEq.trans (namedTrainingArrayGraph_component_eq b a i)))

theorem namedTrainingRecordMap_is_function (n : ℕ) (X : bSet B) :
    (⊤ : B) ≤ bSet.is_function (namedIidCarrier n X) (namedIidTrainingTuple X n) (namedTrainingRecordMap n X) := by
  apply namedGraphOfValues_is_function _ _ _ (trainingRecordMapValue_left n) (trainingRecordMapValue_right n)
  · intro z
    obtain ⟨a,ha,he⟩ := namedIidCylinder_exists_tuple n (fun _ => X) z inf_le_right
    exact le_iSup_of_le (namedTrainingArrayGraph a) (le_inf (namedTrainingArrayGraph_typed a ha)
      (le_iSup_of_le a (le_inf he bSet.bv_refl)))
  · intro D z s w _ hz hs hw
    obtain ⟨a,_,he⟩ := namedIidCylinder_exists_tuple n (fun _ => X) z hz
    exact bSet.bv_trans (trainingRecordMap_eq_array n z s a he hs)
      (bSet.bv_symm (trainingRecordMap_eq_array n z w a he hw))

theorem namedTrainingRecordInverse_is_function (n : ℕ) (X : bSet B) :
    (⊤ : B) ≤ bSet.is_function (namedIidTrainingTuple X n) (namedIidCarrier n X) (namedTrainingRecordInverse n X) := by
  apply namedGraphOfValues_is_function _ _ _ (trainingRecordMapValue_right n) (trainingRecordMapValue_left n)
  · intro s
    obtain ⟨a,ha,he⟩ := namedTrainingArrayGraph_exists (show (⊤ : B) ⊓ (s ∈ᴮ namedIidTrainingTuple X n) ≤ _ from inf_le_right)
    exact le_iSup_of_le (atomicTupleName n a)
      (le_inf ((le_iInf ha).trans_eq (namedIidCylinder_mem_tuple n (fun _ => X) a).symm)
        (le_iSup_of_le a (le_inf bSet.bv_refl he)))
  · intro D s z w _ hs hz hw
    obtain ⟨a,_,he⟩ := namedTrainingArrayGraph_exists hs
    exact bSet.bv_trans (trainingRecordMap_eq_tuple n z s a he hz)
      (bSet.bv_symm (trainingRecordMap_eq_tuple n w s a he hw))

#print axioms namedTrainingRecordMap_is_function
#print axioms namedTrainingRecordInverse_is_function
#print axioms namedTrainingRecordMap_inverse_lookup

end A4CH