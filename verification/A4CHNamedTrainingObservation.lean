import A4CHNamedJointReadout
import A4CHNamedTrainingGraphSingleton
import A4CHAtomicFibreSuccessBridge

/-! The observation of a finite named training recording is the
literal finite array of the target's labels on that record. -/

open A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def trainingObservationValue (n : ℕ) (key y : bSet B) : B :=
  ⨆ f : bSet B, ⨆ a : Fin n → bSet B, ⨆ b : Fin n → bSet B,
    (key =ᴮ bSet.pair f (namedTrainingArrayGraph a)) ⊓
      ((y =ᴮ namedTrainingArrayGraph b) ⊓ ⨅ i, bSet.pair (a i) (b i) ∈ᴮ f)

private theorem trainingObservationValue_key_ext (n : ℕ) (y : bSet B) :
    bSet.B_ext (fun k => trainingObservationValue n k y) := by
  unfold trainingObservationValue
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)))

private theorem trainingObservationValue_out_ext (n : ℕ) (k : bSet B) :
    bSet.B_ext (trainingObservationValue n k) := by
  unfold trainingObservationValue
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const))))

/-- Actual observation graph on a target and the finite training record. -/
def namedTrainingObservationGraph (n : ℕ) (T X Y : bSet B) : bSet B :=
  namedGraphOfValues (bSet.prod T (namedIidTrainingTuple X n)) (namedIidTrainingTuple Y n)
    (trainingObservationValue n)

private theorem namedTrainingObservation_choices {Γ D : B} (n : ℕ) (T X Y k : bSet B)
    (hT : Γ ≤ T ⊆ᴮ bSet.functions X Y) (hD : D ≤ Γ)
    (hk : D ≤ k ∈ᴮ bSet.prod T (namedIidTrainingTuple X n)) :
    ∃ f : bSet B, ∃ a b : Fin n → bSet B,
      (D ≤ k =ᴮ bSet.pair f (namedTrainingArrayGraph a)) ∧
        (D ≤ bSet.is_func f) ∧
          (∀ i, D ≤ b i ∈ᴮ Y) ∧ (∀ i, D ≤ bSet.pair (a i) (b i) ∈ᴮ f) := by
  obtain ⟨f,hf,s,hs,he⟩ := bSet.mem_prod_iff₂.mp hk
  obtain ⟨a,ha,hsEq⟩ := namedTrainingArrayGraph_exists hs
  have hF : D ≤ bSet.is_function X Y f :=
    bSet.mem_functions_iff.mp (bSet.mem_of_mem_subset (hD.trans hT) hf)
  choose b hb hApp using fun i => namedFunction_value_exists hF (ha i)
  exact ⟨f,a,b,bSet.bv_trans he (bSet.pair_congr bSet.bv_refl hsEq),
    hF.trans (inf_le_left.trans inf_le_left),hb,hApp⟩

set_option maxHeartbeats 1500000 in
private theorem trainingObservationValue_eq_known {D : B} (n : ℕ) (k f y : bSet B) (a b : Fin n → bSet B)
    (hKey : D ≤ k =ᴮ bSet.pair f (namedTrainingArrayGraph a))
    (hFunc : D ≤ bSet.is_func f) (hApp : ∀ i, D ≤ bSet.pair (a i) (b i) ∈ᴮ f) :
    D ⊓ trainingObservationValue n k y ≤ y =ᴮ namedTrainingArrayGraph b := by
  unfold trainingObservationValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro f'
  rw [inf_iSup_eq']
  apply iSup_le
  intro a'
  rw [inf_iSup_eq']
  apply iSup_le
  intro b'
  let A := (k =ᴮ bSet.pair f' (namedTrainingArrayGraph a')) ⊓
    ((y =ᴮ namedTrainingArrayGraph b') ⊓ ⨅ i, bSet.pair (a' i) (b' i) ∈ᴮ f')
  let H := D ⊓ A
  have he : H ≤ bSet.pair f (namedTrainingArrayGraph a) =ᴮ bSet.pair f' (namedTrainingArrayGraph a') :=
    bSet.bv_trans (bSet.bv_symm (inf_le_left.trans hKey))
      (inf_le_right.trans inf_le_left)
  have hF := bSet.pair_eq_pair_iff.mp he
  have hEq (i : Fin n) : H ≤ b' i =ᴮ b i := by
    have hTo : H ≤ bSet.pair (a' i) (b' i) ∈ᴮ f :=
      bSet.mem_congr bSet.bv_refl (bSet.bv_symm hF.1) (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ i))))
    exact bSet.eq_of_is_func_of_eq (inf_le_left.trans hFunc)
      (bSet.bv_symm (hF.2.trans (namedTrainingArrayGraph_component_eq a a' i))) hTo (inf_le_left.trans (hApp i))
  exact bSet.bv_trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
    (namedTrainingArrayGraph_congr b' b hEq)

set_option maxHeartbeats 1250000 in
theorem namedTrainingObservationGraph_is_function {Γ : B} (n : ℕ) (T X Y : bSet B)
    (hT : Γ ≤ T ⊆ᴮ bSet.functions X Y) :
    Γ ≤ bSet.is_function (bSet.prod T (namedIidTrainingTuple X n)) (namedIidTrainingTuple Y n)
      (namedTrainingObservationGraph n T X Y) := by
  apply namedGraphOfValues_is_function _ _ _ (trainingObservationValue_key_ext n) (trainingObservationValue_out_ext n)
  · intro k
    let D := Γ ⊓ (k ∈ᴮ bSet.prod T (namedIidTrainingTuple X n))
    obtain ⟨f,a,b,hKey,_,hb,hApp⟩ :=
      namedTrainingObservation_choices n T X Y k hT (inf_le_left : D ≤ Γ) inf_le_right
    refine le_iSup_of_le (namedTrainingArrayGraph b) (le_inf (namedTrainingArrayGraph_typed b hb) ?_)
    exact le_iSup_of_le f (le_iSup_of_le a (le_iSup_of_le b (le_inf hKey (le_inf bSet.bv_refl (le_iInf hApp)))))
  · intro D k y z hD hk hy hz
    obtain ⟨f,a,b,hKey,hFun,_,hApp⟩ := namedTrainingObservation_choices n T X Y k hT hD hk
    exact bSet.bv_trans ((le_inf le_rfl hy).trans (trainingObservationValue_eq_known n k f y a b hKey hFun hApp))
      (bSet.bv_symm ((le_inf le_rfl hz).trans (trainingObservationValue_eq_known n k f z a b hKey hFun hApp)))

/-- Evaluate the observation at a supplied, typed training array. -/
theorem namedTrainingObservationGraph_evaluates {D : B} (n : ℕ) (T X Y f s : bSet B) (a b : Fin n → bSet B)
    (hf : D ≤ f ∈ᴮ T) (hs : D ≤ s ∈ᴮ namedIidTrainingTuple X n)
    (hsEq : D ≤ s =ᴮ namedTrainingArrayGraph a)
    (hb : ∀ i, D ≤ b i ∈ᴮ Y) (hApp : ∀ i, D ≤ bSet.pair (a i) (b i) ∈ᴮ f) :
    D ≤ bSet.pair (bSet.pair f s) (namedTrainingArrayGraph b) ∈ᴮ namedTrainingObservationGraph n T X Y := by
  rw [namedTrainingObservationGraph, namedGraphOfValues_mem _ _ _ (trainingObservationValue_key_ext n) (trainingObservationValue_out_ext n)]
  refine le_inf (le_inf (bSet.prod_mem hf hs) (namedTrainingArrayGraph_typed b hb)) ?_
  exact le_iSup_of_le f (le_iSup_of_le a (le_iSup_of_le b (le_inf (bSet.pair_congr bSet.bv_refl hsEq)
    (le_inf bSet.bv_refl (le_iInf hApp)))))

/-- Actual observation after joining the training and test records. -/
def namedJointObservationGraph (n : ℕ) (T X Y : bSet B) : bSet B :=
  namedJointReadoutGraph true T (namedIidTrainingTuple X n) X (namedIidTrainingTuple Y n)
    (namedTrainingObservationGraph n T X Y)

theorem namedJointObservationGraph_is_function {Γ : B} (n : ℕ) (T X Y : bSet B)
    (hT : Γ ≤ T ⊆ᴮ bSet.functions X Y) :
    Γ ≤ bSet.is_function (bSet.prod T (bSet.prod (namedIidTrainingTuple X n) X)) (namedIidTrainingTuple Y n)
      (namedJointObservationGraph n T X Y) :=
  namedJointReadoutGraph_is_function true T (namedIidTrainingTuple X n) X (namedIidTrainingTuple Y n) _
    (namedTrainingObservationGraph_is_function n T X Y hT)

/-- The joint observation's fixed-training constancy premise, in the
literal form used by the test-first single-task lower and upper proofs. -/
theorem namedJointObservationGraph_hConst {Γ : B} (n : ℕ) (T X Y f s : bSet B)
    (hT : Γ ≤ T ⊆ᴮ bSet.functions X Y) (hf : Γ ≤ f ∈ᴮ T) :
    Γ ⊓ (s ∈ᴮ namedIidTrainingTuple X n) ≤ ⨆ a : bSet B, (a ∈ᴮ namedIidTrainingTuple Y n) ⊓
      ⨅ x : bSet B, (x ∈ᴮ X) ⟹ (bSet.pair (bSet.pair f (bSet.pair s x)) a ∈ᴮ namedJointObservationGraph n T X Y) := by
  let D := Γ ⊓ (s ∈ᴮ namedIidTrainingTuple X n)
  have hF := namedTrainingObservationGraph_is_function n T X Y hT
  obtain ⟨a,ha,hGraph⟩ := namedFunction_value_exists
    (inf_le_left.trans hF : D ≤ bSet.is_function (bSet.prod T (namedIidTrainingTuple X n))
      (namedIidTrainingTuple Y n) (namedTrainingObservationGraph n T X Y))
    (bSet.prod_mem (inf_le_left.trans hf) inf_le_right : D ≤ bSet.pair f s ∈ᴮ bSet.prod T (namedIidTrainingTuple X n))
  refine le_iSup_of_le a (le_inf ha (le_iInf fun x => ?_))
  rw [← deduction,namedJointObservationGraph,namedJointReadoutGraph_lookup]
  exact le_inf
    (le_inf (bSet.prod_mem (inf_le_left.trans (inf_le_left.trans hf))
      (bSet.prod_mem (inf_le_left.trans inf_le_right) inf_le_right)) (inf_le_left.trans ha))
    (inf_le_left.trans hGraph)

#print axioms namedTrainingObservationGraph_is_function
#print axioms namedJointObservationGraph_is_function
#print axioms namedJointObservationGraph_hConst

end A4CH
