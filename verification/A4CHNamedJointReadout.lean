import A4CHNamedTargetApplication

/-! The actual joint label graph is determined by the test record and
the target. The common lift can also retain only the training record. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def jointReadoutValue (training : Bool) (g k y : bSet B) : B :=
  ⨆ f : bSet B, ⨆ s : bSet B, ⨆ x : bSet B, (k =ᴮ bSet.pair f (bSet.pair s x)) ⊓
    (bSet.pair (bSet.pair f (if training then s else x)) y ∈ᴮ g)

private theorem jointReadoutValue_key_ext (training : Bool) (g y : bSet B) :
    bSet.B_ext (fun k => jointReadoutValue training g k y) := by
  unfold jointReadoutValue
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)))

private theorem jointReadoutValue_out_ext (training : Bool) (g k : bSet B) :
    bSet.B_ext (jointReadoutValue training g k) := by
  unfold jointReadoutValue
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)))

private theorem jointReadoutValue_pair (training : Bool) (g f s x y : bSet B) :
    jointReadoutValue training g (bSet.pair f (bSet.pair s x)) y =
      (bSet.pair (bSet.pair f (if training then s else x)) y ∈ᴮ g) := by
  unfold jointReadoutValue
  apply le_antisymm _ (le_iSup_of_le f (le_iSup_of_le s (le_iSup_of_le x (le_inf bSet.bv_refl le_rfl))))
  apply iSup_le
  intro f'
  apply iSup_le
  intro s'
  apply iSup_le
  intro x'
  let D := (bSet.pair f (bSet.pair s x) =ᴮ bSet.pair f' (bSet.pair s' x')) ⊓
    (bSet.pair (bSet.pair f' (if training then s' else x')) y ∈ᴮ g)
  have he := bSet.pair_eq_pair_iff.mp (inf_le_left : D ≤ bSet.pair f (bSet.pair s x) =ᴮ bSet.pair f' (bSet.pair s' x'))
  have hpair := bSet.pair_eq_pair_iff.mp he.2
  have hSelected : D ≤ (if training then s else x) =ᴮ (if training then s' else x') := by
    cases training
    · exact hpair.2
    · exact hpair.1
  exact bSet.mem_congr (bSet.bv_symm (bSet.pair_congr (bSet.pair_congr he.1 hSelected) bSet.bv_refl))
    bSet.bv_refl inf_le_right

/-- Lift a graph on target and training pairs or target and testing
pairs to the full experiment. -/
def namedJointReadoutGraph (training : Bool) (T S X Y g : bSet B) : bSet B :=
  namedGraphOfValues (bSet.prod T (bSet.prod S X)) Y (jointReadoutValue training g)

theorem namedJointReadoutGraph_lookup (training : Bool) (T S X Y g f s x y : bSet B) :
    (bSet.pair (bSet.pair f (bSet.pair s x)) y ∈ᴮ namedJointReadoutGraph training T S X Y g) =
      ((bSet.pair f (bSet.pair s x) ∈ᴮ bSet.prod T (bSet.prod S X)) ⊓ (y ∈ᴮ Y)) ⊓
        (bSet.pair (bSet.pair f (if training then s else x)) y ∈ᴮ g) := by
  rw [namedJointReadoutGraph, namedGraphOfValues_mem _ _ _ (jointReadoutValue_key_ext training g)
    (jointReadoutValue_out_ext training g), jointReadoutValue_pair]

set_option maxHeartbeats 1200000 in
theorem namedJointReadoutGraph_is_function {Γ : B} (training : Bool) (T S X Y g : bSet B)
    (hg : Γ ≤ bSet.is_function (bSet.prod T (if training then S else X)) Y g) :
    Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y (namedJointReadoutGraph training T S X Y g) := by
  apply namedGraphOfValues_is_function _ _ _ (jointReadoutValue_key_ext training g) (jointReadoutValue_out_ext training g)
  · intro k
    let D := Γ ⊓ (k ∈ᴮ bSet.prod T (bSet.prod S X))
    obtain ⟨f,hf,v,hv,he⟩ := bSet.mem_prod_iff₂.mp (inf_le_right : D ≤ k ∈ᴮ bSet.prod T (bSet.prod S X))
    obtain ⟨s,hs,x,hx,hv'⟩ := bSet.mem_prod_iff₂.mp hv
    have hEq : D ≤ k =ᴮ bSet.pair f (bSet.pair s x) := bSet.bv_trans he (bSet.pair_congr bSet.bv_refl hv')
    have hsx : D ≤ (if training then s else x) ∈ᴮ (if training then S else X) := by
      cases training
      · exact hx
      · exact hs
    obtain ⟨y,hy,hEval⟩ := namedFunction_value_exists (inf_le_left.trans hg) (bSet.prod_mem hf hsx)
    exact le_iSup_of_le y (le_inf hy (le_iSup_of_le f (le_iSup_of_le s (le_iSup_of_le x (le_inf hEq hEval)))))
  · intro D k y z hD hk hy hz
    obtain ⟨f,_,v,hv,he⟩ := bSet.mem_prod_iff₂.mp hk
    obtain ⟨s,_,x,_,hv'⟩ := bSet.mem_prod_iff₂.mp hv
    have hEq : D ≤ k =ᴮ bSet.pair f (bSet.pair s x) := bSet.bv_trans he (bSet.pair_congr bSet.bv_refl hv')
    have hout (a : bSet B) (h : D ≤ jointReadoutValue training g k a) :
        D ≤ bSet.pair (bSet.pair f (if training then s else x)) a ∈ᴮ g :=
      ((le_inf hEq h).trans (jointReadoutValue_key_ext training g a k (bSet.pair f (bSet.pair s x)))).trans_eq
        (jointReadoutValue_pair training g f s x a)
    exact bSet.eq_of_is_func_of_eq (hD.trans (hg.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl (hout y hy) (hout z hz)

/-- The actual label graph evaluates the target at the test record. -/
def namedJointLabelGraph (T S X Y : bSet B) : bSet B :=
  namedJointReadoutGraph false T S X Y (namedTargetApplicationGraph T X Y)

theorem namedJointLabelGraph_is_function {Γ : B} (T S X Y : bSet B)
    (hT : Γ ≤ T ⊆ᴮ bSet.functions X Y) :
    Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y (namedJointLabelGraph T S X Y) :=
  namedJointReadoutGraph_is_function false T S X Y _ (namedTargetApplicationGraph_is_function T X Y hT)

theorem namedJointLabelGraph_test_only (T S X Y f s x y : bSet B) :
    (bSet.pair (bSet.pair f (bSet.pair s x)) y ∈ᴮ namedJointLabelGraph T S X Y) ≤
      bSet.pair x y ∈ᴮ f := by
  rw [namedJointLabelGraph,namedJointReadoutGraph_lookup]
  exact inf_le_right.trans ((namedTargetApplicationGraph_lookup T X Y f x y).le.trans inf_le_right)

/-- The label identity used by the single-task learner holds at every
actual named training record. -/
theorem namedJointLabelGraph_hLabelEq {G : B} (T S X Y f s : bSet B) :
    G ⊓ (s ∈ᴮ S) ≤ ⨅ x : bSet B, ⨅ y : bSet B,
      (bSet.pair (bSet.pair f (bSet.pair s x)) y ∈ᴮ namedJointLabelGraph T S X Y) ⟹
        (bSet.pair x y ∈ᴮ f) :=
  le_iInf fun x => le_iInf fun y => deduction.mp
    (inf_le_right.trans (namedJointLabelGraph_test_only T S X Y f s x y))

theorem namedJointLabelGraph_evaluates {D : B} (T S X Y f s x y : bSet B)
    (hf : D ≤ f ∈ᴮ T) (hs : D ≤ s ∈ᴮ S) (hx : D ≤ x ∈ᴮ X) (hy : D ≤ y ∈ᴮ Y)
    (he : D ≤ bSet.pair x y ∈ᴮ f) :
    D ≤ bSet.pair (bSet.pair f (bSet.pair s x)) y ∈ᴮ namedJointLabelGraph T S X Y := by
  rw [namedJointLabelGraph,namedJointReadoutGraph_lookup]
  exact le_inf (le_inf (bSet.prod_mem hf (bSet.prod_mem hs hx)) hy)
    ((le_inf (le_inf (bSet.prod_mem hf hx) hy) he).trans_eq (namedTargetApplicationGraph_lookup T X Y f x y).symm)

#print axioms namedJointLabelGraph_is_function
#print axioms namedJointLabelGraph_evaluates
#print axioms namedJointLabelGraph_hLabelEq

end A4CH
