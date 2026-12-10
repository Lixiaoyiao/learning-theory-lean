import A4CHNamedBayesCylinderGeometry

/-! Reindex actual finite iid tuple cylinders into the split training
and test coordinates. Right-nested tuples use the existing model names. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedIidCylinder_exists_tuple {D : B} (r : ℕ) (E : Fin r → bSet B) (z : bSet B)
    (hz : D ≤ z ∈ᴮ namedIidCylinder r E) :
    ∃ a : Fin r → bSet B, (∀ i, D ≤ a i ∈ᴮ E i) ∧ D ≤ z =ᴮ atomicTupleName r a := by
  induction r generalizing z with
  | zero =>
    let a (i : Fin 0) : bSet B := Fin.elim0 i
    have he : D ≤ (∅ : bSet B) =ᴮ z := bSet.eq_of_mem_singleton hz
    exact ⟨a,fun i => Fin.elim0 i,bSet.bv_symm he⟩
  | succ r ih =>
    obtain ⟨x,hx,y,hy,hxy⟩ := bSet.mem_prod_iff₂.mp hz
    obtain ⟨a,ha,he⟩ := ih (E ∘ Fin.succ) y hy
    refine ⟨Fin.cases x a,fun i => Fin.cases hx (fun j => ha j) i,?_⟩
    exact bSet.bv_trans hxy (bSet.pair_congr bSet.bv_refl he)

theorem atomicTupleName_component_eq_on (r : ℕ) (a c : Fin r → bSet B) (i : Fin r) :
    (atomicTupleName r a =ᴮ atomicTupleName r c) ≤ (a i =ᴮ c i) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    have h : (atomicTupleName (r+1) a =ᴮ atomicTupleName (r+1) c) ≤
        (a 0 =ᴮ c 0) ⊓ (atomicTupleName r (a ∘ Fin.succ) =ᴮ atomicTupleName r (c ∘ Fin.succ)) :=
      le_inf (bSet.pair_eq_pair_iff.mp le_rfl).1 (bSet.pair_eq_pair_iff.mp le_rfl).2
    exact Fin.cases (h.trans inf_le_left) (fun j => h.trans (inf_le_right.trans (ih _ _ j))) i

theorem namedIidCylinder_subset_mono {D : B} (r : ℕ) (A C : Fin r → bSet B)
    (h : ∀ i, D ≤ A i ⊆ᴮ C i) :
    D ≤ namedIidCylinder r A ⊆ᴮ namedIidCylinder r C := by
  apply namedEvent_subset_of_mem
  intro z
  let Δ := D ⊓ (z ∈ᴮ namedIidCylinder r A)
  obtain ⟨a,ha,he⟩ := namedIidCylinder_exists_tuple r A z (inf_le_right : Δ ≤ z ∈ᴮ namedIidCylinder r A)
  have hm : Δ ≤ atomicTupleName r a ∈ᴮ namedIidCylinder r C :=
    (le_iInf fun i => bSet.mem_of_mem_subset (inf_le_left.trans (h i)) (ha i)).trans_eq
      (namedIidCylinder_mem_tuple r C a).symm
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hm

def namedSplitTuple (r : ℕ) (a c : Fin r → bSet B) : bSet B :=
  bSet.pair (atomicTupleName r a) (atomicTupleName r c)

def namedSplitCarrier (r : ℕ) (S X : bSet B) : bSet B :=
  bSet.prod (namedIidCylinder r (fun _ => S)) (namedIidCylinder r (fun _ => X))

def namedSplitCylinderValue (r : ℕ) (E : Fin r → bSet B) (z : bSet B) : B :=
  ⨆ a : Fin r → bSet B, ⨆ c : Fin r → bSet B,
    (z =ᴮ namedSplitTuple r a c) ⊓ ⨅ i, bSet.pair (a i) (c i) ∈ᴮ E i

private theorem namedSplitCylinderValue_ext (r : ℕ) (E : Fin r → bSet B) :
    bSet.B_ext (namedSplitCylinderValue r E) := by
  unfold namedSplitCylinderValue
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const))

/-- Actual pullback of a cylinder from iid row tuples to the two
separately grouped coordinate tuples. -/
def namedSplitCylinder (r : ℕ) (Z : bSet B) (E : Fin r → bSet B) : bSet B :=
  bSet.subset.mk (u := Z) (fun i => namedSplitCylinderValue r E (Z.func i))

theorem namedSplitCylinder_mem (r : ℕ) (Z : bSet B) (E : Fin r → bSet B) (z : bSet B) :
    (z ∈ᴮ namedSplitCylinder r Z E) = (z ∈ᴮ Z) ⊓ namedSplitCylinderValue r E z :=
  comprehension_mem_value Z _ (namedSplitCylinderValue_ext r E) z

set_option maxHeartbeats 1200000 in
theorem namedSplitCylinder_mem_namedSplitTuple (r : ℕ) (Z : bSet B) (E a c : Fin r → bSet B) :
    (namedSplitTuple r a c ∈ᴮ namedSplitCylinder r Z E) =
      (namedSplitTuple r a c ∈ᴮ Z) ⊓ ⨅ i, bSet.pair (a i) (c i) ∈ᴮ E i := by
  rw [namedSplitCylinder_mem]
  apply le_antisymm
  · apply le_inf inf_le_left
    apply le_iInf
    intro i
    apply inf_le_right.trans
    unfold namedSplitCylinderValue
    apply iSup_le
    intro a'
    apply iSup_le
    intro c'
    let D := (namedSplitTuple r a c =ᴮ namedSplitTuple r a' c') ⊓ ⨅ k, bSet.pair (a' k) (c' k) ∈ᴮ E k
    change D ≤ _
    have h : (namedSplitTuple r a c =ᴮ namedSplitTuple r a' c') ≤
        (atomicTupleName r a =ᴮ atomicTupleName r a') ⊓ (atomicTupleName r c =ᴮ atomicTupleName r c') :=
      le_inf (bSet.pair_eq_pair_iff.mp le_rfl).1 (bSet.pair_eq_pair_iff.mp le_rfl).2
    have ha : D ≤ a i =ᴮ a' i := inf_le_left.trans (h.trans (inf_le_left.trans (atomicTupleName_component_eq_on r a a' i)))
    have hc : D ≤ c i =ᴮ c' i := inf_le_left.trans (h.trans (inf_le_right.trans (atomicTupleName_component_eq_on r c c' i)))
    exact bSet.mem_congr (bSet.bv_symm (bSet.pair_congr ha hc)) bSet.bv_refl
      (inf_le_right.trans (iInf_le _ i))
  · exact le_inf inf_le_left (le_iSup_of_le a (le_iSup_of_le c (le_inf bSet.bv_refl inf_le_right)))

set_option maxHeartbeats 1800000 in
/-- Reindexing a tuple cylinder whose coordinate factors are rectangles
gives exactly one rectangle of the separate training and test cylinder
events. This equality includes mixed Boolean-model sample names. -/
theorem namedSplitCylinder_rectangles {Γ : B} (r : ℕ) (S X : bSet B)
    (A C : Fin r → bSet B) (hA : ∀ i, Γ ≤ A i ⊆ᴮ S) (hC : ∀ i, Γ ≤ C i ⊆ᴮ X) :
    Γ ≤ namedSplitCylinder r (namedSplitCarrier r S X) (fun i => bSet.prod (A i) (C i)) =ᴮ
      bSet.prod (namedIidCylinder r A) (namedIidCylinder r C) := by
  let Z := namedSplitCarrier r S X
  let W := bSet.prod (namedIidCylinder r A) (namedIidCylinder r C)
  let E (i : Fin r) := bSet.prod (A i) (C i)
  apply namedEvent_eq_of_mem
  intro z
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [namedSplitCylinder_mem,← inf_assoc,namedSplitCylinderValue,inf_iSup_eq']
    apply iSup_le
    intro a
    rw [inf_iSup_eq']
    apply iSup_le
    intro c
    let D := (Γ ⊓ (z ∈ᴮ Z)) ⊓
      ((z =ᴮ namedSplitTuple r a c) ⊓ ⨅ i, bSet.pair (a i) (c i) ∈ᴮ E i)
    have hPair (i : Fin r) : D ≤ bSet.pair (a i) (c i) ∈ᴮ bSet.prod (A i) (C i) :=
      inf_le_right.trans (inf_le_right.trans (iInf_le _ i))
    have ha : D ≤ atomicTupleName r a ∈ᴮ namedIidCylinder r A :=
      (le_iInf fun i => bSet.mem_left_of_prod_mem (hPair i)).trans_eq (namedIidCylinder_mem_tuple r A a).symm
    have hc : D ≤ atomicTupleName r c ∈ᴮ namedIidCylinder r C :=
      (le_iInf fun i => bSet.mem_right_of_prod_mem (hPair i)).trans_eq (namedIidCylinder_mem_tuple r C c).symm
    exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans inf_le_left)) bSet.bv_refl (bSet.prod_mem ha hc)
  · let D := Γ ⊓ (z ∈ᴮ W)
    have hD : D ≤ Γ := inf_le_left
    obtain ⟨a',ha',c',hc',hPair⟩ := bSet.mem_prod_iff₂.mp (inf_le_right : D ≤ z ∈ᴮ W)
    obtain ⟨a,ha,he⟩ := namedIidCylinder_exists_tuple r A a' ha'
    obtain ⟨c,hc,hf⟩ := namedIidCylinder_exists_tuple r C c' hc'
    have hAs : D ≤ a' ∈ᴮ namedIidCylinder r (fun _ => S) := bSet.mem_of_mem_subset
      (namedIidCylinder_subset_mono r A _ (fun i => hD.trans (hA i))) ha'
    have hCs : D ≤ c' ∈ᴮ namedIidCylinder r (fun _ => X) := bSet.mem_of_mem_subset
      (namedIidCylinder_subset_mono r C _ (fun i => hD.trans (hC i))) hc'
    have hZ : D ≤ z ∈ᴮ Z := bSet.mem_congr (bSet.bv_symm hPair) bSet.bv_refl (bSet.prod_mem hAs hCs)
    have hEq : D ≤ z =ᴮ namedSplitTuple r a c := bSet.bv_trans hPair (bSet.pair_congr he hf)
    refine le_inf hD ?_
    rw [namedSplitCylinder_mem]
    exact le_inf hZ (le_iSup_of_le a (le_iSup_of_le c (le_inf hEq (le_iInf (fun i => bSet.prod_mem (ha i) (hc i))))))

#print axioms namedIidCylinder_exists_tuple
#print axioms namedSplitCylinder_mem_namedSplitTuple
#print axioms namedSplitCylinder_rectangles

end A4CH
