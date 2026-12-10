import A4CHNamedGraphOfValues
import A4CHNamedIidSplitGraphReadings
import A4CHNamedIidSigmaStep

/-! The actual product readout evaluates each component, then returns
the tuple of its values. Keys group training and test records separately. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem splitProduct_tuple_congr {D : B} (r : ℕ) (a b : Fin r → bSet B)
    (h : ∀ i, D ≤ a i =ᴮ b i) : D ≤ atomicTupleName r a =ᴮ atomicTupleName r b := by
  induction r with
  | zero => exact bSet.bv_refl
  | succ r ih => exact bSet.pair_congr (h 0) (ih _ _ (fun i => h i.succ))

private abbrev splitReadoutKey (r : ℕ) (t a c : Fin r → bSet B) : bSet B :=
  bSet.pair (atomicTupleName r t) (namedSplitTuple r a c)

private def splitProductReadoutValue (r : ℕ) (g key y : bSet B) : B :=
  ⨆ t : Fin r → bSet B, ⨆ a : Fin r → bSet B, ⨆ c : Fin r → bSet B, ⨆ v : Fin r → bSet B,
    (key =ᴮ splitReadoutKey r t a c) ⊓ ((y =ᴮ atomicTupleName r v) ⊓
      ⨅ i, bSet.pair (bSet.pair (t i) (bSet.pair (a i) (c i))) (v i) ∈ᴮ g)

private theorem splitProductReadoutValue_key_ext (r : ℕ) (g y : bSet B) :
    bSet.B_ext (fun k => splitProductReadoutValue r g k y) := by
  unfold splitProductReadoutValue
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const))))

private theorem splitProductReadoutValue_out_ext (r : ℕ) (g k : bSet B) :
    bSet.B_ext (splitProductReadoutValue r g k) := by
  unfold splitProductReadoutValue
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)))))

/-- The genuine split-product graph on named target, training and test
tuples, with the iid tuple of labels or observations as codomain. -/
def namedSplitProductReadoutGraph (r : ℕ) (T S X Y g : bSet B) : bSet B :=
  namedGraphOfValues (bSet.prod (namedIidCarrier r T) (namedSplitCarrier r S X))
    (namedIidCarrier r Y) (splitProductReadoutValue r g)

private theorem splitProductReadoutValue_has_value {D : B} (r : ℕ) (g key : bSet B)
    (t a c v : Fin r → bSet B) (hk : D ≤ key =ᴮ splitReadoutKey r t a c)
    (h : ∀ i, D ≤ bSet.pair (bSet.pair (t i) (bSet.pair (a i) (c i))) (v i) ∈ᴮ g) :
    D ≤ splitProductReadoutValue r g key (atomicTupleName r v) :=
  le_iSup_of_le t (le_iSup_of_le a (le_iSup_of_le c (le_iSup_of_le v
    (le_inf hk (le_inf bSet.bv_refl (le_iInf h))))))

set_option maxHeartbeats 1700000 in
private theorem splitProductReadoutValue_eq_known {D : B} (r : ℕ) (g key y : bSet B)
    (t a c v : Fin r → bSet B) (hk : D ≤ key =ᴮ splitReadoutKey r t a c)
    (hFun : D ≤ bSet.is_func g)
    (h : ∀ i, D ≤ bSet.pair (bSet.pair (t i) (bSet.pair (a i) (c i))) (v i) ∈ᴮ g) :
    D ⊓ splitProductReadoutValue r g key y ≤ y =ᴮ atomicTupleName r v := by
  unfold splitProductReadoutValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro t'
  rw [inf_iSup_eq']
  apply iSup_le
  intro a'
  rw [inf_iSup_eq']
  apply iSup_le
  intro c'
  rw [inf_iSup_eq']
  apply iSup_le
  intro v'
  let P := (key =ᴮ splitReadoutKey r t' a' c') ⊓ ((y =ᴮ atomicTupleName r v') ⊓
    ⨅ i, bSet.pair (bSet.pair (t' i) (bSet.pair (a' i) (c' i))) (v' i) ∈ᴮ g)
  let L := D ⊓ P
  have hEq : L ≤ splitReadoutKey r t' a' c' =ᴮ splitReadoutKey r t a c :=
    bSet.bv_trans (bSet.bv_symm (inf_le_right.trans inf_le_left)) (inf_le_left.trans hk)
  have hE := bSet.pair_eq_pair_iff.mp hEq
  have hSplit := bSet.pair_eq_pair_iff.mp hE.2
  have hV (i : Fin r) : L ≤ v' i =ᴮ v i := by
    have ht := hE.1.trans (atomicTupleName_component_eq_on r t' t i)
    have ha := hSplit.1.trans (atomicTupleName_component_eq_on r a' a i)
    have hc := hSplit.2.trans (atomicTupleName_component_eq_on r c' c i)
    exact bSet.eq_of_is_func_of_eq (inf_le_left.trans hFun)
      (bSet.pair_congr ht (bSet.pair_congr ha hc))
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ i))))
      (inf_le_left.trans (h i))
  exact bSet.bv_trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
    (splitProduct_tuple_congr r v' v hV)

set_option maxHeartbeats 1450000 in
private theorem splitProductReadout_choices {Γ D : B} (r : ℕ) (T S X Y g key : bSet B)
    (hg : Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y g)
    (hD : D ≤ Γ) (hk : D ≤ key ∈ᴮ bSet.prod (namedIidCarrier r T) (namedSplitCarrier r S X)) :
    ∃ t a c v : Fin r → bSet B,
      (D ≤ key =ᴮ splitReadoutKey r t a c) ∧ (∀ i, D ≤ v i ∈ᴮ Y) ∧
        ∀ i, D ≤ bSet.pair (bSet.pair (t i) (bSet.pair (a i) (c i))) (v i) ∈ᴮ g := by
  obtain ⟨t',ht',z,hz,he⟩ := bSet.mem_prod_iff₂.mp hk
  obtain ⟨a',ha',c',hc',hz'⟩ := bSet.mem_prod_iff₂.mp hz
  obtain ⟨t,ht,htEq⟩ := namedIidCylinder_exists_tuple r (fun _ => T) t' ht'
  obtain ⟨a,ha,haEq⟩ := namedIidCylinder_exists_tuple r (fun _ => S) a' ha'
  obtain ⟨c,hc,hcEq⟩ := namedIidCylinder_exists_tuple r (fun _ => X) c' hc'
  have hPair : D ≤ key =ᴮ splitReadoutKey r t a c :=
    bSet.bv_trans he (bSet.pair_congr htEq (bSet.bv_trans hz' (bSet.pair_congr haEq hcEq)))
  choose v hv hEval using fun i : Fin r => namedFunction_value_exists (hD.trans hg)
    (bSet.prod_mem (ht i) (bSet.prod_mem (ha i) (hc i)))
  exact ⟨t,a,c,v,hPair,hv,hEval⟩

set_option maxHeartbeats 1200000 in
theorem namedSplitProductReadoutGraph_is_function {Γ : B} (r : ℕ) (T S X Y g : bSet B)
    (hg : Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y g) :
    Γ ≤ bSet.is_function (bSet.prod (namedIidCarrier r T) (namedSplitCarrier r S X))
      (namedIidCarrier r Y) (namedSplitProductReadoutGraph r T S X Y g) := by
  apply namedGraphOfValues_is_function _ _ _ (splitProductReadoutValue_key_ext r g) (splitProductReadoutValue_out_ext r g)
  · intro key
    let D := Γ ⊓ (key ∈ᴮ bSet.prod (namedIidCarrier r T) (namedSplitCarrier r S X))
    obtain ⟨t,a,c,v,hk,hv,h⟩ := splitProductReadout_choices r T S X Y g key hg (inf_le_left : D ≤ Γ) inf_le_right
    have hMem : D ≤ atomicTupleName r v ∈ᴮ namedIidCarrier r Y :=
      (le_iInf hv).trans_eq (namedIidCylinder_mem_tuple r (fun _ => Y) v).symm
    exact le_iSup_of_le (atomicTupleName r v) (le_inf hMem (splitProductReadoutValue_has_value r g key t a c v hk h))
  · intro D key y z hD hk hy hz
    obtain ⟨t,a,c,v,hk,_,h⟩ := splitProductReadout_choices r T S X Y g key hg hD hk
    have hFun : D ≤ bSet.is_func g := hD.trans (hg.trans (inf_le_left.trans inf_le_left))
    exact bSet.bv_trans ((le_inf le_rfl hy).trans (splitProductReadoutValue_eq_known r g key y t a c v hk hFun h))
      (bSet.bv_symm ((le_inf le_rfl hz).trans (splitProductReadoutValue_eq_known r g key z t a c v hk hFun h)))

set_option maxHeartbeats 1150000 in
/-- Actual lookup of the product graph evaluates the base graph
coordinate by coordinate, including mixed component names. -/
theorem namedSplitProductReadoutGraph_evaluates {D : B} (r : ℕ) (T S X Y g : bSet B)
    (t a c v : Fin r → bSet B)
    (hFun : D ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y g)
    (h : ∀ i, D ≤ bSet.pair (bSet.pair (t i) (bSet.pair (a i) (c i))) (v i) ∈ᴮ g) :
    D ≤ bSet.pair (splitReadoutKey r t a c) (atomicTupleName r v) ∈ᴮ namedSplitProductReadoutGraph r T S X Y g := by
  have hPair (i : Fin r) : D ≤ bSet.pair (bSet.pair (t i) (bSet.pair (a i) (c i))) (v i) ∈ᴮ
      bSet.prod (bSet.prod T (bSet.prod S X)) Y :=
    bSet.mem_of_mem_subset (hFun.trans inf_le_right) (h i)
  have hKey (i : Fin r) : D ≤ bSet.pair (t i) (bSet.pair (a i) (c i)) ∈ᴮ bSet.prod T (bSet.prod S X) :=
    bSet.mem_left_of_prod_mem (hPair i)
  have hSX (i : Fin r) : D ≤ bSet.pair (a i) (c i) ∈ᴮ bSet.prod S X :=
    bSet.mem_right_of_prod_mem (hKey i)
  have ht : D ≤ atomicTupleName r t ∈ᴮ namedIidCarrier r T :=
    (le_iInf fun i => bSet.mem_left_of_prod_mem (hKey i)).trans_eq (namedIidCylinder_mem_tuple r _ _).symm
  have hs : D ≤ atomicTupleName r a ∈ᴮ namedIidCarrier r S :=
    (le_iInf fun i => bSet.mem_left_of_prod_mem (hSX i)).trans_eq (namedIidCylinder_mem_tuple r _ _).symm
  have hx : D ≤ atomicTupleName r c ∈ᴮ namedIidCarrier r X :=
    (le_iInf fun i => bSet.mem_right_of_prod_mem (hSX i)).trans_eq (namedIidCylinder_mem_tuple r _ _).symm
  have hv : D ≤ atomicTupleName r v ∈ᴮ namedIidCarrier r Y :=
    (le_iInf fun i => bSet.mem_right_of_prod_mem (hPair i)).trans_eq (namedIidCylinder_mem_tuple r _ _).symm
  rw [namedSplitProductReadoutGraph,namedGraphOfValues_mem _ _ _
    (splitProductReadoutValue_key_ext r g) (splitProductReadoutValue_out_ext r g)]
  exact le_inf (le_inf (bSet.prod_mem ht (bSet.prod_mem hs hx)) hv)
    (splitProductReadoutValue_has_value r g _ t a c v bSet.bv_refl h)

theorem namedSplitProductReadoutGraph_compatibility {Γ : B} {Θ : Type} (r : ℕ)
    (T S X Y g : bSet B) (t : Θ → bSet B)
    (hFun : Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y g) :
    NamedSplitProductLookup Γ r g (namedSplitProductReadoutGraph r T S X Y g) t := by
  intro a c θ v
  exact namedSplitProductReadoutGraph_evaluates r T S X Y g (fun i => t (θ i)) a c v (inf_le_left.trans hFun)
    (fun i => inf_le_right.trans (iInf_le _ i))

#print axioms namedSplitProductReadoutGraph_is_function
#print axioms namedSplitProductReadoutGraph_compatibility

end A4CH
