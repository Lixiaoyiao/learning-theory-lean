import A4CHNamedTrainingGraphMarginal

/-! Every named training point is a genuine finite graph of its
coordinates. Its singleton is the independent singleton cylinder. -/

open Lattice A4Borel A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 800000 in
theorem namedTrainingArrayGraph_exists {D : B} {n : ℕ} {X s : bSet B}
    (h : D ≤ s ∈ᴮ namedIidTrainingTuple X n) :
    ∃ v : Fin n → bSet B, (∀ i, D ≤ v i ∈ᴮ X) ∧ D ≤ s =ᴮ namedTrainingArrayGraph v := by
  let J := bSet.check'' (fun i : Fin n => (bSet.of_nat i.val : bSet B))
  have hT : D ≤ bSet.is_function J X s := bSet.mem_functions_iff.mp h
  have hF : D ≤ bSet.is_func s := hT.trans (inf_le_left.trans inf_le_left)
  have hAt (i : Fin n) : ∃ x : bSet B, (D ≤ x ∈ᴮ X) ∧ D ≤ bSet.pair (bSet.of_nat i.val) x ∈ᴮ s := by
    have hi : D ≤ bSet.of_nat i.val ∈ᴮ J := by
      rw [bSet.mem_unfold]
      exact le_iSup_of_le i (le_inf le_top bSet.bv_refl)
    have ht := (le_inf ((hT.trans (inf_le_left.trans inf_le_right)).trans
      (iInf_le _ (bSet.of_nat i.val))) hi).trans bv_imp_elim
    obtain ⟨x,hx⟩ := bSet.exists_convert ht (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
    exact ⟨x,hx.trans inf_le_left,hx.trans inf_le_right⟩
  choose v hv hG using hAt
  refine ⟨v,hv,bSet.subset_ext ?_ ?_⟩
  · apply namedEvent_subset_of_mem
    intro z
    let K := D ⊓ (z ∈ᴮ s)
    have hz : K ≤ z ∈ᴮ bSet.prod J X := bSet.mem_of_mem_subset (inf_le_left.trans
      (hT.trans inf_le_right)) inf_le_right
    obtain ⟨y,hy,x,_,he⟩ := bSet.mem_prod_iff₂.mp hz
    have hp : K ≤ bSet.pair y x ∈ᴮ s := bSet.mem_congr he bSet.bv_refl inf_le_right
    rw [bSet.mem_unfold] at hy
    refine (le_inf le_rfl hy).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    have hi : K ⊓ (J.bval i ⊓ (y =ᴮ J.func i)) ≤ y =ᴮ bSet.of_nat i.val :=
      inf_le_right.trans inf_le_right
    have hx : K ⊓ (J.bval i ⊓ (y =ᴮ J.func i)) ≤ x =ᴮ v i :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans (inf_le_left.trans hF)) hi
        (inf_le_left.trans hp) (inf_le_left.trans (inf_le_left.trans (hG i)))
    have he' := bSet.bv_trans (inf_le_left.trans he) (bSet.pair_congr hi hx)
    have hm : (⊤ : B) ≤ bSet.pair (bSet.of_nat i.val) (v i) ∈ᴮ namedTrainingArrayGraph v := by
      rw [namedTrainingArrayGraph_mem_pair]
      exact bSet.bv_refl
    exact bSet.mem_congr (bSet.bv_symm he') bSet.bv_refl (le_top.trans hm)
  · rw [bSet.subset_unfold]
    apply le_iInf
    intro i
    rw [← deduction]
    change D ⊓ ⊤ ≤ bSet.pair (bSet.of_nat i.val) (v i) ∈ᴮ s
    exact inf_le_left.trans (hG i)

theorem namedTrainingArrayGraph_component_eq {n : ℕ} (v w : Fin n → bSet B) (i : Fin n) :
    (namedTrainingArrayGraph v =ᴮ namedTrainingArrayGraph w) ≤ v i =ᴮ w i := by
  have ht : (⊤ : B) ≤ bSet.pair (bSet.of_nat i.val) (v i) ∈ᴮ namedTrainingArrayGraph v := by
    rw [namedTrainingArrayGraph_mem_pair]
    exact bSet.bv_refl
  exact (bSet.mem_congr bSet.bv_refl le_rfl (le_top.trans ht)).trans_eq
    (namedTrainingArrayGraph_mem_pair w i (v i))

theorem namedTrainingArrayGraph_eq_iff {n : ℕ} (v w : Fin n → bSet B) :
    (namedTrainingArrayGraph v =ᴮ namedTrainingArrayGraph w) = ⨅ i, v i =ᴮ w i :=
  le_antisymm (le_iInf (namedTrainingArrayGraph_component_eq v w))
    (namedTrainingArrayGraph_congr v w fun i => iInf_le _ i)

set_option maxHeartbeats 900000 in
theorem namedTrainingArrayPullback_singleton (n : ℕ) (X : bSet B) (v : Fin n → bSet B) :
    (⊤ : B) ≤ namedTrainingArrayPullback n X ({namedTrainingArrayGraph v} : bSet B) =ᴮ
      namedIidCylinderEvent n (namedIidCarrier n X) (fun i => ({v i} : bSet B)) := by
  let Z := namedIidCarrier n X
  let P : bSet B := {namedTrainingArrayGraph v}
  let U := namedTrainingArrayPullback n X P
  let E (i : Fin n) : bSet B := {v i}
  let V := namedIidCylinderEvent n Z E
  have hu (w : bSet B) : (w ∈ᴮ U) ≤ w ∈ᴮ Z := by
    rw [namedTrainingArrayPullback_mem]
    exact inf_le_left
  have hv (w : bSet B) : (w ∈ᴮ V) ≤ w ∈ᴮ Z := by
    change (w ∈ᴮ namedRelativeInter Z Z _) ≤ _
    rw [namedRelativeInter_mem]
    exact inf_le_left
  apply namedEvent_eq_of_mem
  intro w
  rw [top_inf_eq,top_inf_eq]
  obtain ⟨a,_,he⟩ := namedIidCylinder_exists_tuple n (fun _ => X) w (show (w ∈ᴮ Z) ≤ _ from le_rfl)
  let z := atomicTupleName n a
  have hj (x y : bSet B) : (x ∈ᴮ ({y} : bSet B)) = (x =ᴮ y) :=
    le_antisymm (bSet.eq_mem_singleton le_rfl) (bSet.mem_singleton_of_eq
      (bSet.bv_symm (show (x =ᴮ y) ≤ x =ᴮ y from le_rfl)))
  have ht : (z ∈ᴮ U) = (z ∈ᴮ V) := by
    change _ = (z ∈ᴮ namedRelativeInter Z Z (namedIidCylinder n E))
    rw [namedTrainingArrayPullback_mem_tuple,namedRelativeInter_mem,namedIidCylinder_mem_tuple,← inf_assoc,inf_idem]
    change (z ∈ᴮ Z) ⊓ (namedTrainingArrayGraph a ∈ᴮ ({namedTrainingArrayGraph v} : bSet B)) =
      (z ∈ᴮ Z) ⊓ ⨅ i, a i ∈ᴮ ({v i} : bSet B)
    simp only [hj,namedTrainingArrayGraph_eq_iff]
  apply le_antisymm
  · exact bSet.mem_congr (bSet.bv_symm ((hu w).trans he)) bSet.bv_refl
      ((bSet.mem_congr ((hu w).trans he) bSet.bv_refl le_rfl).trans_eq ht)
  · exact bSet.mem_congr (bSet.bv_symm ((hv w).trans he)) bSet.bv_refl
      ((bSet.mem_congr ((hv w).trans he) bSet.bv_refl le_rfl).trans_eq ht.symm)

set_option maxHeartbeats 850000 in
/-- Borel input singleton masses multiply exactly on the named training singleton. -/
theorem namedTrainingGraphSingleton_mass {G D : B} {n : ℕ} {X σ graph nulls jg jn s : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls)
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) jg jn)
    (hCyl : NamedIidCylinderLaw G n (namedIidCarrier n X) σ μ.mass ν.mass)
    (hIn : G ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ (({x} : bSet B) ∈ᴮ σ))
    (hDG : D ≤ G) (hs : D ≤ s ∈ᴮ namedIidTrainingTuple X n) :
    ∃ v : Fin n → bSet B, (∀ i, D ≤ v i ∈ᴮ X) ∧ (D ≤ s =ᴮ namedTrainingArrayGraph v) ∧
      (D ≤ ({s} : bSet B) ∈ᴮ namedTrainingGraphBorel n X σ) ∧
        D ≤ (namedTrainingGraphReading ν).mass {s} =ᴮ
          namedIidCutProduct n (fun i => μ.mass ({v i} : bSet B)) := by
  obtain ⟨v,hv,hsv⟩ := namedTrainingArrayGraph_exists hs
  refine ⟨v,hv,hsv,?_⟩
  let S := namedIidTrainingTuple X n
  let P := namedTrainingArrayPullback n X
  let E (i : Fin n) : bSet B := {v i}
  let C := namedIidCylinderEvent n (namedIidCarrier n X) E
  have hE (i : Fin n) : D ≤ E i ∈ᴮ σ :=
    (le_inf (hDG.trans (hIn.trans (iInf_le _ (v i)))) (hv i)).trans bv_imp_elim
  have hSingleEq : D ≤ ({s} : bSet B) =ᴮ ({namedTrainingArrayGraph v} : bSet B) := by
    apply bSet.subset_ext
    · apply namedEvent_subset_of_mem
      intro z
      have hz : D ⊓ (z ∈ᴮ ({s} : bSet B)) ≤ z =ᴮ s := bSet.eq_mem_singleton inf_le_right
      exact bSet.mem_singleton_of_eq (bSet.bv_symm (bSet.bv_trans hz (inf_le_left.trans hsv)))
    · apply namedEvent_subset_of_mem
      intro z
      have hz : D ⊓ (z ∈ᴮ ({namedTrainingArrayGraph v} : bSet B)) ≤ z =ᴮ namedTrainingArrayGraph v :=
        bSet.eq_mem_singleton inf_le_right
      exact bSet.mem_singleton_of_eq (bSet.bv_symm (bSet.bv_trans hz (bSet.bv_symm (inf_le_left.trans hsv))))
  have hEq : D ≤ P ({s} : bSet B) =ᴮ C := bSet.bv_trans
    (namedTrainingArrayPullback_congr n X hSingleEq)
    (le_top.trans (namedTrainingArrayPullback_singleton n X v))
  have hC := namedIidCylinder_mem_namedIidCylinderSigma n (namedIidCarrier n X) σ E hE
  refine ⟨?_,?_⟩
  · rw [namedTrainingGraphBorel_mem]
    refine le_inf (bSet.bv_powerset_spec.mp (namedEvent_subset_of_mem (fun z => ?_)))
      (bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl hC)
    exact bSet.mem_congr (bSet.bv_symm (bSet.eq_mem_singleton inf_le_right)) bSet.bv_refl (inf_le_left.trans hs)
  · exact bSet.bv_trans ((le_inf hDG hEq).trans (ν.finite.congr _ _))
      ((le_inf hDG (le_iInf hE)).trans (hCyl E))

#print axioms namedTrainingArrayGraph_exists
#print axioms namedTrainingGraphSingleton_mass
end A4CH
