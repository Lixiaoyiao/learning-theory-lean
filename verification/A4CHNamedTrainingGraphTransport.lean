import A4CHNamedNestedTrainingMarginal
import A4CHTrainingPointAtoms
import A4CHDiffuseFallbackNull

/-! Recoding right-nested iid records by the actual model-internal
finite function graph used by the learning experiment. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def trainingGraphIndex (n : ℕ) : bSet B :=
  bSet.check'' fun i : Fin n => bSet.of_nat i.val

private theorem trainingGraphIndex_mem {D : B} {n : ℕ} (i : Fin n) :
    D ≤ bSet.of_nat i.val ∈ᴮ trainingGraphIndex n := by
  rw [bSet.mem_unfold]
  exact le_iSup_of_le i (le_inf le_top bSet.bv_refl)

private theorem namedTrainingArray_congr_index {n : ℕ} (v : Fin n → bSet B) (i j : Fin n) :
    (trainingGraphIndex n).func i =ᴮ (trainingGraphIndex n).func j ≤ v i =ᴮ v j := by
  by_cases h : i = j
  · subst j
    exact le_top.trans bSet.bv_refl
  · change (bSet.of_nat i.val : bSet B) =ᴮ bSet.of_nat j.val ≤ _
    rw [bSet.of_nat_inj' (Fin.val_injective.ne h)]
    exact bot_le

/-- The graph with exactly the checked integer coordinate tags and their values. -/
def namedTrainingArrayGraph {n : ℕ} (v : Fin n → bSet B) : bSet B :=
  bSet.functionMk (u := trainingGraphIndex n) v (namedTrainingArray_congr_index v)

theorem namedTrainingArrayGraph_mem_pair {n : ℕ} (v : Fin n → bSet B) (i : Fin n) (x : bSet B) :
    (bSet.pair (bSet.of_nat i.val) x ∈ᴮ namedTrainingArrayGraph v) = (x =ᴮ v i) := by
  have hv : (⊤ : B) ≤ bSet.pair (bSet.of_nat i.val) (v i) ∈ᴮ namedTrainingArrayGraph v :=
    bSet.functionMk_self (u := trainingGraphIndex n) (F := v) (i := i)
  exact le_antisymm
    (bSet.eq_of_is_func_of_eq
      (le_top.trans (bSet.functionMk_is_func (u := trainingGraphIndex n) v (namedTrainingArray_congr_index v)))
      bSet.bv_refl le_rfl (le_top.trans hv))
    (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm le_rfl)) bSet.bv_refl
      (le_top.trans hv))

theorem namedTrainingArrayGraph_congr {D : B} {n : ℕ} (v w : Fin n → bSet B)
    (h : ∀ i, D ≤ v i =ᴮ w i) : D ≤ namedTrainingArrayGraph v =ᴮ namedTrainingArrayGraph w := by
  apply bSet.subset_ext
  · rw [bSet.subset_unfold]
    apply le_iInf
    intro i
    rw [← deduction]
    change D ⊓ ⊤ ≤ bSet.pair (bSet.of_nat i.val) (v i) ∈ᴮ namedTrainingArrayGraph w
    rw [inf_top_eq,namedTrainingArrayGraph_mem_pair]
    exact h i
  · rw [bSet.subset_unfold]
    apply le_iInf
    intro i
    rw [← deduction]
    change D ⊓ ⊤ ≤ bSet.pair (bSet.of_nat i.val) (w i) ∈ᴮ namedTrainingArrayGraph v
    rw [inf_top_eq,namedTrainingArrayGraph_mem_pair]
    exact bSet.bv_symm (h i)

set_option maxHeartbeats 700000 in
/-- The canonical encoding belongs to the paper's named function-space carrier. -/
theorem namedTrainingArrayGraph_typed {D : B} {n : ℕ} {X : bSet B} (v : Fin n → bSet B)
    (h : ∀ i, D ≤ v i ∈ᴮ X) : D ≤ namedTrainingArrayGraph v ∈ᴮ namedIidTrainingTuple X n := by
  apply bSet.mem_functions_iff.mpr
  refine le_inf (le_inf (le_top.trans (bSet.functionMk_is_func (u := trainingGraphIndex n) v
    (namedTrainingArray_congr_index v))) ?_) ?_
  · apply le_iInf
    intro x
    rw [← deduction]
    rw [bSet.mem_unfold,inf_iSup_eq']
    apply iSup_le
    intro i
    rw [bSet.check''_bval,top_inf_eq,bSet.check''_func]
    apply le_iSup_of_le (v i)
    exact le_inf (inf_le_left.trans (h i))
      (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm inf_le_right) bSet.bv_refl)
        bSet.bv_refl (le_top.trans (bSet.functionMk_self (u := trainingGraphIndex n) (F := v) (i := i))))
  · rw [bSet.subset_unfold]
    refine le_iInf fun i => ?_
    rw [← deduction]
    exact bSet.prod_mem (trainingGraphIndex_mem i) (inf_le_left.trans (h i))

private def namedTrainingArrayPullbackValue (n : ℕ) (P w : bSet B) : B :=
  ⨆ v : Fin n → bSet B, (w =ᴮ atomicTupleName n v) ⊓ (namedTrainingArrayGraph v ∈ᴮ P)

/-- Actual inverse image of a named graph-record event on the nested iid carrier. -/
def namedTrainingArrayPullback (n : ℕ) (X P : bSet B) : bSet B :=
  let Z := namedIidCarrier n X
  bSet.subset.mk (u := Z) (fun i => namedTrainingArrayPullbackValue n P (Z.func i))

theorem namedTrainingArrayPullback_mem (n : ℕ) (X P w : bSet B) :
    (w ∈ᴮ namedTrainingArrayPullback n X P) =
      (w ∈ᴮ namedIidCarrier n X) ⊓ namedTrainingArrayPullbackValue n P w :=
  comprehension_mem_value _ _
    (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)) w

theorem namedTrainingArrayPullback_mem_tuple (n : ℕ) (X P : bSet B) (v : Fin n → bSet B) :
    (atomicTupleName n v ∈ᴮ namedTrainingArrayPullback n X P) =
      (atomicTupleName n v ∈ᴮ namedIidCarrier n X) ⊓ (namedTrainingArrayGraph v ∈ᴮ P) := by
  rw [namedTrainingArrayPullback_mem]
  apply congrArg ((atomicTupleName n v ∈ᴮ namedIidCarrier n X) ⊓ ·)
  unfold namedTrainingArrayPullbackValue
  apply le_antisymm
  · apply iSup_le
    intro w
    have h : (atomicTupleName n v =ᴮ atomicTupleName n w) ≤ namedTrainingArrayGraph v =ᴮ namedTrainingArrayGraph w :=
      namedTrainingArrayGraph_congr v w (atomicTupleName_component_eq_on n v w)
    exact bSet.mem_congr (bSet.bv_symm (inf_le_left.trans h)) bSet.bv_refl inf_le_right
  · exact le_iSup_of_le v (le_inf bSet.bv_refl le_rfl)

theorem namedTrainingCoordinatePreimage_mem_array {n : ℕ} (X P : bSet B) (v : Fin n → bSet B) (j : Fin n) :
    (namedTrainingArrayGraph v ∈ᴮ namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) P j.val) =
      (namedTrainingArrayGraph v ∈ᴮ namedIidTrainingTuple X n) ⊓ (v j ∈ᴮ P) := by
  rw [namedTrainingCoordinatePreimage_mem]
  apply congrArg ((namedTrainingArrayGraph v ∈ᴮ namedIidTrainingTuple X n) ⊓ ·)
  simp only [namedTrainingArrayGraph_mem_pair]
  exact le_antisymm
    (iSup_le fun x => bSet.mem_congr inf_le_right bSet.bv_refl inf_le_left)
    (le_iSup_of_le (v j) (le_inf le_rfl bSet.bv_refl))

private theorem namedNestedCoordinate_mem_tuple {n : ℕ} (X P : bSet B) (v : Fin n → bSet B)
    (j : Fin n) :
    (atomicTupleName n v ∈ᴮ namedNestedTrainingCoordinatePreimage n X P j) =
      (atomicTupleName n v ∈ᴮ namedIidCarrier n X) ⊓ (v j ∈ᴮ P) := by
  let E (i : Fin n) := if i = j then P else X
  change (atomicTupleName n v ∈ᴮ namedRelativeInter (namedIidCarrier n X) (namedIidCarrier n X)
    (namedIidCylinder n E)) = _
  rw [namedRelativeInter_mem,namedIidCylinder_mem_tuple]
  apply le_antisymm
  · exact le_inf inf_le_left (by simpa only [E,if_pos rfl] using
      (inf_le_right.trans (inf_le_right.trans (iInf_le (fun i => v i ∈ᴮ E i) j)) :
        (atomicTupleName n v ∈ᴮ namedIidCarrier n X) ⊓ ((atomicTupleName n v ∈ᴮ namedIidCarrier n X) ⊓
          ⨅ i, v i ∈ᴮ E i) ≤ v j ∈ᴮ E j))
  · have hX (i : Fin n) : (atomicTupleName n v ∈ᴮ namedIidCarrier n X) ≤ v i ∈ᴮ X :=
      (namedIidCylinder_mem_tuple n (fun _ => X) v).le.trans (iInf_le _ i)
    refine le_inf inf_le_left (le_inf inf_le_left (le_iInf fun i => ?_))
    by_cases hi : i = j
    · subst i
      simpa only [E,if_pos rfl] using (inf_le_right :
        (atomicTupleName n v ∈ᴮ namedIidCarrier n X) ⊓ (v j ∈ᴮ P) ≤ v j ∈ᴮ P)
    · simpa only [E,if_neg hi] using inf_le_left.trans (hX i)

/-- Exact transport of the paper's graph-coordinate event to the iid cylinder. -/
theorem namedTrainingArrayPullback_coordinate {n : ℕ} (X P : bSet B) (j : Fin n) :
    (⊤ : B) ≤ namedTrainingArrayPullback n X (namedTrainingCoordinatePreimage
      (namedIidTrainingTuple X n) P j.val) =ᴮ namedNestedTrainingCoordinatePreimage n X P j := by
  let Z := namedIidCarrier n X
  let U := namedTrainingArrayPullback n X (namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) P j.val)
  let V := namedNestedTrainingCoordinatePreimage n X P j
  have hUZ (w : bSet B) : (w ∈ᴮ U) ≤ w ∈ᴮ Z := by
    rw [namedTrainingArrayPullback_mem]
    exact inf_le_left
  have hVZ (w : bSet B) : (w ∈ᴮ V) ≤ w ∈ᴮ Z := by
    change (w ∈ᴮ namedRelativeInter Z Z _) ≤ _
    rw [namedRelativeInter_mem]
    exact inf_le_left
  have h (w : bSet B) : (w ∈ᴮ Z) ⊓ (w ∈ᴮ U) = (w ∈ᴮ Z) ⊓ (w ∈ᴮ V) := by
    obtain ⟨v,hX,hEq⟩ := namedIidCylinder_exists_tuple n (fun _ => X) w (show (w ∈ᴮ Z) ≤ _ from le_rfl)
    have ht := namedTrainingArrayGraph_typed v hX
    have hu := bSet.mem_congr (inf_le_left.trans hEq) bSet.bv_refl
      (show (w ∈ᴮ Z) ⊓ (w ∈ᴮ U) ≤ w ∈ᴮ U from inf_le_right)
    have hv := bSet.mem_congr (inf_le_left.trans hEq) bSet.bv_refl
      (show (w ∈ᴮ Z) ⊓ (w ∈ᴮ V) ≤ w ∈ᴮ V from inf_le_right)
    change _ ≤ atomicTupleName n v ∈ᴮ namedTrainingArrayPullback n X _ at hu
    change _ ≤ atomicTupleName n v ∈ᴮ namedNestedTrainingCoordinatePreimage n X P j at hv
    rw [namedTrainingArrayPullback_mem_tuple,namedTrainingCoordinatePreimage_mem_array] at hu
    rw [namedNestedCoordinate_mem_tuple] at hv
    apply le_antisymm
    · refine le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans hEq)) bSet.bv_refl ?_)
      rw [namedNestedCoordinate_mem_tuple]
      exact le_inf (hu.trans inf_le_left) (hu.trans (inf_le_right.trans inf_le_right))
    · refine le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans hEq)) bSet.bv_refl ?_)
      rw [namedTrainingArrayPullback_mem_tuple,namedTrainingCoordinatePreimage_mem_array]
      exact le_inf (hv.trans inf_le_left) (le_inf (inf_le_left.trans ht) (hv.trans inf_le_right))
  apply namedEvent_eq_of_mem
  intro w
  simpa only [top_inf_eq,inf_eq_right.mpr (hUZ w),inf_eq_right.mpr (hVZ w)] using h w

#print axioms namedTrainingArrayGraph_typed
#print axioms namedTrainingArrayPullback_coordinate
end A4CH
