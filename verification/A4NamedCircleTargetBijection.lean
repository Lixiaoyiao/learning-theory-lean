import A4NamedCircleFunctionalTargets
import A4CHNamedGraphOfValues

/-! Reindex the marked-circle concepts by their actual function graphs. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4CH Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem markedTargetKey_ext {I : Type} (T f : Name I) :
    bSet.B_ext (fun t => f =ᴮ markedCircleTargetFunction T t) := by
  intro t u
  exact bSet.bv_trans inf_le_right
    (namedEvaluationFiber_congr _ _ (markedCircleEvaluationGraph T) inf_le_left)

/-- The internal bijection from the original indices to concepts. -/
def markedCircleTargetMap {I : Type} (T : Name I) : Name I :=
  namedGraphOfValues (markedCircleTargetCarrier T) (markedCircleFunctionalTargets T)
    (fun t f => f =ᴮ markedCircleTargetFunction T t)

/-- The inverse internal graph, whose lookup recovers the unique index. -/
def markedCircleTargetInverse {I : Type} (T : Name I) : Name I :=
  namedGraphOfValues (markedCircleFunctionalTargets T) (markedCircleTargetCarrier T)
    (fun f t => (t ∈ᴮ markedCircleTargetCarrier T) ⊓ (f =ᴮ markedCircleTargetFunction T t))

theorem markedCircleTargetMap_lookup {I : Type} (T t f : Name I) :
    (bSet.pair t f ∈ᴮ markedCircleTargetMap T) =
      ((t ∈ᴮ markedCircleTargetCarrier T) ⊓ (f ∈ᴮ markedCircleFunctionalTargets T)) ⊓
        (f =ᴮ markedCircleTargetFunction T t) := by
  unfold markedCircleTargetMap
  exact namedGraphOfValues_mem _ _ _ (markedTargetKey_ext T) (fun _ => bSet.B_ext_bv_eq_left) _ _

theorem markedCircleTargetMap_inverse_lookup {I : Type} (T t f : Name I) :
    (bSet.pair t f ∈ᴮ markedCircleTargetMap T) =
      (bSet.pair f t ∈ᴮ markedCircleTargetInverse T) := by
  rw [markedCircleTargetMap_lookup,markedCircleTargetInverse,
    namedGraphOfValues_mem _ _ _ (fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)
      (fun f => bSet.B_ext_inf bSet.B_ext_mem_left (markedTargetKey_ext T f))]
  simp only [inf_assoc,inf_left_comm]
  exact le_antisymm (le_inf inf_le_left le_rfl) inf_le_right

theorem markedCircleTargetMap_is_function {I : Type} (T : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    (⊤ : B I) ≤ bSet.is_function (markedCircleTargetCarrier T) (markedCircleFunctionalTargets T)
      (markedCircleTargetMap T) := by
  unfold markedCircleTargetMap
  apply namedGraphOfValues_is_function _ _ _ (markedTargetKey_ext T) (fun _ => bSet.B_ext_bv_eq_left)
  · intro t
    exact le_iSup_of_le (markedCircleTargetFunction T t)
      (le_inf (markedCircleTargetFunction_mem T t hT inf_le_right) bSet.bv_refl)
  · intro D t f g _ _ hf hg
    exact bSet.bv_trans hf (bSet.bv_symm hg)

theorem markedCircleTargetInverse_is_function {I : Type} (T : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    (⊤ : B I) ≤ bSet.is_function (markedCircleFunctionalTargets T) (markedCircleTargetCarrier T)
      (markedCircleTargetInverse T) := by
  unfold markedCircleTargetInverse
  apply namedGraphOfValues_is_function _ _ _ (fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)
    (fun f => bSet.B_ext_inf bSet.B_ext_mem_left (markedTargetKey_ext T f))
  · intro f
    obtain ⟨t,ht,he⟩ := markedCircleFunctionalTargets_exists_index T f
      (inf_le_right : ((⊤ : B I) ⊓ (f ∈ᴮ markedCircleFunctionalTargets T)) ≤ _)
    exact le_iSup_of_le t (le_inf ht (le_inf ht he))
  · intro D f t u _ _ ht hu
    exact markedCircleTargetFunction_injective T t u hT (ht.trans inf_le_left) (hu.trans inf_le_left)
      (bSet.bv_trans (bSet.bv_symm (ht.trans inf_le_right)) (hu.trans inf_le_right))

#print axioms markedCircleTargetMap_is_function
#print axioms markedCircleTargetInverse_is_function
end A4MarkedCircle


