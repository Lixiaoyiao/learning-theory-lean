import A4NamedCircleTargetBijection
import A4CHNamedTrainingProductRecordBijection

/-! The actual reindexing of the marked-circle target carrier commutes
with the finite task tuple, with a typed inverse on every condition. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4CH Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

def markedCircleProductTargetMap {I : Type} (T : Name I) (r : ℕ) : Name I :=
  namedRepeatedMap (markedCircleTargetCarrier T) (markedCircleFunctionalTargets T) (markedCircleTargetMap T) r

def markedCircleProductTargetInverse {I : Type} (T : Name I) (r : ℕ) : Name I :=
  namedRepeatedMap (markedCircleFunctionalTargets T) (markedCircleTargetCarrier T) (markedCircleTargetInverse T) r

/-- The actual tuple of function graphs corresponding to a tuple of old targets. -/
def markedCircleProductTargetFunction {I : Type} (T : Name I) (r : ℕ) (t : Fin r → Name I) : Name I :=
  atomicTupleName r (fun i => markedCircleTargetFunction T (t i))

theorem markedCircleProductTargetMap_is_function {I : Type} (T : Name I) (r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    (⊤ : B I) ≤ bSet.is_function (circleTupleCarrier (markedCircleTargetCarrier T) r)
      (namedIidCarrier r (markedCircleFunctionalTargets T)) (markedCircleProductTargetMap T r) := by
  rw [circleTupleCarrier_eq_namedIidCarrier]
  exact namedRepeatedMap_is_function r (markedCircleTargetMap_is_function T hT)

theorem markedCircleProductTargetInverse_is_function {I : Type} (T : Name I) (r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    (⊤ : B I) ≤ bSet.is_function (namedIidCarrier r (markedCircleFunctionalTargets T))
      (circleTupleCarrier (markedCircleTargetCarrier T) r) (markedCircleProductTargetInverse T r) := by
  rw [circleTupleCarrier_eq_namedIidCarrier]
  exact namedRepeatedMap_is_function r (markedCircleTargetInverse_is_function T hT)

theorem markedCircleProductTargetMap_inverse_lookup {I : Type} (T : Name I) (r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (t f : Name I) :
    (bSet.pair t f ∈ᴮ markedCircleProductTargetMap T r) =
      (bSet.pair f t ∈ᴮ markedCircleProductTargetInverse T r) :=
  namedRepeatedMap_inverse_lookup r (markedCircleTargetMap_is_function T hT)
    (markedCircleTargetInverse_is_function T hT) (markedCircleTargetMap_inverse_lookup T) t f

theorem markedCircleProductTargetFunction_mem {I : Type} {D : B I} (T : Name I) (r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (t : Fin r → Name I)
    (ht : ∀ i, D ≤ t i ∈ᴮ markedCircleTargetCarrier T) :
    D ≤ markedCircleProductTargetFunction T r t ∈ᴮ namedIidCarrier r (markedCircleFunctionalTargets T) :=
  (le_iInf (fun i => markedCircleTargetFunction_mem T (t i) hT (ht i))).trans_eq
    (namedIidCylinder_mem_tuple r _ _).symm

theorem markedCircleProductTargetMap_evaluates {I : Type} {D : B I} (T : Name I) (r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (t : Fin r → Name I)
    (ht : ∀ i, D ≤ t i ∈ᴮ markedCircleTargetCarrier T) :
    D ≤ bSet.pair (circleTupleName r t) (markedCircleProductTargetFunction T r t) ∈ᴮ
      markedCircleProductTargetMap T r := by
  rw [circleTupleName_eq_atomicTupleName]
  apply namedRepeatedMap_evaluates r t (fun i => markedCircleTargetFunction T (t i)) ht
    (fun i => markedCircleTargetFunction_mem T (t i) hT (ht i))
  intro i
  rw [markedCircleTargetMap_lookup]
  exact le_inf (le_inf (ht i) (markedCircleTargetFunction_mem T (t i) hT (ht i))) bSet.bv_refl

theorem markedCircleProductTargetInverse_evaluates {I : Type} {D : B I} (T : Name I) (r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (t : Fin r → Name I)
    (ht : ∀ i, D ≤ t i ∈ᴮ markedCircleTargetCarrier T) :
    D ≤ bSet.pair (markedCircleProductTargetFunction T r t) (circleTupleName r t) ∈ᴮ
      markedCircleProductTargetInverse T r :=
  (markedCircleProductTargetMap_evaluates T r hT t ht).trans_eq
    (markedCircleProductTargetMap_inverse_lookup T r hT _ _)

theorem markedCircleProductTargetMap_lookup {I : Type} {D : B I} (T : Name I) (r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (t : Fin r → Name I) (f : Name I)
    (ht : ∀ i, D ≤ t i ∈ᴮ markedCircleTargetCarrier T) :
    D ⊓ (bSet.pair (circleTupleName r t) f ∈ᴮ markedCircleProductTargetMap T r) =
      D ⊓ (f =ᴮ markedCircleProductTargetFunction T r t) := by
  have hF : D ≤ bSet.is_func (markedCircleProductTargetMap T r) :=
    (le_top.trans (markedCircleProductTargetMap_is_function T r hT)).trans (inf_le_left.trans inf_le_left)
  have h := markedCircleProductTargetMap_evaluates T r hT t ht
  exact le_antisymm
    (le_inf inf_le_left (bSet.eq_of_is_func_of_eq (inf_le_left.trans hF) bSet.bv_refl
      inf_le_right (inf_le_left.trans h)))
    (le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm inf_le_right))
      bSet.bv_refl (inf_le_left.trans h)))

theorem markedCircleProductTarget_roundtrip {I : Type} {D : B I} (T : Name I) (r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) {t u f : Name I}
    (htf : D ≤ bSet.pair t f ∈ᴮ markedCircleProductTargetMap T r)
    (hfu : D ≤ bSet.pair f u ∈ᴮ markedCircleProductTargetInverse T r) :
    D ≤ t =ᴮ u :=
  bSet.eq_of_is_func_of_eq
    (le_top.trans ((markedCircleProductTargetInverse_is_function T r hT).trans (inf_le_left.trans inf_le_left)))
    bSet.bv_refl (htf.trans_eq (markedCircleProductTargetMap_inverse_lookup T r hT t f)) hfu

theorem markedCircleProductTarget_inverse_roundtrip {I : Type} {D : B I} (T : Name I) (r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) {f g t : Name I}
    (hft : D ≤ bSet.pair f t ∈ᴮ markedCircleProductTargetInverse T r)
    (htg : D ≤ bSet.pair t g ∈ᴮ markedCircleProductTargetMap T r) :
    D ≤ f =ᴮ g :=
  bSet.eq_of_is_func_of_eq
    (le_top.trans ((markedCircleProductTargetMap_is_function T r hT).trans (inf_le_left.trans inf_le_left)))
    bSet.bv_refl (hft.trans_eq (markedCircleProductTargetMap_inverse_lookup T r hT t f).symm) htg

#print axioms markedCircleProductTargetMap_lookup
#print axioms markedCircleProductTarget_roundtrip
#print axioms markedCircleProductTarget_inverse_roundtrip

end A4MarkedCircle