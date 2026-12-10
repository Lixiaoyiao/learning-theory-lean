import A4CHNamedTrainingRecordBijection
import A4NamedPairedMap
import A4NamedCircleReadoutRelabel

/-! Coordinatewise record recoding for a finite split product. -/

open LeanPapers.DirectSums.Risk A4RationalCovers Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Apply the same internal map to every slot of a right-nested tuple. -/
def namedRepeatedMap (S T f : bSet B) : ℕ → bSet B
  | 0 => namedIdentityMap (namedIidCarrier 0 S)
  | r+1 => namedPairedMap S (namedIidCarrier r S) T (namedIidCarrier r T) f (namedRepeatedMap S T f r)

theorem namedRepeatedMap_is_function {D : B} {S T f : bSet B} (r : ℕ)
    (hf : D ≤ bSet.is_function S T f) :
    D ≤ bSet.is_function (namedIidCarrier r S) (namedIidCarrier r T) (namedRepeatedMap S T f r) := by
  induction r with
  | zero => exact le_top.trans (namedIdentityMap_is_function (namedIidCarrier 0 S))
  | succ r ih => exact namedPairedMap_is_function hf ih

theorem namedRepeatedMap_evaluates {D : B} {S T f : bSet B} (r : ℕ)
    (a b : Fin r → bSet B) (ha : ∀ i, D ≤ a i ∈ᴮ S) (hb : ∀ i, D ≤ b i ∈ᴮ T)
    (hr : ∀ i, D ≤ bSet.pair (a i) (b i) ∈ᴮ f) :
    D ≤ bSet.pair (atomicTupleName r a) (atomicTupleName r b) ∈ᴮ namedRepeatedMap S T f r := by
  induction r with
  | zero => exact namedIdentityMap_pair (bSet.mem_singleton_of_eq bSet.bv_refl)
  | succ r ih =>
    have hS : D ≤ atomicTupleName r (a ∘ Fin.succ) ∈ᴮ namedIidCarrier r S :=
      (le_iInf (fun i : Fin r => ha i.succ)).trans_eq (namedIidCylinder_mem_tuple r (fun _ => S) _).symm
    have hT : D ≤ atomicTupleName r (b ∘ Fin.succ) ∈ᴮ namedIidCarrier r T :=
      (le_iInf (fun i : Fin r => hb i.succ)).trans_eq (namedIidCylinder_mem_tuple r (fun _ => T) _).symm
    exact namedPairedMap_evaluates (ha 0) hS (hb 0) hT (hr 0)
      (ih _ _ (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hr i.succ))

private theorem namedRepeatedMap_reverse_mem {S T f g : bSet B} (r : ℕ)
    (hf : (⊤ : B) ≤ bSet.is_function S T f)
    (hBack : ∀ a b : bSet B, (bSet.pair a b ∈ᴮ f) ≤ bSet.pair b a ∈ᴮ g)
    (z w : bSet B) :
    (bSet.pair z w ∈ᴮ namedRepeatedMap S T f r) ≤ bSet.pair w z ∈ᴮ namedRepeatedMap T S g r := by
  let D := bSet.pair z w ∈ᴮ namedRepeatedMap S T f r
  have hF : D ≤
      bSet.is_function (namedIidCarrier r S) (namedIidCarrier r T) (namedRepeatedMap S T f r) :=
    le_top.trans (namedRepeatedMap_is_function r hf)
  have hz := bSet.mem_left_of_prod_mem (bSet.mem_of_mem_subset (hF.trans inf_le_right) (le_rfl : D ≤ _))
  obtain ⟨a,ha,hZ⟩ := namedIidCylinder_exists_tuple r (fun _ => S) z hz
  have hRows (i : Fin r) : ∃ b : bSet B, (D ≤ b ∈ᴮ T) ∧ D ≤ bSet.pair (a i) b ∈ᴮ f :=
    namedFunction_value_exists (le_top.trans hf) (ha i)
  choose b hb hB using hRows
  have hNew : D ≤ bSet.pair (atomicTupleName r a) (atomicTupleName r b) ∈ᴮ namedRepeatedMap S T f r :=
    namedRepeatedMap_evaluates r a b ha hb hB
  have hW : D ≤ w =ᴮ atomicTupleName r b :=
    bSet.eq_of_is_func_of_eq (hF.trans (inf_le_left.trans inf_le_left)) hZ le_rfl hNew
  exact bSet.mem_congr (bSet.pair_congr (bSet.bv_symm hW) (bSet.bv_symm hZ)) bSet.bv_refl
    (namedRepeatedMap_evaluates r b a hb ha (fun i => (hB i).trans (hBack (a i) (b i))))

theorem namedRepeatedMap_inverse_lookup {S T f g : bSet B} (r : ℕ)
    (hf : (⊤ : B) ≤ bSet.is_function S T f) (hg : (⊤ : B) ≤ bSet.is_function T S g)
    (hInv : ∀ a b : bSet B, (bSet.pair a b ∈ᴮ f) = (bSet.pair b a ∈ᴮ g)) (z w : bSet B) :
    (bSet.pair z w ∈ᴮ namedRepeatedMap S T f r) = (bSet.pair w z ∈ᴮ namedRepeatedMap T S g r) :=
  le_antisymm (namedRepeatedMap_reverse_mem r hf (fun a b => (hInv a b).le) z w)
    (namedRepeatedMap_reverse_mem r hg (fun b a => (hInv a b).ge) w z)

def namedTrainingProductRecordMap (r n : ℕ) (X : bSet B) : bSet B :=
  namedRepeatedMap (namedIidCarrier n X) (namedIidTrainingTuple X n) (namedTrainingRecordMap n X) r

def namedTrainingProductRecordInverse (r n : ℕ) (X : bSet B) : bSet B :=
  namedRepeatedMap (namedIidTrainingTuple X n) (namedIidCarrier n X) (namedTrainingRecordInverse n X) r

theorem namedTrainingProductRecordMap_is_function (r n : ℕ) (X : bSet B) :
    (⊤ : B) ≤ bSet.is_function (namedIidCarrier r (namedIidCarrier n X))
      (namedIidCarrier r (namedIidTrainingTuple X n)) (namedTrainingProductRecordMap r n X) :=
  namedRepeatedMap_is_function r (namedTrainingRecordMap_is_function n X)

theorem namedTrainingProductRecordInverse_is_function (r n : ℕ) (X : bSet B) :
    (⊤ : B) ≤ bSet.is_function (namedIidCarrier r (namedIidTrainingTuple X n))
      (namedIidCarrier r (namedIidCarrier n X)) (namedTrainingProductRecordInverse r n X) :=
  namedRepeatedMap_is_function r (namedTrainingRecordInverse_is_function n X)

theorem namedTrainingProductRecordMap_inverse_lookup (r n : ℕ) (X z s : bSet B) :
    (bSet.pair z s ∈ᴮ namedTrainingProductRecordMap r n X) =
      (bSet.pair s z ∈ᴮ namedTrainingProductRecordInverse r n X) :=
  namedRepeatedMap_inverse_lookup r (namedTrainingRecordMap_is_function n X)
    (namedTrainingRecordInverse_is_function n X) (namedTrainingRecordMap_inverse_lookup n X) z s

theorem namedTrainingProductRecordMap_evaluates {D : B} (r n : ℕ) (X : bSet B)
    (a : Fin r → Fin n → bSet B) (ha : ∀ i j, D ≤ a i j ∈ᴮ X) :
    D ≤ bSet.pair (atomicTupleName r fun i => atomicTupleName n (a i))
      (atomicTupleName r fun i => namedTrainingArrayGraph (a i)) ∈ᴮ namedTrainingProductRecordMap r n X :=
  namedRepeatedMap_evaluates r _ _
    (fun i => (le_iInf (ha i)).trans_eq (namedIidCylinder_mem_tuple n (fun _ => X) (a i)).symm)
    (fun i => namedTrainingArrayGraph_typed (a i) (ha i))
    (fun i => namedTrainingRecordMap_evaluates n X (a i) (ha i))

theorem namedTrainingProductRecordInverse_evaluates {D : B} (r n : ℕ) (X : bSet B)
    (a : Fin r → Fin n → bSet B) (ha : ∀ i j, D ≤ a i j ∈ᴮ X) :
    D ≤ bSet.pair (atomicTupleName r fun i => namedTrainingArrayGraph (a i))
      (atomicTupleName r fun i => atomicTupleName n (a i)) ∈ᴮ namedTrainingProductRecordInverse r n X :=
  (namedTrainingProductRecordMap_evaluates r n X a ha).trans_eq
    (namedTrainingProductRecordMap_inverse_lookup r n X _ _)

#print axioms namedTrainingProductRecordMap_is_function
#print axioms namedTrainingProductRecordInverse_is_function
#print axioms namedTrainingProductRecordMap_inverse_lookup

end A4CH

namespace A4MarkedCircle

theorem circleTupleCarrier_eq_namedIidCarrier {I : Type} (X : RandomRationalName I) (n : ℕ) :
    circleTupleCarrier X n = A4CH.namedIidCarrier n X := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (bSet.prod X) ih

end A4MarkedCircle