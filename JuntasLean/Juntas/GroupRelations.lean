import Juntas.SignedVector

noncomputable section
open Finset
open scoped Classical
namespace Juntas.Arithmetic
variable {J D α κ : Type} {b : ℕ}
    [DecidableEq D] [Fintype D] [DecidableEq α] [DecidableEq J]
    (e : Layout (D × Fin b) J κ α)

omit [DecidableEq D] [DecidableEq J] in
theorem mem_bitsOf {V : Finset (Option J)} {x : α} :
    x ∈ bitsOf e V ↔ ∃ a ∈ V, ∃ d j, wire e (a,d) j = x := by
  simp [bitsOf,runs]

omit [DecidableEq D] in
theorem split_bits {V : Finset (Option J)} {a : Option J} (ha : a ∈ V) :
    bitsOf e V = bitsOf e (V.erase a) ∪ bitsOf e {a} := by
  ext x
  simp only [mem_union,mem_bitsOf]
  constructor
  · rintro ⟨t,h,ht⟩
    by_cases hh : t = a
    · exact .inr ⟨t,mem_singleton.mpr hh,ht⟩
    exact .inl ⟨t,mem_erase.mpr ⟨hh,h⟩,ht⟩
  rintro (⟨t,h,ht⟩|⟨t,h,ht⟩)
  · exact ⟨t,(mem_erase.mp h).2,ht⟩
  exact ⟨t,(mem_singleton.mp h).symm ▸ ha,ht⟩

omit [DecidableEq D] [DecidableEq J] in
theorem disjoint_bits {V W : Finset (Option J)} (h : Disjoint V W) :
    Disjoint (bitsOf e V) (bitsOf e W) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,d,j,rfl⟩ := (mem_bitsOf e).mp hx
  obtain ⟨t,ht,c,l,he⟩ := (mem_bitsOf e).mp hy
  have hh : t = a := congrArg Prod.fst (wire_unique e he).1
  exact disjoint_left.mp h ha (hh ▸ ht)

omit [DecidableEq J] in
theorem any_offset (a : Option J) :
    Function.Surjective (bitsum (signedWeight e) (bitsOf e {a})) := by
  intro y
  let x := (binaryVec b D).symm (fun d => signedDigit a (y d))
  let z : Cube α := fun i => match e.symm i with
    | .inr _ => false
    | .inl (_,d,j) => x (d,j)
  refine ⟨z,?_⟩
  rw [signed_representation,sum_singleton]
  funext d
  have he : readGroup e z a d = signedDigit a (y d) := by
    have hx := congrFun ((binaryVec b D).apply_symm_apply
      (fun c => signedDigit a (y c))) d
    change read (fun j => x (d,j)) = _ at hx
    simp only [readGroup,z,wire,Equiv.symm_apply_apply]
    exact hx
  rw [signedGroup,he]
  cases a <;> simp [signedDigit]

def groupList (S : Finset J) := insert none (S.image some)

omit [DecidableEq D] [Fintype D] [DecidableEq α] in
theorem group_count (S : Finset J) : (groupList S).card = S.card+1 := by
  rw [groupList,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective J)]

theorem arithmetic_eq (F : (D → Cyclic b) → Bool) (S : Finset J) :
    rowFn e (binaryVec b D).symm F S =
    F ∘ bitsum (signedWeight e) (bitsOf e (groupList S)) := by
  funext x
  rw [Function.comp_apply,signed_representation,groupList,sum_insert (by simp),
    sum_image (Option.some_injective J).injOn]
  have h (j : J) : signedGroup e x (some j) = -(decodeRow e (binaryVec b D).symm x).1 j := by
    funext d
    change signedDigit (some j) (readGroup e x (some j) d) = _
    rw [signedDigit,if_neg (by simp)]
    rfl
  have h₀ : signedGroup e x none = (decodeRow e (binaryVec b D).symm x).2 := by
    funext d
    change signedDigit (none : Option J) (readGroup e x none d) = _
    rw [signedDigit,if_pos rfl]
    rfl
  simp_rw [h,h₀,sum_neg_distrib]
  exact congrArg F (sub_eq_add_neg _ _)

end Juntas.Arithmetic
