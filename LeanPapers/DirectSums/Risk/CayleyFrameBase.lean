import LeanPapers.DirectSums.Risk.CayleyFrame
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! The empty group and the one-generator groups start the finite construction. -/

namespace LeanPapers.DirectSums.Risk.CayleyMark

open Multiplicative

section

variable {A : Type} [DecidableEq A]

private abbrev baseCarrier (S : Level A 1) := S.val → Multiplicative (ZMod 2)

private def baseGen (S : Level A 1) (a : A) : baseCarrier S :=
  fun x => if x.val = a then ofAdd 1 else 1

private def baseRestrict (S T : Level A 1) : baseCarrier S →* baseCarrier T where
  toFun f x := if hx : x.val ∈ S.val then f ⟨x.val, hx⟩ else 1
  map_one' := by
    funext x
    by_cases hx : x.val ∈ S.val <;> simp [hx]
  map_mul' f g := by
    funext x
    by_cases hx : x.val ∈ S.val <;> simp [hx]

private theorem baseGen_ne_one (S : Level A 1) {a : A} (ha : a ∈ S.val) :
    baseGen S a ≠ 1 := by
  intro h
  have h' := congrArg (fun f : baseCarrier S => f ⟨a,ha⟩) h
  have hz : (1 : ZMod 2) = 0 := by simpa [baseGen] using congrArg toAdd h'
  exact one_ne_zero hz

def baseFrame (A : Type) [DecidableEq A] : Frame A 1 where
  Carrier := baseCarrier
  group _ := inferInstance
  finite S := by
    change Finite (S.val → Fin 2)
    infer_instance
  gen := baseGen
  gen_square S a := by
    funext x
    by_cases h : x.val = a
    · change baseGen S a x * baseGen S a x = 1
      simp only [baseGen, if_pos h]
      decide
    · simp [baseGen, h]
  gen_outside S a h := by
    funext x
    have hx : x.val ≠ a := fun he => h (he ▸ x.property)
    simp [baseGen, hx]
  generates S g := by
    by_cases h : (S.val : Set A).Nonempty
    · obtain ⟨a,ha⟩ := h
      have he (x : S.val) : x = ⟨a,ha⟩ :=
        Subtype.ext ((Finset.card_le_one.mp S.property) x.val x.property a ha)
      have hv : (g ⟨a,ha⟩).toAdd = 0 ∨ (g ⟨a,ha⟩).toAdd = 1 := by
        generalize (g ⟨a,ha⟩).toAdd = z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hv with hv | hv
      · refine ⟨[], ?_⟩
        funext x
        rw [he x]
        exact (congrArg ofAdd hv).symm
      · refine ⟨[a], ?_⟩
        funext x
        rw [he x]
        simpa [wordValue,baseGen] using (congrArg ofAdd hv).symm
    · refine ⟨[], ?_⟩
      funext x
      exact (h ⟨x.val,x.property⟩).elim
  restrict := baseRestrict
  restrict_gen S T a := by
    funext x
    by_cases hx : x.val = a
    · subst a
      by_cases hs : x.val ∈ S.val <;> simp [baseRestrict,baseGen,hs,x.property]
    · by_cases hs : x.val ∈ S.val <;> by_cases ha : a ∈ S.val ∧ a ∈ T.val <;>
        simp [baseRestrict,baseGen,hx,hs,ha]

theorem baseFrame_gen_ne_one (S : Level A 1) {a : A} (ha : a ∈ S.val) :
    (baseFrame A).gen S a ≠ 1 := baseGen_ne_one S ha

omit [DecidableEq A] in
private theorem base_eq_of_mem {S T : Level A 1} {s : A}
    (hT : T.val ⊆ S.val) (hs : s ∈ T.val) : T = S := by
  apply Subtype.ext
  exact Finset.Subset.antisymm hT (fun x hx => by
    have he : x = s := (Finset.card_le_one.mp S.property) x hx s (hT hs)
    exact he ▸ hs)

def baseExtra (A : Type) [DecidableEq A] : Extra (baseFrame A) where
  map S T s hT hs := ((baseFrame A).restrict S T).comp (Subgroup.subtype _)
  onRange S T s hT hs g := by
    have he := base_eq_of_mem hT hs
    subst T
    simp [(baseFrame A).restrict_self]
  offRange S T s hT hs g hg := by
    have he := base_eq_of_mem hT hs
    subst T
    exact (hg ⟨g, by simp [(baseFrame A).restrict_self]⟩).elim

end

end LeanPapers.DirectSums.Risk.CayleyMark
