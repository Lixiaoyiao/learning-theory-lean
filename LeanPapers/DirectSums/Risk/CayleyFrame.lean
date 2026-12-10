import LeanPapers.DirectSums.Risk.CayleyCoordinate
import Mathlib.Data.Finset.Card

/-! The coherent finite groups on smaller sets of colors used by the
finite permutation extension. -/

namespace LeanPapers.DirectSums.Risk.CayleyMark

abbrev Level (A : Type*) (n : ℕ) := {S : Finset A // S.card ≤ n}

def Level.erase {A : Type*} [DecidableEq A] {n : ℕ} (S : Level A n) (s : A) : Level A n :=
  ⟨S.val.erase s,(Finset.card_le_card (Finset.erase_subset _ _)).trans S.property⟩

def Level.inter {A : Type*} [DecidableEq A] {n : ℕ} (S T : Level A n) : Level A n :=
  ⟨S.val ∩ T.val,(Finset.card_le_card Finset.inter_subset_left).trans S.property⟩

/-- Elementary deletion data. A map toward a larger set includes the
source group, while a map toward a smaller set deletes colors. -/
structure Frame (A : Type*) [DecidableEq A] (n : ℕ) where
  Carrier : Level A n → Type
  [group (S : Level A n) : Group (Carrier S)]
  [finite (S : Level A n) : Finite (Carrier S)]
  gen (S : Level A n) : A → Carrier S
  gen_square (S : Level A n) (a : A) : gen S a * gen S a = 1
  gen_outside (S : Level A n) {a : A} : a ∉ S.val → gen S a = 1
  generates (S : Level A n) : Function.Surjective (wordValue (gen S))
  restrict (S T : Level A n) : Carrier S →* Carrier T
  restrict_gen (S T : Level A n) (a : A) :
    restrict S T (gen S a) = if a ∈ S.val ∧ a ∈ T.val then gen T a else 1

attribute [instance] Frame.group Frame.finite

section

variable {A : Type*} [DecidableEq A] {n : ℕ} (F : Frame A n)

omit [DecidableEq A] in
theorem hom_wordValue {G K : Type*} [Group G] [Group K] (f : G →* K) (gen : A → G) (w : List A) :
    f (wordValue gen w) = wordValue (f ∘ gen) w := by
  induction w with
  | nil => simp [wordValue]
  | cons a w ih =>
    change f (gen a * wordValue gen w) = f (gen a) * wordValue (f ∘ gen) w
    rw [map_mul,ih]

theorem Frame.hom_ext {K : Type*} [Group K] {S : Level A n} {f g : F.Carrier S →* K}
    (h : ∀ a, f (F.gen S a) = g (F.gen S a)) : f = g := by
  ext x
  obtain ⟨w,rfl⟩ := F.generates S x
  rw [hom_wordValue,hom_wordValue]
  exact congrArg (fun gen => wordValue gen w) (funext h)

theorem Frame.restrict_self (S : Level A n) : F.restrict S S = MonoidHom.id _ := by
  apply F.hom_ext
  intro a
  by_cases ha : a ∈ S.val
  · simp [F.restrict_gen,ha]
  · rw [F.gen_outside S ha, map_one]
    rfl

/-- Composition depends only on the retained colors. -/
theorem Frame.restrict_comp (S U T : Level A n) (h : S.val ∩ T.val ⊆ U.val) :
    (F.restrict U T).comp (F.restrict S U) = F.restrict S T := by
  apply F.hom_ext
  intro a
  simp only [MonoidHom.comp_apply,F.restrict_gen]
  by_cases hs : a ∈ S.val <;> by_cases ht : a ∈ T.val
  · have hu := h (Finset.mem_inter.mpr ⟨hs,ht⟩)
    simp [hs,hu,ht,F.restrict_gen]
  · by_cases hu : a ∈ U.val <;> simp [hs,hu,ht,F.restrict_gen]
  · simp [hs]
  · simp [hs]

theorem Frame.restrict_retract (S T : Level A n) (h : S.val ⊆ T.val) :
    (F.restrict T S).comp (F.restrict S T) = MonoidHom.id _ :=
  (F.restrict_comp S T S (fun _ ha => h (Finset.mem_inter.mp ha).1)).trans (F.restrict_self S)

theorem Frame.restrict_injective (S T : Level A n) (h : S.val ⊆ T.val) :
    Function.Injective (F.restrict S T) := by
  have hl : Function.LeftInverse (F.restrict T S) (F.restrict S T) :=
    DFunLike.congr_fun (F.restrict_retract S T h)
  exact hl.injective

theorem Frame.mem_range_of_fixed (S T : Level A n) {g : F.Carrier T}
    (h : F.restrict S T (F.restrict T S g) = g) : g ∈ (F.restrict S T).range :=
  ⟨F.restrict T S g,h⟩

/-- Intersections of old subgroup images are the images of the intersections
of their sets of retained generators. -/
theorem Frame.inclusion_range_inter (S T U : Level A n) {g : F.Carrier U}
    (hSU : S.val ⊆ U.val) (hTU : T.val ⊆ U.val)
    (hS : g ∈ (F.restrict S U).range) (hT : g ∈ (F.restrict T U).range) :
    g ∈ (F.restrict (S.inter T) U).range := by
  obtain ⟨x,rfl⟩ := hS
  obtain ⟨y,hy⟩ := hT
  have hTfix : F.restrict T U (F.restrict U T (F.restrict S U x)) = F.restrict S U x := by
    rw [← hy]
    exact congrArg (F.restrict T U) (DFunLike.congr_fun (F.restrict_retract T U hTU) y)
  refine ⟨F.restrict S (S.inter T) x,?_⟩
  have h₁ : (F.restrict U T).comp (F.restrict S U) = F.restrict S T :=
    F.restrict_comp S U T (fun a ha => hSU (Finset.mem_inter.mp ha).1)
  have h₂ : (F.restrict (S.inter T) T).comp (F.restrict S (S.inter T)) = F.restrict S T :=
    F.restrict_comp S (S.inter T) T (fun _ ha => ha)
  have h₃ : (F.restrict T U).comp (F.restrict (S.inter T) T) = F.restrict (S.inter T) U :=
    F.restrict_comp (S.inter T) T U (fun _ ha => (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2)
  calc
    F.restrict (S.inter T) U (F.restrict S (S.inter T) x) =
        F.restrict T U (F.restrict (S.inter T) T (F.restrict S (S.inter T) x)) :=
      (DFunLike.congr_fun h₃ _).symm
    _ = F.restrict T U (F.restrict S T x) := congrArg (F.restrict T U) (DFunLike.congr_fun h₂ x)
    _ = F.restrict T U (F.restrict U T (F.restrict S U x)) :=
      congrArg (F.restrict T U) (DFunLike.congr_fun h₁ x).symm
    _ = F.restrict S U x := hTfix


/-- Remove a color, then embed into the original group; the conjugate of
the removed color remains in the kernel of deletion. -/
def Frame.kernelMarker (S : Level A n) (s : A) (p : F.Carrier (S.erase s)) :
    (F.restrict S (S.erase s)).ker :=
  ⟨F.restrict (S.erase s) S p * F.gen S s * (F.restrict (S.erase s) S p)⁻¹,
    MonoidHom.mem_ker.mpr (by
      have he : s ∉ (S.erase s).val := Finset.notMem_erase s S.val
      simp [F.restrict_gen,he])⟩

end

/-- Extra retractions keep a conjugated distinguished color precisely when
its conjugator belongs to the retained subset. -/
structure Extra {A : Type*} [DecidableEq A] {n : ℕ} (F : Frame A n) where
  map (S T : Level A n) (s : A) (hT : T.val ⊆ S.val) (hs : s ∈ T.val) :
    (F.restrict S (S.erase s)).ker →* F.Carrier T
  onRange (S T : Level A n) (s : A) (hT : T.val ⊆ S.val) (hs : s ∈ T.val)
      (g : F.Carrier (T.erase s)) :
    map S T s hT hs (F.kernelMarker S s (F.restrict (T.erase s) (S.erase s) g)) =
      (F.kernelMarker T s g).val
  offRange (S T : Level A n) (s : A) (hT : T.val ⊆ S.val) (hs : s ∈ T.val)
      (g : F.Carrier (S.erase s))
      (hg : g ∉ (F.restrict (T.erase s) (S.erase s)).range) :
    map S T s hT hs (F.kernelMarker S s g) = 1

end LeanPapers.DirectSums.Risk.CayleyMark

