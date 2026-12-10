import A4CHNamedTargetApplication

/-! Currying a typed evaluation graph in a Boolean-valued model creates
a genuine set of function graphs, with exact application. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The genuine graph of one target's evaluation map. -/
def namedEvaluationFiber (X Y g t : bSet B) : bSet B :=
  namedGraphOfValues X Y (fun x y => bSet.pair (bSet.pair t x) y ∈ᴮ g)

theorem namedEvaluationFiber_lookup (X Y g t x y : bSet B) :
    (bSet.pair x y ∈ᴮ namedEvaluationFiber X Y g t) =
      ((x ∈ᴮ X) ⊓ (y ∈ᴮ Y)) ⊓ (bSet.pair (bSet.pair t x) y ∈ᴮ g) := by
  unfold namedEvaluationFiber
  apply namedGraphOfValues_mem
  · intro y a b
    exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl inf_le_left) bSet.bv_refl)
      bSet.bv_refl inf_le_right
  · intro x
    exact bSet.B_ext_pair_mem_right

theorem namedEvaluationFiber_congr {Γ : B} (X Y g : bSet B) {t u : bSet B}
    (h : Γ ≤ t =ᴮ u) : Γ ≤ namedEvaluationFiber X Y g t =ᴮ namedEvaluationFiber X Y g u := by
  have step {t u : bSet B} (h : Γ ≤ t =ᴮ u) :
      Γ ≤ namedEvaluationFiber X Y g t ⊆ᴮ namedEvaluationFiber X Y g u := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro a
    rw [← _root_.deduction]
    let D := Γ ⊓ (a ∈ᴮ namedEvaluationFiber X Y g t)
    have hSub : D ≤ a ∈ᴮ bSet.prod X Y :=
      bSet.mem_of_mem_subset (le_top.trans bSet.subset.mk_subset) inf_le_right
    obtain ⟨x,hx,y,hy,he⟩ := bSet.mem_prod_iff₂.mp hSub
    have hAt : D ≤ bSet.pair (bSet.pair t x) y ∈ᴮ g :=
      ((bSet.mem_congr he bSet.bv_refl inf_le_right).trans_eq (namedEvaluationFiber_lookup X Y g t x y)).trans inf_le_right
    have hApp : D ≤ bSet.pair (bSet.pair u x) y ∈ᴮ g :=
      bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (inf_le_left.trans h) bSet.bv_refl) bSet.bv_refl)
        bSet.bv_refl hAt
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
      ((le_inf (le_inf hx hy) hApp).trans_eq (namedEvaluationFiber_lookup X Y g u x y).symm)
  exact bSet.subset_ext (step h) (step (bSet.bv_symm h))

theorem namedEvaluationFiber_is_function {Γ : B} (T X Y g t : bSet B)
    (h : Γ ≤ bSet.is_function (bSet.prod T X) Y g) (ht : Γ ≤ t ∈ᴮ T) :
    Γ ≤ bSet.is_function X Y (namedEvaluationFiber X Y g t) := by
  unfold namedEvaluationFiber
  apply namedGraphOfValues_is_function
  · intro y a b
    exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl inf_le_left) bSet.bv_refl)
      bSet.bv_refl inf_le_right
  · intro x
    exact bSet.B_ext_pair_mem_right
  · intro x
    let D := Γ ⊓ (x ∈ᴮ X)
    obtain ⟨y,hy,he⟩ := namedFunction_value_exists (inf_le_left.trans h)
      (bSet.prod_mem (inf_le_left.trans ht) inf_le_right : D ≤ bSet.pair t x ∈ᴮ bSet.prod T X)
    exact le_iSup_of_le y (le_inf hy he)
  · intro D x y z hD _ hy hz
    exact bSet.eq_of_is_func_of_eq (hD.trans (h.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl hy hz

/-- The function relating target indices to their evaluation graphs. -/
def namedCurriedEvaluation (T X Y g : bSet B) : bSet B :=
  namedGraphOfValues T (bSet.functions X Y) (fun t f => f =ᴮ namedEvaluationFiber X Y g t)

private theorem curriedEvaluation_key_ext (X Y g f : bSet B) :
    bSet.B_ext (fun t => f =ᴮ namedEvaluationFiber X Y g t) := by
  intro t u
  exact bSet.bv_trans inf_le_right (namedEvaluationFiber_congr X Y g inf_le_left)

theorem namedCurriedEvaluation_lookup (T X Y g t f : bSet B) :
    (bSet.pair t f ∈ᴮ namedCurriedEvaluation T X Y g) =
      ((t ∈ᴮ T) ⊓ (f ∈ᴮ bSet.functions X Y)) ⊓ (f =ᴮ namedEvaluationFiber X Y g t) := by
  unfold namedCurriedEvaluation
  exact namedGraphOfValues_mem _ _ _ (curriedEvaluation_key_ext X Y g)
    (fun _ => bSet.B_ext_bv_eq_left) t f

theorem namedCurriedEvaluation_is_function {Γ : B} (T X Y g : bSet B)
    (h : Γ ≤ bSet.is_function (bSet.prod T X) Y g) :
    Γ ≤ bSet.is_function T (bSet.functions X Y) (namedCurriedEvaluation T X Y g) := by
  unfold namedCurriedEvaluation
  apply namedGraphOfValues_is_function _ _ _ (curriedEvaluation_key_ext X Y g)
    (fun _ => bSet.B_ext_bv_eq_left)
  · intro t
    exact le_iSup_of_le (namedEvaluationFiber X Y g t) (le_inf
      (bSet.mem_functions_iff.mpr (namedEvaluationFiber_is_function T X Y g t (inf_le_left.trans h) inf_le_right))
      bSet.bv_refl)
  · intro D t a b _ _ ha hb
    exact bSet.bv_trans ha (bSet.bv_symm hb)

def namedCurriedEvaluationTargets (T X Y g : bSet B) : bSet B :=
  bSet.image T (bSet.functions X Y) (namedCurriedEvaluation T X Y g)

theorem namedCurriedEvaluationTargets_mem {Γ : B} (T X Y g t : bSet B)
    (h : Γ ≤ bSet.is_function (bSet.prod T X) Y g) (ht : Γ ≤ t ∈ᴮ T) :
    Γ ≤ namedEvaluationFiber X Y g t ∈ᴮ namedCurriedEvaluationTargets T X Y g := by
  have hf := bSet.mem_functions_iff.mpr (namedEvaluationFiber_is_function T X Y g t h ht)
  exact bSet.mem_image_iff.mpr ⟨hf,le_iSup_of_le t (le_inf ht
    ((le_inf (le_inf ht hf) bSet.bv_refl).trans_eq (namedCurriedEvaluation_lookup T X Y g t _).symm))⟩

theorem namedCurriedEvaluationTargets_exists_index {Γ : B} (T X Y g f : bSet B)
    (hf : Γ ≤ f ∈ᴮ namedCurriedEvaluationTargets T X Y g) :
    ∃ t, (Γ ≤ t ∈ᴮ T) ∧ Γ ≤ f =ᴮ namedEvaluationFiber X Y g t := by
  obtain ⟨_,h⟩ := bSet.mem_image_iff.mp hf
  obtain ⟨t,ht⟩ := bSet.exists_convert h (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_left)
  exact ⟨t,ht.trans inf_le_left,((ht.trans inf_le_right).trans_eq
    (namedCurriedEvaluation_lookup T X Y g t f)).trans inf_le_right⟩

theorem namedCurriedEvaluationTargets_subset_functions {Γ : B} (T X Y g : bSet B) :
    Γ ≤ namedCurriedEvaluationTargets T X Y g ⊆ᴮ bSet.functions X Y := bSet.image_subset

/-- Evaluation commutes with replacing an index by its function graph. -/
theorem namedCurriedEvaluationTargets_eval {Γ : B} (X Y g f t x y : bSet B)
    (hx : Γ ≤ x ∈ᴮ X) (hy : Γ ≤ y ∈ᴮ Y)
    (hf : Γ ≤ f =ᴮ namedEvaluationFiber X Y g t) :
    Γ ⊓ (bSet.pair x y ∈ᴮ f) =
      Γ ⊓ (bSet.pair (bSet.pair t x) y ∈ᴮ g) := by
  apply le_antisymm
  · exact le_inf inf_le_left
      (((bSet.mem_congr bSet.bv_refl (inf_le_left.trans hf) inf_le_right).trans_eq
        (namedEvaluationFiber_lookup X Y g t x y)).trans inf_le_right)
  · exact le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hf))
      ((le_inf (le_inf (inf_le_left.trans hx) (inf_le_left.trans hy)) inf_le_right).trans_eq
        (namedEvaluationFiber_lookup X Y g t x y).symm))

#print axioms namedCurriedEvaluation_is_function
#print axioms namedCurriedEvaluationTargets_exists_index
#print axioms namedCurriedEvaluationTargets_eval

end A4CH

