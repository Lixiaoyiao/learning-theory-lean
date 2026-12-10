import LeanPapers.DirectSums.DSMixedTraceReduction
import LeanPapers.DirectSums.DSMixedTagTheorem
import Mathlib.Data.Set.Card

/-! Theorem 7.1 and its connected-component reduction for repeated queries. -/

namespace LeanPapers.DirectSums.DS

open scoped Classical
noncomputable section

/-- Inputs at which more than two distinct labels are realized by the class. -/
def nonbinaryInputs {X Y : Type*} (F : Set (X → Y)) : Set X :=
  {x | 2 < ((fun f => f x) '' F).encard}

private theorem exists_cube_component_constant_on_repetitions {X Y Z L : Type*}
    {F : Set (X → Y)} {G : Set (Z → L)} {n : ℕ} {x : Fin n ↪ X × Z}
    {rows : Finset (Fin n → Y × L)} (hc : Cube 1 rows)
    (hFit : ∀ w ∈ rows, ∃ h ∈ product F G, ∀ j, w j = h (x j)) :
    ∃ C ⊆ rows, Cube 1 C ∧ ∀ u ∈ C, ∀ v ∈ C, ∀ i j, i ≠ j →
      (x i).1 = (x j).1 → (u i).1 = (v i).1 := by
  obtain ⟨root,hr⟩ := hc.nonempty
  let Step (u v : Fin n → Y × L) : Prop :=
    u ∈ rows ∧ v ∈ rows ∧ ∃ i, SameOff i v u
  let C := rows.filter (Relation.ReflTransGen Step root)
  have hroot : root ∈ C := Finset.mem_filter.mpr ⟨hr,.refl⟩
  have hSub : C ⊆ rows := Finset.filter_subset _ _
  refine ⟨C,hSub,cube_one_iff.mpr ⟨⟨root,hroot⟩,?_⟩,?_⟩
  · intro u hu i
    obtain ⟨w,hw,hne,hoff⟩ := (cube_one_iff.mp hc).2 u (hSub hu) i
    have hStep : Step u w := ⟨hSub hu,hw,i,hoff⟩
    exact ⟨w,Finset.mem_filter.mpr ⟨hw,(Finset.mem_filter.mp hu).2.tail hStep⟩,hne,hoff⟩
  · intro u hu v hv i j hij hx
    have hEq (w : Fin n → Y × L) (hw : w ∈ rows) : (w i).1 = (w j).1 := by
      obtain ⟨_,⟨f,hf,g,hg,rfl⟩,h⟩ := hFit w hw
      exact (congrArg Prod.fst (h i)).trans ((congrArg f hx).trans (congrArg Prod.fst (h j)).symm)
    have hStep (a b : Fin n → Y × L) (hab : Step a b) : (b i).1 = (a i).1 := by
      obtain ⟨ha,hb,k,hOff⟩ := hab
      by_cases hki : k = i
      · subst k
        exact (hEq b hb).trans ((congrArg Prod.fst (hOff j hij.symm)).trans (hEq a ha).symm)
      · exact congrArg Prod.fst (hOff i (Ne.symm hki))
    have hPath (w : Fin n → Y × L) (hw : Relation.ReflTransGen Step root w) :
        (w i).1 = (root i).1 := by
      induction hw with
      | refl => rfl
      | @tail a b _ hab ih => exact (hStep a b hab).trans ih
    exact (hPath u (Finset.mem_filter.mp hu).2).trans (hPath v (Finset.mem_filter.mp hv).2).symm

/-- The left marginal of an eight-position product witness has at least
three positions with more than two observed labels. -/
theorem product_eight_nonbinary_positions_left {X Y Z L : Type*}
    {F : Set (X → Y)} {G : Set (Z → L)} (hF : AtMost F 1 3) (hG : AtMost G 1 3)
    {x : Fin 8 ↪ X × Z} {rows : Finset (Fin 8 → Y × L)}
    (hc : Cube 1 rows) (hFit : ∀ w ∈ rows, ∃ h ∈ product F G, ∀ j, w j = h (x j)) :
    3 ≤ (Finset.univ.filter (fun i : Fin 8 => 2 < (rows.image (fun w => (w i).1)).card)).card :=
  product_eight_nonbinary_positions_left_of_twoTag
    (fun V hNE hDS => twoTagTrace_low_activity V hNE hDS) hF hG hc hFit

/-- Both marginals of an eight-position product witness have at least
three positions with more than two observed labels. -/
theorem product_eight_nonbinary_positions {X Y Z L : Type*}
    {F : Set (X → Y)} {G : Set (Z → L)} (hF : AtMost F 1 3) (hG : AtMost G 1 3)
    {x : Fin 8 ↪ X × Z} {rows : Finset (Fin 8 → Y × L)}
    (hc : Cube 1 rows) (hFit : ∀ w ∈ rows, ∃ h ∈ product F G, ∀ j, w j = h (x j)) :
    (3 ≤ (Finset.univ.filter (fun i : Fin 8 => 2 < (rows.image (fun w => (w i).1)).card)).card) ∧
      (3 ≤ (Finset.univ.filter (fun i : Fin 8 => 2 < (rows.image (fun w => (w i).2)).card)).card) := by
  refine ⟨product_eight_nonbinary_positions_left hF hG hc hFit,?_⟩
  let swapRow (w : Fin 8 → Y × L) (i : Fin 8) := (w i).swap
  let swapped := rows.image swapRow
  let x' := x.trans (Equiv.prodComm X Z).toEmbedding
  have hInj : Function.Injective swapRow :=
    fun a b h => funext (fun i => congrArg Prod.swap (congrFun h i))
  have hC' : Cube 1 swapped := by
    refine ⟨hc.nonempty.image _,fun a ha i => ?_⟩
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e,he,h⟩ := hc.fiber b hb i
    exact ⟨swapRow ∘ e,hInj.comp he,fun s => ⟨Finset.mem_image_of_mem _ (h s).1,
      fun j hj => congrArg Prod.swap ((h s).2 j hj)⟩⟩
  have hFit' (a : Fin 8 → L × Y) (ha : a ∈ swapped) :
      ∃ g ∈ product G F, ∀ i, a i = g (x' i) := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,⟨f,hf,g,hg,rfl⟩,h⟩ := hFit w hw
    exact ⟨fun z => (g z.1,f z.2),⟨g,hg,f,hf,rfl⟩,fun i => congrArg Prod.swap (h i)⟩
  simpa only [swapped,Finset.image_image,Function.comp_def,swapRow,Prod.fst_swap] using
    product_eight_nonbinary_positions_left hG hF hC' hFit'

/-- If the first factor has at most two nonbinary inputs, eight product
directions are impossible even when some marginal queries repeat. -/
theorem ordinary_product_atMost_seven_of_two_nonbinary_left {X Y Z L : Type*}
    {F : Set (X → Y)} {G : Set (Z → L)} (hF : AtMost F 1 3) (hG : AtMost G 1 3)
    (hNonbinary : (nonbinaryInputs F).encard ≤ 2) : AtMost (product F G) 1 7 := by
  intro n hn
  by_contra! h
  obtain ⟨x,rows,hc,hFit⟩ := hn.lowerLength (by omega : 8 ≤ n)
  obtain ⟨C,hSub,hC,hFix⟩ := exists_cube_component_constant_on_repetitions hc hFit
  let D := (Finset.univ : Finset (Fin 8)).filter (fun i => 2 < (C.image (fun w => (w i).1)).card)
  have h₃ : 3 ≤ D.card :=
    product_eight_nonbinary_positions_left hF hG hC (fun w hw => hFit w (hSub hw))
  let pos (i : Fin 8) := (x i).1
  have hInj : Set.InjOn pos (↑D : Set (Fin 8)) := by
    intro i hi j hj he
    by_contra hne
    obtain ⟨w,hw⟩ := hC.nonempty
    have hOne : C.image (fun a => (a i).1) ⊆ ({(w i).1} : Finset Y) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_singleton.mpr (hFix z hz w hw i j hne he)
    have hcap := Finset.card_le_card hOne
    have hbig : 2 < (C.image (fun a => (a i).1)).card := (Finset.mem_filter.mp hi).2
    simp only [Finset.card_singleton] at hcap
    omega
  have hMap : Set.MapsTo pos (↑D : Set (Fin 8)) (nonbinaryInputs F) := by
    intro i hi
    let R := C.image (fun w => (w i).1)
    have hCover : (↑R : Set Y) ⊆ (fun f => f (pos i)) '' F := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨_,⟨f,hf,g,hg,rfl⟩,h'⟩ := hFit w (hSub hw)
      exact ⟨f,hf,(congrArg Prod.fst (h' i)).symm⟩
    have hBig : 2 < R.card := (Finset.mem_filter.mp hi).2
    have hENat : 2 < (↑R : Set Y).encard := by exact_mod_cast hBig
    exact hENat.trans_le (Set.encard_le_encard hCover)
  have h₂ := (Set.encard_le_encard_of_injOn hMap hInj).trans hNonbinary
  have h₂' : D.card ≤ 2 := by exact_mod_cast h₂
  omega

/-- The same seven-direction bound when the second factor has at most
two nonbinary inputs. -/
theorem ordinary_product_atMost_seven_of_two_nonbinary_right {X Y Z L : Type*}
    {F : Set (X → Y)} {G : Set (Z → L)} (hF : AtMost F 1 3) (hG : AtMost G 1 3)
    (hNonbinary : (nonbinaryInputs G).encard ≤ 2) : AtMost (product F G) 1 7 :=
  fun n hn => ordinary_product_atMost_seven_of_two_nonbinary_left hG hF hNonbinary n hn.swap

end
end LeanPapers.DirectSums.DS
