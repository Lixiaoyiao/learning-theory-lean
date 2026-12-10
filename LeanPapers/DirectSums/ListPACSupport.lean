import LeanPapers.DirectSums.ListOrientation
import LeanPapers.DirectSums.ListPACLower

/-! Width-bounded leave-one-out prediction on realizable labeled samples. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators Classical ENNReal
open DS

variable {X Y : Type*}

/-- An upper bound for the rank dimension computed on defined traces. -/
def DefinedAtMost (F : PartialClass X Y) (k d : ℕ) : Prop :=
  ∀ n, HasDefinedCube F k n → n ≤ d

private theorem supportRule {F : PartialClass X Y} {k d : ℕ} (hk : 0 < k)
    (hF : DefinedAtMost F k d) (S : Finset X) :
    ∃ B : X → (X → Option Y) → Finset Y,
      (∀ x f, (B x f).card ≤ k) ∧
      (∀ x ∈ S, ∀ f g, (∀ z ∈ S, z ≠ x → f z = g z) → B x f = B x g) ∧
      ∀ f ∈ F, ∀ y : X → Y, (∀ x ∈ S, f x = some (y x)) →
        (S.filter (fun x => y x ∉ B x f)).card ≤ d := by
  classical
  by_cases hS : S.Nonempty
  · let r := S.card - 1
    have hsize : Fintype.card ↥S = r+1 := by
      rw [Fintype.card_coe]
      exact (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm
    let index : ↥S ≃ Fin (r+1) := Fintype.equivFinOfCardEq hsize
    let p : Fin (r+1) ↪ X := index.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    let H : Set (Fin (r+1) → Y) := {a | ∃ f ∈ F, ∀ i, f (p i) = some (a i)}
    have hH : AtMost H k d := by
      intro m hm
      obtain ⟨q,W,hW,hrep⟩ := hm
      apply hF m
      refine ⟨q.trans p,W,hW,?_⟩
      intro a ha
      obtain ⟨v,hv,hva⟩ := hrep a ha
      obtain ⟨f,hf,hfit⟩ := hv
      exact ⟨f,hf,fun i => (hfit (q i)).trans (congrArg some (hva i).symm)⟩
    obtain ⟨predict,hwidth,hpred⟩ := exists_listOrientation hk hH
    let decode (i : Fin (r+1)) (a : Fin r → Option Y) :=
      if h : ∀ j, (a j).isSome = true then predict i (fun j => (a j).get (h j)) else ∅
    let B (x : X) (f : X → Option Y) : Finset Y :=
      if hs : x ∈ S then decode (index ⟨x,hs⟩) (deleteCoord (index ⟨x,hs⟩) (f ∘ p))
      else ∅
    refine ⟨B,?_,?_,?_⟩
    · intro x f
      unfold B
      split
      · unfold decode
        split
        · exact hwidth _ _
        · simp
      · simp
    · intro x hx f g hfg
      simp only [B,dif_pos hx]
      congr 1
      funext j
      let i := index ⟨x,hx⟩
      have hm : p (i.succAbove j) ∈ S := (index.symm (i.succAbove j)).2
      have hne : p (i.succAbove j) ≠ x := by
        intro he
        have he' : index.symm (i.succAbove j) = (⟨x,hx⟩ : ↥S) := Subtype.ext he
        have hn := congrArg index he'
        simp only [Equiv.apply_symm_apply] at hn
        exact Fin.succAbove_ne _ _ hn
      exact hfg _ hm hne
    · intro f hf y hfit
      let a : Fin (r+1) → Y := y ∘ p
      have hA : a ∈ H := ⟨f,hf,fun i => hfit (p i) (index.symm i).2⟩
      have hB (x : X) (hx : x ∈ S) : B x f = predict (index ⟨x,hx⟩) (deleteCoord (index ⟨x,hx⟩) a) := by
        let i := index ⟨x,hx⟩
        have hdel : deleteCoord i (f ∘ p) = fun j => some (deleteCoord i a j) :=
          funext fun j => hfit _ (index.symm (i.succAbove j)).2
        change (if hs : x ∈ S then decode (index ⟨x,hs⟩) (deleteCoord (index ⟨x,hs⟩) (f ∘ p))
          else ∅) = _
        rw [dif_pos hx]
        change decode i (deleteCoord i (f ∘ p)) = predict i (deleteCoord i a)
        rw [hdel]
        simp [decode]
      let bad := (Finset.univ : Finset (Fin (r+1))).filter
        (fun i => a i ∉ predict i (deleteCoord i a))
      let locate (x : X) : Fin (r+1) := if hx : x ∈ S then index ⟨x,hx⟩ else 0
      refine (Finset.card_le_card_of_injOn (t := bad) locate ?_ ?_).trans (hpred a hA)
      · intro x hx
        obtain ⟨hxS,hbad⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        have hxy : a (index ⟨x,hxS⟩) = y x := by
          change y (index.symm (index ⟨x,hxS⟩)).val = y x
          rw [Equiv.symm_apply_apply]
        simpa only [locate,dif_pos hxS,hxy,← hB x hxS] using hbad
      · intro x hx z hz he
        obtain ⟨hxS,_⟩ := Finset.mem_filter.mp hx
        obtain ⟨hzS,_⟩ := Finset.mem_filter.mp hz
        simp only [locate,dif_pos hxS,dif_pos hzS] at he
        exact congrArg Subtype.val (index.injective he)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    refine ⟨fun _ _ => ∅,fun _ _ => by simp,fun _ _ _ _ _ => rfl,?_⟩
    simp [he]

/-- The ordered indexed sample with its queried position removed. -/
def omitRecord {R : Type*} {n : ℕ} (a : Fin (n+1) → R) (i : Fin (n+1)) : List R :=
  List.ofFn (fun j => a (i.succAbove j))

/-- A single deterministic decoder has at most `d` errors over all
leave-one-out predictions on every realizable indexed sample. -/
theorem exists_listPredictor_leaveOneOut {F : PartialClass X Y} {k d : ℕ}
    (hk : 0 < k) (hF : DefinedAtMost F k d) :
    ∃ A : ListPredictor X Y, (∀ s x, (A s x).card ≤ k) ∧
      ∀ (n : ℕ) (a : Fin (n+1) → X × Y) (f : X → Option Y),
        f ∈ F → (∀ i, f (a i).1 = some (a i).2) →
          (∑ i, predictionError A (omitRecord a i,a i)) ≤ (d : ℝ≥0∞) := by
  classical
  choose B hBsize hBsame hBerr using fun S : Finset X => supportRule hk hF S
  let observed (s : List (X × Y)) (z : X) : Option Y :=
    if h : ∃ u ∈ s, u.1 = z then some h.choose.2 else none
  let support (s : List (X × Y)) (x : X) := insert x (s.toFinset.image Prod.fst)
  let A (s : List (X × Y)) (x : X) : Finset Y :=
    if h : ∃ u ∈ s, u.1 = x then {h.choose.2} else B (support s x) x (observed s)
  refine ⟨A,?_,?_⟩
  · intro s x
    unfold A
    split
    · simpa using hk
    · exact hBsize _ _ _
  · intro n a f hf hlabels
    let xs (i : Fin (n+1)) := (a i).1
    let S : Finset X := Finset.univ.image xs
    let label (x : X) : Y := (f x).getD (a 0).2
    have hLabel (i) : label (xs i) = (a i).2 := by simp [label,xs,hlabels]
    have hFit (x : X) (hx : x ∈ S) : f x = some (label x) := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      rw [hLabel]
      exact hlabels i
    have hCorrectDuplicate (i : Fin (n+1))
        (hseen : ∃ u ∈ omitRecord a i, u.1 = xs i) :
        (a i).2 ∈ A (omitRecord a i) (xs i) := by
      have hseen' := hseen.choose_spec
      have htarget : f hseen.choose.1 = some hseen.choose.2 := by
        obtain ⟨j,he⟩ := List.mem_ofFn.mp hseen'.1
        rw [← he]
        exact hlabels _
      have hAtQuery := (congrArg f hseen'.2).symm.trans htarget
      have he : (a i).2 = hseen.choose.2 :=
        Option.some.inj ((hlabels i).symm.trans hAtQuery)
      simpa only [A,dif_pos hseen,Finset.mem_singleton] using he
    have hsupport (i : Fin (n+1)) : support (omitRecord a i) (xs i) = S := by
      ext z
      simp only [support,S,Finset.mem_insert,Finset.mem_image,List.mem_toFinset,Finset.mem_univ,true_and]
      constructor
      · rintro (rfl | ⟨u,hu,hu'⟩)
        · exact ⟨i,rfl⟩
        · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
          exact ⟨i.succAbove j,hu'⟩
      · rintro ⟨j,rfl⟩
        by_cases hj : j = i
        · exact Or.inl (congrArg xs hj)
        · obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hj
          exact Or.inr ⟨a j,List.mem_ofFn.mpr ⟨b,congrArg a hb⟩,rfl⟩
    let bad := Finset.univ.filter (fun i => (a i).2 ∉ A (omitRecord a i) (xs i))
    have hnotSeen (i : Fin (n+1)) (hi : i ∈ bad) : ¬∃ u ∈ omitRecord a i, u.1 = xs i :=
      fun h => (Finset.mem_filter.mp hi).2 (hCorrectDuplicate i h)
    have hpred (i : Fin (n+1)) (hi : i ∈ bad) :
        A (omitRecord a i) (xs i) = B S (xs i) f := by
      simp only [A,dif_neg (hnotSeen i hi),hsupport]
      refine hBsame S (xs i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _ _ ?_
      intro z hz hz'
      obtain ⟨j,_,hje⟩ := Finset.mem_image.mp hz
      have hj : j ≠ i := fun he => hz' (hje.symm.trans (congrArg xs he))
      obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hj
      have hhit : ∃ u ∈ omitRecord a i, u.1 = z :=
        ⟨a j,List.mem_ofFn.mpr ⟨b,congrArg a hb⟩,hje⟩
      simp only [observed,dif_pos hhit]
      obtain ⟨t,ht⟩ := List.mem_ofFn.mp hhit.choose_spec.1
      have he := hlabels (i.succAbove t)
      rw [ht,hhit.choose_spec.2] at he
      exact he.symm
    have hcard : bad.card ≤ d := by
      refine (Finset.card_le_card_of_injOn (s := bad)
        (t := S.filter (fun x => label x ∉ B S x f)) xs ?_ ?_).trans
        (hBerr S f hf label hFit)
      · intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
        rw [hLabel,← hpred i hi]
        exact (Finset.mem_filter.mp hi).2
      · intro i hi j _ he
        by_contra! hne
        obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
        exact hnotSeen i hi ⟨a j,List.mem_ofFn.mpr ⟨b,congrArg a hb⟩,he.symm⟩
    have hsum : (∑ i, predictionError A (omitRecord a i,a i)) = (bad.card : ℝ≥0∞) := by
      simp only [bad,Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      by_cases hh : (a i).2 ∈ A (omitRecord a i) (xs i) <;> simp [predictionError,xs,hh]
    rw [hsum]
    exact_mod_cast hcard

end LeanPapers.DirectSums.Lists
