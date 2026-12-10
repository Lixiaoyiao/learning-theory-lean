import LeanPapers.DirectSums.FiniteAlphabetCartesian

/-! Total background completion for prescribed PAC list width. -/

namespace LeanPapers.DirectSums.Lists

open DS

/-- Each total concept can display an ordinary label only at a point
where one underlying partial concept has that label. At every point,
one of the background labels may be chosen independently instead. -/
def backgroundCompletion {X Y : Type} (F : PartialClass X Y) (b : ℕ) :
    PartialClass X (Y ⊕ Fin b) :=
  {h | ∃ f ∈ F, ∃ g : X → Y ⊕ Fin b,
    (∀ x y, g x = Sum.inl y → f x = some y) ∧ h = fun x => some (g x)}

private def Ordinary {Y : Type} {b : ℕ} (y : Y ⊕ Fin b) : Prop := ∃ a : Y, y = Sum.inl a

private theorem fiber_two_ordinary {I Y : Type} {b : ℕ} {W : Finset (I → Y ⊕ Fin b)}
    (hW : Cube (b+1) W) {r : I → Y ⊕ Fin b} (hr : r ∈ W) (i : I) :
    ∃ v ∈ W, ∃ u ∈ W, SameOff i v r ∧ SameOff i u r ∧
      Ordinary (v i) ∧ Ordinary (u i) ∧ v i ≠ u i := by
  classical
  obtain ⟨e,he,hrows⟩ := hW.fiber r hr i
  have labelInj : Function.Injective (fun j : Fin (b+1+1) => e j i) := by
    intro j k h
    apply he
    refine eq_of_sameOff_of_eq (fun a ha => ?_) h
    exact ((hrows j).2 a ha).trans ((hrows k).2 a ha).symm
  have two : ∃ j k : Fin (b+1+1), Ordinary (e j i) ∧ Ordinary (e k i) ∧ j ≠ k := by
    by_contra hn
    let collapse (j : Fin (b+1+1)) := (e j i).elim (fun _ => none) some
    have hInj : Function.Injective collapse := by
      intro j k h
      cases hj : e j i with
      | inl y =>
        cases hk : e k i with
        | inl z =>
          by_contra hne
          exact hn ⟨j,k,⟨y,hj⟩,⟨z,hk⟩,hne⟩
        | inr z => simp [collapse,hj,hk] at h
      | inr y =>
        cases hk : e k i with
        | inl z => simp [collapse,hj,hk] at h
        | inr z =>
          apply labelInj
          have heq : y = z := by simpa [collapse,hj,hk] using h
          change e j i = e k i
          rw [hj,hk,heq]
    have hle := Fintype.card_le_of_injective collapse hInj
    simp only [Fintype.card_fin,Fintype.card_option] at hle
    omega
  obtain ⟨j,k,hj,hk,hne⟩ := two
  exact ⟨e j,(hrows j).1,e k,(hrows k).1,(hrows j).2,(hrows k).2,hj,hk,labelInj.ne hne⟩

private theorem exists_ordinary_row {I Y : Type} [Fintype I] {b : ℕ}
    {W : Finset (I → Y ⊕ Fin b)} (hW : Cube (b+1) W) :
    ∃ r ∈ W, ∀ i, Ordinary (r i) := by
  classical
  have h (S : Finset I) : ∃ r ∈ W, ∀ i ∈ S, Ordinary (r i) := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨r,hr⟩ := hW.nonempty
      exact ⟨r,hr,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨r,hr,hOrd⟩ := ih
      obtain ⟨v,hv,_,_,hSame,_,hvOrd,_,_⟩ := fiber_two_ordinary hW hr i
      refine ⟨v,hv,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hmem
      · exact hvOrd
      · rw [hSame j (fun he => hi (he ▸ hmem))]
        exact hOrd j hmem
  obtain ⟨r,hr,ho⟩ := h Finset.univ
  exact ⟨r,hr,fun i => ho i (Finset.mem_univ _)⟩

/-- A rank-(b+1) cube in the total background completion induces a
rank-one cube on the same inputs using only ordinary labels. -/
theorem HasDefinedCube.of_backgroundCompletion {X Y : Type} {F : PartialClass X Y}
    {b n : ℕ} (hn : 0 < n) (h : HasDefinedCube (backgroundCompletion F b) (b+1) n) :
    HasDefinedCube F 1 n := by
  classical
  obtain ⟨x,W,hW,hrep⟩ := h
  obtain ⟨anchor,hanchor,hOrd⟩ := exists_ordinary_row hW
  obtain ⟨default,_⟩ := hOrd ⟨0,hn⟩
  let allOrd := W.filter (fun r => ∀ i, Ordinary (r i))
  let erase (r : Fin n → Y ⊕ Fin b) (i : Fin n) := (r i).elim id (fun _ => default)
  have hTag (r : Fin n → Y ⊕ Fin b) (hr : r ∈ allOrd) (i : Fin n) :
      Sum.inl (erase r i) = r i := by
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hr).2 i
    simp [erase,ha]
  let W' := allOrd.image erase
  have hW' : Cube 1 W' := by
    refine ⟨⟨erase anchor,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hanchor,hOrd⟩)⟩,?_⟩
    intro r hr i
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨v,hv,u,hu,hvOff,huOff,hvi,hui,hne⟩ :=
      fiber_two_ordinary hW (Finset.mem_filter.mp ht).1 i
    have mem (z : Fin n → Y ⊕ Fin b) (hz : z ∈ W) (hoff : SameOff i z t) (hzi : Ordinary (z i)) :
        z ∈ allOrd := by
      refine Finset.mem_filter.mpr ⟨hz,fun j => ?_⟩
      by_cases he : j = i
      · simpa only [he] using hzi
      · rw [hoff j he]
        exact (Finset.mem_filter.mp ht).2 j
    have hv' := mem v hv hvOff hvi
    have hu' := mem u hu huOff hui
    have hErase : erase v ≠ erase u := by
      intro h
      exact hne ((hTag v hv' i).symm.trans
        ((congrArg Sum.inl (congrFun h i)).trans (hTag u hu' i)))
    let e (j : Fin 2) := if j = 0 then erase v else erase u
    refine ⟨e,?_ ,?_⟩
    · intro j k he
      by_cases hj : j = 0 <;> by_cases hk : k = 0
      · exact hj.trans hk.symm
      · exact False.elim (hErase (by simpa [e,hj,hk] using he))
      · exact False.elim (hErase (by simpa [e,hj,hk] using he.symm))
      · apply Fin.ext
        omega
    · intro j
      by_cases hj : j = 0
      · refine ⟨by simpa only [e,if_pos hj] using Finset.mem_image_of_mem erase hv',fun l hl => ?_⟩
        simp only [e,if_pos hj,erase,hvOff l hl]
      · refine ⟨by simpa only [e,if_neg hj] using Finset.mem_image_of_mem erase hu',fun l hl => ?_⟩
        simp only [e,if_neg hj,erase,huOff l hl]
  refine ⟨x,W',hW',fun r hr => ?_⟩
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨_,⟨f,hf,g,hg,rfl⟩,hFit⟩ := hrep t (Finset.mem_filter.mp ht).1
  exact ⟨f,hf,fun i => hg _ _ ((Option.some.inj (hFit i)).trans (hTag t ht i).symm)⟩

/-- Single-list learning of the ordinary class gives PAC list width
at most b+1 after adjoining b freely choosable background labels. -/
theorem PACListLearnable.backgroundCompletion {X Y : Type} {F : PartialClass X Y}
    (hF : PACListLearnable F 1) (b : ℕ) : PACListLearnable (backgroundCompletion F b) (b+1) := by
  obtain ⟨d,hd⟩ := (pacListLearnable_iff_definedAtMost Nat.one_pos).mp hF
  apply (pacListLearnable_iff_definedAtMost (Nat.succ_pos _)).mpr
  refine ⟨d,fun n h => ?_⟩
  by_cases hn : 0 < n
  · exact hd n (h.of_backgroundCompletion hn)
  · omega


theorem backgroundCompletion_total {X Y : Type} {F : PartialClass X Y} {b : ℕ} :
    ∀ f ∈ backgroundCompletion F b, ∀ x, ∃ y, f x = some y := by
  rintro _ ⟨_,_,g,_,rfl⟩ x
  exact ⟨g x,rfl⟩

/-- Defined points allow independent choices of the ordinary label
and any of the background labels. -/
theorem backgroundCompletion_cartesianShatters {X Y : Type} {F : PartialClass X Y}
    {b n : ℕ} (hb : 0 < b)
    (h : ∃ x : Fin n ↪ X, ∃ f ∈ F, ∃ labels : Fin n → Y,
      ∀ i, f (x i) = some (labels i)) :
    CartesianShatters (backgroundCompletion F b) (b+1) n := by
  classical
  obtain ⟨x,f,hF,label,hLabel⟩ := h
  let target (i : Fin n) : Fin (b+1) → Y ⊕ Fin b :=
    Fin.cons (Sum.inl (label i)) Sum.inr
  have ht (i : Fin n) : Function.Injective (target i) := by
    intro j k he
    revert he
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
    · intro _
      rfl
    · intro h
      simp [target] at h
    · intro h
      simp [target] at h
    · intro he
      have he' : j = k := by simpa [target] using he
      exact congrArg Fin.succ he'
  refine ⟨x,fun i => ⟨target i,ht i⟩,fun word => ?_⟩
  let g (z : X) : Y ⊕ Fin b :=
    if h : ∃ i, x i = z then target (Classical.choose h) (word (Classical.choose h))
    else Sum.inr ⟨0,hb⟩
  refine ⟨fun z => some (g z),⟨f,hF,g,?_,rfl⟩,fun i => ?_⟩
  · intro z y h
    by_cases he : ∃ i, x i = z
    · have heq := Classical.choose_spec he
      let j := Classical.choose he
      change x j = z at heq
      have ht' : target j (word j) = Sum.inl y := by simpa only [g,dif_pos he] using h
      have hw : label j = y := by
        let q := word j
        change target j q = Sum.inl y at ht'
        refine Fin.cases ?_ (fun q => ?_) q ht'
        · simp [target]
        · simp [target]
      rw [← heq,hLabel j,hw]
    · simp [g,he] at h
  · have hi : ∃ j, x j = x i := ⟨i,rfl⟩
    have he := x.injective (Classical.choose_spec hi)
    change some (g (x i)) = some (target i (word i))
    unfold g
    rw [dif_pos hi,he]

/-- Ordinary width-one learnability and arbitrarily large defined
supports give the exact PAC width of total background completion. -/
theorem backgroundCompletion_exactPACListWidth {X Y : Type} {F : PartialClass X Y} {b : ℕ}
    (hb : 0 < b) (hK : PACListLearnable F 1)
    (hSupport : ∀ n, ∃ x : Fin n ↪ X, ∃ f ∈ F, ∃ labels : Fin n → Y,
      ∀ i, f (x i) = some (labels i)) :
    ExactPACListWidth (backgroundCompletion F b) (b+1) := by
  refine ⟨Nat.succ_pos _,hK.backgroundCompletion b,fun k _ hk => ?_⟩
  exact not_pacListLearnable_of_unbounded_cubes (fun n =>
    (backgroundCompletion_cartesianShatters hb (hSupport n)).hasDefinedCube hk)

end LeanPapers.DirectSums.Lists
