import LeanPapers.DirectSums.SameAlphabetBackground
import LeanPapers.DirectSums.RoutedProductCompression

/-! The routed product decoder after adding freely choosable background labels. -/

namespace LeanPapers.DirectSums.Lists.RoutedProduct

open FiniteBackground

noncomputable section

variable {A : Bool → ℕ} {d : ℕ} (R : Network A d) (bg : Bool → ℕ)

private abbrev BackgroundState (d : ℕ) :=
  (Bool ⊕ Unit) ⊕ ((Bool × (Fin d → Bool)) ⊕ (Bool × Fin d))

private def clippedMenu (side : Bool) (anchor q : Input R) (prediction : Finset (Fin (A side))) :
    Finset (Fin (A side)) :=
  menu (A side) (bg side) ∪ if anchor.1 = q.1 then prediction else ∅

private theorem clippedMenu_card (hB : ∀ side, bg side ≤ A side)
    (side : Bool) (anchor q : Input R) (L : Finset (Fin (A side))) (hL : L.card ≤ 1) :
    (clippedMenu R bg side anchor q L).card ≤ bg side+1 := by
  unfold clippedMenu
  apply (Finset.card_union_le _ _).trans
  rw [card_menu (hB side)]
  apply Nat.add_le_add_left
  split
  · exact hL
  · simp

private theorem clippedMenu_background (side : Bool) (anchor q : Input R)
    (L : Finset (Fin (A side))) (y : Fin (A side)) (hy : y.val < bg side) :
    y ∈ clippedMenu R bg side anchor q L :=
  Finset.mem_union_left _ (mem_menu.mpr hy)

private theorem clippedMenu_ordinary (side : Bool) (anchor q : Input R)
    (L : Finset (Fin (A side))) (y : Fin (A side)) (hs : anchor.1 = q.1) (hy : y ∈ L) :
    y ∈ clippedMenu R bg side anchor q L :=
  Finset.mem_union_right _ (by simpa only [if_pos hs] using hy)

private def predB (side : Bool) (bits : Fin d → Bool) (M : List (TrainingRecord R)) (q : Input R) :
    Finset (Fin (A side)) :=
  match M with
  | p::L => clippedMenu R bg side (point R p.1 side) q (localMenu R side bits L q)
  | [] => menu (A side) (bg side)

private theorem predB_card (hB : ∀ side, bg side ≤ A side)
    (side : Bool) (bits : Fin d → Bool) (M : List (TrainingRecord R)) (q : Input R) :
    (predB R bg side bits M q).card ≤ bg side+1 := by
  cases M with
  | nil => exact (card_menu (hB side)).le.trans (Nat.le_succ _)
  | cons p L =>
    exact clippedMenu_card R bg hB _ _ _ _ (localMenu_card R side bits L q)

private def encodedB (late : Bool) (i : Fin d) (M : List (TrainingRecord R)) (q : Input R) :
    Finset (Fin (A (!late))) :=
  match M with
  | e::p::t::_ =>
    clippedMenu R bg (!late) (point R e.1 (!late)) q
      (colorMenu R late i [p,t] q (point R p.1 late))
  | _ => menu (A (!late)) (bg (!late))

private theorem encodedB_card (hB : ∀ side, bg side ≤ A side)
    (late : Bool) (i : Fin d) (M : List (TrainingRecord R)) (q : Input R) :
    (encodedB R bg late i M q).card ≤ bg (!late)+1 := by
  unfold encodedB
  split
  · exact clippedMenu_card R bg hB _ _ _ _ (colorMenu_card R ..)
  · exact (card_menu (hB (!late))).le.trans (Nat.le_succ _)

private def fullB (j : ℕ) (side : Bool) : Finset (Fin (A side)) :=
  menu (A side) (bg side) ∪ (R.router j side).full

private theorem fullB_card (hB : ∀ side, bg side ≤ A side) (j : ℕ) (side : Bool) :
    (fullB R bg j side).card ≤ min (A side) (bg side + R.width j side) := by
  apply le_min
  · simpa using Finset.card_le_univ (fullB R bg j side)
  · unfold fullB
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (card_menu (hB side)).le
      (R.router j side).full_card)

private def decodeB (M : List (TrainingRecord R)) (s : BackgroundState d) (q : Input R × Input R) :
    Finset (Fin (A false) × Fin (A true)) :=
  match s with
  | .inl (.inl false) => menu (A false) (bg false) ×ˢ Finset.univ
  | .inl (.inl true) => Finset.univ ×ˢ menu (A true) (bg true)
  | .inl (.inr _) =>
    match M with
    | p::t::_ =>
      let j := (point R p.1 false).1
      if j = (point R t.1 true).1 then fullB R bg j false ×ˢ fullB R bg j true else ∅
    | _ => ∅
  | .inr (.inl (false,bits)) => predB R bg false bits M q.1 ×ˢ Finset.univ
  | .inr (.inl (true,bits)) => Finset.univ ×ˢ predB R bg true bits M q.2
  | .inr (.inr (false,i)) => Finset.univ ×ˢ encodedB R bg false i M q.2
  | .inr (.inr (true,i)) => encodedB R bg true i M q.1 ×ˢ Finset.univ

private theorem decodeB_card {C : ℕ} (hB : ∀ side, bg side ≤ A side)
    (hPair : max (A false*(bg true+1)) ((bg false+1)*A true) ≤ C)
    (hSame : ∀ j,
      min (A false) (bg false+R.width j false)*min (A true) (bg true+R.width j true) ≤ C)
    (M s q) : (decodeB R bg M s q).card ≤ C := by
  have hf := (le_max_right _ _).trans hPair
  have ht := (le_max_left _ _).trans hPair
  rcases s with (side | _) | ⟨side,bits⟩ | ⟨side,i⟩
  · cases side
    · change ((menu (A false) (bg false)) ×ˢ (Finset.univ : Finset (Fin (A true)))).card ≤ _
      rw [Finset.card_product,card_menu (hB false),Finset.card_univ,Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hf
    · change ((Finset.univ : Finset (Fin (A false))) ×ˢ menu (A true) (bg true)).card ≤ _
      rw [Finset.card_product,card_menu (hB true),Finset.card_univ,Fintype.card_fin]
      exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans ht
  · simp only [decodeB]
    split
    · split
      · rw [Finset.card_product]
        exact (Nat.mul_le_mul (fullB_card R bg hB _ _) (fullB_card R bg hB _ _)).trans (hSame _)
      · simp
    · simp
  · cases side
    · change ((predB R bg false bits M q.1) ×ˢ (Finset.univ : Finset (Fin (A true)))).card ≤ _
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (predB_card R bg hB _ _ _ _)).trans hf
    · change ((Finset.univ : Finset (Fin (A false))) ×ˢ predB R bg true bits M q.2).card ≤ _
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
      exact (Nat.mul_le_mul_left _ (predB_card R bg hB _ _ _ _)).trans ht
  · cases side
    · change ((Finset.univ : Finset (Fin (A false))) ×ˢ encodedB R bg false i M q.2).card ≤ _
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
      exact (Nat.mul_le_mul_left _ (encodedB_card R bg hB _ _ _ _)).trans ht
    · change ((encodedB R bg true i M q.1) ×ˢ (Finset.univ : Finset (Fin (A true)))).card ≤ _
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (encodedB_card R bg hB _ _ _ _)).trans hf

private theorem pred_fits_decodeB (late : Bool) (bits : Fin d → Bool)
    (M : List (TrainingRecord R)) (q : TrainingRecord R)
    (h : (project R q late).2 ∈ predB R bg late bits M (point R q.1 late)) :
    q.2 ∈ decodeB R bg M (.inr (.inl (late,bits))) q.1 := by
  cases late
  · exact Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩

private theorem color_fits_decodeB (late : Bool) (i : Fin d)
    (M : List (TrainingRecord R)) (q : TrainingRecord R)
    (h : (project R q (!late)).2 ∈ encodedB R bg late i M (point R q.1 (!late))) :
    q.2 ∈ decodeB R bg M (.inr (.inr (late,i))) q.1 := by
  cases late
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩
  · exact Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩

private def ordinaryRows (side : Bool) (S : Finset (TrainingRecord R)) : Finset (TrainingRecord R) :=
  S.filter (fun r => bg side ≤ (project R r side).2.val)

private theorem to_ordinaryRows {side : Bool} {S : Finset (TrainingRecord R)}
    {r : TrainingRecord R} (hr : r ∈ S) (ho : bg side ≤ (project R r side).2.val) :
    r ∈ ordinaryRows R bg side S := Finset.mem_filter.mpr ⟨hr,ho⟩

private theorem of_ordinaryRows {side : Bool} {S : Finset (TrainingRecord R)}
    {r : TrainingRecord R} (hr : r ∈ ordinaryRows R bg side S) :
    r ∈ S ∧ bg side ≤ (project R r side).2.val := Finset.mem_filter.mp hr

private theorem no_ordinary_label {side : Bool} {S : Finset (TrainingRecord R)}
    (hs : ¬(ordinaryRows R bg side S).Nonempty) {r : TrainingRecord R} (hr : r ∈ S) :
    (project R r side).2.val < bg side :=
  Nat.lt_of_not_ge (fun hy => hs ⟨r,to_ordinaryRows R bg hr hy⟩)

private theorem chart_with_background (side : Bool) (S : Finset (TrainingRecord R))
    (h : ∃ f ∈ FiniteBackground.complete (margin R side) (bg side),
      ∀ r ∈ S, f (project R r side).1 = some (project R r side).2) :
    Nonempty (Chart R side (ordinaryRows R bg side S)) := by
  obtain ⟨_,⟨f,hF,g,hOrd,rfl⟩,hFit⟩ := h
  apply stage_chart R
  refine ⟨f,hF,fun r => ?_⟩
  obtain ⟨hS,hOrdinary⟩ := of_ordinaryRows R bg r.property
  have he : g (project R r.val side).1 = (project R r.val side).2 :=
    Option.some.inj (hFit r.val hS)
  have hp : bg side ≤ (g (project R r.val side).1).val := he.symm ▸ hOrdinary
  exact (hOrd _ hp).trans (congrArg some he)

private theorem Chart.stage_eq {side : Bool} {S : Finset (TrainingRecord R)}
    (C : Chart R side S) (p : ↥S) : (point R p.val.1 side).1 = C.stage :=
  congrArg Sigma.fst (C.point_eq R p)

private theorem fits_fullB {side : Bool} {S : Finset (TrainingRecord R)}
    (C : Chart R side (ordinaryRows R bg side S)) (r : TrainingRecord R) (hr : r ∈ S) :
    (project R r side).2 ∈ fullB R bg C.stage side := by
  by_cases hOrd : bg side ≤ (project R r side).2.val
  · let q : ↥(ordinaryRows R bg side S) := ⟨r,to_ordinaryRows R bg hr hOrd⟩
    apply Finset.mem_union_right
    have hFit := C.fits_full R q
    rw [C.stage_eq R q] at hFit
    exact hFit
  · exact Finset.mem_union_left _ (mem_menu.mpr (Nat.lt_of_not_ge hOrd))

private theorem localPrediction_fits {side : Bool} {S : Finset (TrainingRecord R)}
    (C : Chart R side S) (take : Fin d → ↥S) (bits : Fin d → Bool)
    (hFit : ∀ t, (R.router C.stage side).predict (fun i => (C.data (take i),bits i))
      (C.data t).1 = (C.data t).2) (q : ↥S) :
    (project R q.val side).2 ∈ localMenu R side bits
      (List.ofFn (fun i => (take i).val)) (point R q.val.1 side) := by
  rw [C.label_eq R q,C.point_eq R q]
  unfold localMenu
  have hm : (List.ofFn (fun i => (take i).val)).length = d := List.length_ofFn
  rw [dif_pos hm,Finset.mem_singleton]
  have hData : (fun j : Fin d => (onStage R side (C.data q).1
      ((List.ofFn (fun i => (take i).val)).get (j.cast hm.symm)),bits j)) =
      fun j => (C.data (take j),bits j) := by
    funext j
    rw [List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self,C.onStage_eq R _]
  rw [hData,hFit]

private theorem colorPrediction_fits (lateSide : Bool)
    {S T : Finset (TrainingRecord R)}
    (early : Chart R (!lateSide) S) (late : Chart R lateSide T)
    (hlt : early.stage < late.stage) (i : Fin d)
    {p q : ↥T}
    (hCode : (R.router late.stage lateSide).color i (late.data p).1 (late.data q).1 =
      ((conceptNumber R early.stage (!lateSide)) early.concept).castLE (R.earlierFits _ _ hlt _))
    (r : ↥S) :
    (project R r.val (!lateSide)).2 ∈ colorMenu R lateSide i [p.val,q.val]
      (point R r.val.1 (!lateSide)) (point R p.val.1 lateSide) := by
  rw [early.label_eq R r,early.point_eq R r,late.point_eq R p]
  dsimp only [colorMenu]
  let number := conceptNumber R early.stage (!lateSide)
  let code := (number early.concept).castLE (R.earlierFits _ _ hlt _)
  have hActual : colorOf R lateSide i p.val q.val ⟨late.stage,(late.data p).1⟩ = code :=
    (late.color_eq R i p q p).trans hCode
  rw [hActual]
  have hCode' : code.val < @functionCount (R.X early.stage) (A (!lateSide)) (R.finiteX early.stage) :=
    (number early.concept).isLt
  rw [dif_pos hCode']
  have he : (⟨code.val,hCode'⟩ : Fin (@functionCount (R.X early.stage)
      (A (!lateSide)) (R.finiteX early.stage))) = number early.concept := Fin.ext rfl
  have hRec : (conceptNumber R early.stage (!lateSide)).symm ⟨code.val,hCode'⟩ = early.concept := by
    change number.symm ⟨code.val,hCode'⟩ = _
    rw [he,Equiv.symm_apply_apply]
  rw [hRec,early.realizes]
  exact Finset.mem_singleton_self _

private theorem distinct_stage_fits (lateSide : Bool) {S : Finset (TrainingRecord R)}
    (he : (ordinaryRows R bg (!lateSide) S).Nonempty) (hl : (ordinaryRows R bg lateSide S).Nonempty)
    (early : Chart R (!lateSide) (ordinaryRows R bg (!lateSide) S))
    (late : Chart R lateSide (ordinaryRows R bg lateSide S))
    (hlt : early.stage < late.stage) :
    ∃ (M : List (TrainingRecord R)) (state : BackgroundState d),
      M.length ≤ max (d+1) 3 ∧ (∀ r ∈ M, r ∈ S) ∧
        ∀ r ∈ S, r.2 ∈ decodeB R bg M state r.1 := by
  classical
  letI := hl.to_subtype
  have hR := (R.router late.stage lateSide).route (↥(ordinaryRows R bg lateSide S)) late.data
    ⟨late.concept,late.concept_mem,late.realizes⟩
  rcases hR with ⟨take,bits,hFit⟩ | ⟨i,hColors⟩
  · obtain ⟨a,ha⟩ := hl
    let p : ↥(ordinaryRows R bg lateSide S) := ⟨a,ha⟩
    let M := List.ofFn (fun j => (take j).val)
    refine ⟨a::M,.inr (.inl (lateSide,bits)),by
      simpa only [M,List.length_cons,List.length_ofFn] using (le_max_left (d+1) 3),?_,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact (of_ordinaryRows R bg ha).1
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hmem
        exact (of_ordinaryRows R bg (take j).property).1
    · intro r hr
      apply pred_fits_decodeB R bg
      change (project R r lateSide).2 ∈
        clippedMenu R bg lateSide (point R a.1 lateSide) (point R r.1 lateSide)
          (localMenu R lateSide bits M (point R r.1 lateSide))
      by_cases hOrd : bg lateSide ≤ (project R r lateSide).2.val
      · let q : ↥(ordinaryRows R bg lateSide S) := ⟨r,to_ordinaryRows R bg hr hOrd⟩
        exact clippedMenu_ordinary R bg _ _ _ _ _
          ((late.stage_eq R p).trans (late.stage_eq R q).symm)
          (localPrediction_fits R late take bits hFit q)
      · exact clippedMenu_background R bg _ _ _ _ _ (Nat.lt_of_not_ge hOrd)
  · obtain ⟨a,ha⟩ := he
    let anchor : ↥(ordinaryRows R bg (!lateSide) S) := ⟨a,ha⟩
    let code := ((conceptNumber R early.stage (!lateSide)) early.concept).castLE (R.earlierFits _ _ hlt _)
    obtain ⟨p,q,hCode⟩ := hColors code
    refine ⟨[a,p.val,q.val],.inr (.inr (lateSide,i)),le_max_right _ _,?_,?_⟩
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (of_ordinaryRows R bg ha).1
      · exact (of_ordinaryRows R bg p.property).1
      · exact (of_ordinaryRows R bg q.property).1
    · intro r hr
      apply color_fits_decodeB R bg
      change (project R r (!lateSide)).2 ∈
        clippedMenu R bg (!lateSide) (point R a.1 (!lateSide)) (point R r.1 (!lateSide))
          (colorMenu R lateSide i [p.val,q.val] (point R r.1 (!lateSide)) (point R p.val.1 lateSide))
      by_cases hOrd : bg (!lateSide) ≤ (project R r (!lateSide)).2.val
      · let t : ↥(ordinaryRows R bg (!lateSide) S) := ⟨r,to_ordinaryRows R bg hr hOrd⟩
        exact clippedMenu_ordinary R bg _ _ _ _ _
          ((early.stage_eq R anchor).trans (early.stage_eq R t).symm)
          (colorPrediction_fits R lateSide early late hlt i hCode t)
      · exact clippedMenu_background R bg _ _ _ _ _ (Nat.lt_of_not_ge hOrd)

/-- Routing ordinary records while keeping background labels in the
menus gives the sharper finite-label compression upper bounds. -/
theorem backgroundCompressible {C : ℕ} (hB : ∀ side, bg side ≤ A side)
    (hPair : max (A false*(bg true+1)) ((bg false+1)*A true) ≤ C)
    (hSame : ∀ j,
      min (A false) (bg false+R.width j false)*min (A true) (bg true+R.width j true) ≤ C) :
    Compressible (product (FiniteBackground.complete (margin R false) (bg false))
      (FiniteBackground.complete (margin R true) (bg true))) C := by
  classical
  refine ⟨⟨max (d+1) 3,BackgroundState d,inferInstance,decodeB R bg,decodeB_card R bg hB hPair hSame,?_⟩⟩
  intro S hRep
  by_cases hLeft : (ordinaryRows R bg false S).Nonempty
  · by_cases hRight : (ordinaryRows R bg true S).Nonempty
    · obtain ⟨_,⟨f,hF,g,hG,rfl⟩,hFit⟩ := hRep
      have hm (r : TrainingRecord R) (hr : r ∈ S) :
          f r.1.1 = some r.2.1 ∧ g r.1.2 = some r.2.2 := by
        have he := hFit r hr
        change pairLabels (f r.1.1) (g r.1.2) = some r.2 at he
        rcases h₁ : f r.1.1 with _ | u <;> rcases h₂ : g r.1.2 with _ | v <;>
          simp [pairLabels,h₁,h₂] at he ⊢
        exact ⟨by simpa using congrArg Prod.fst he,by simpa using congrArg Prod.snd he⟩
      obtain ⟨left⟩ := chart_with_background R bg false S ⟨f,hF,fun r hr => (hm r hr).1⟩
      obtain ⟨right⟩ := chart_with_background R bg true S ⟨g,hG,fun r hr => (hm r hr).2⟩
      rcases lt_trichotomy left.stage right.stage with h | he | h
      · exact distinct_stage_fits R bg true hLeft hRight left right h
      · obtain ⟨p,hp⟩ := hLeft
        obtain ⟨q,hq⟩ := hRight
        have hP := left.stage_eq R ⟨p,hp⟩
        have hQ := right.stage_eq R ⟨q,hq⟩
        refine ⟨[p,q],.inl (.inr ()),by simp,?_,fun r hr => ?_⟩
        · intro s hs
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
          rcases hs with rfl | rfl
          · exact (of_ordinaryRows R bg hp).1
          · exact (of_ordinaryRows R bg hq).1
        · dsimp only [decodeB]
          rw [hP,hQ,if_pos he]
          exact Finset.mem_product.mpr ⟨fits_fullB R bg left r hr,he.symm ▸ fits_fullB R bg right r hr⟩
      · exact distinct_stage_fits R bg false hRight hLeft right left h
    · refine ⟨[],.inl (.inl true),by simp,by simp,fun r hr => ?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,mem_menu.mpr (no_ordinary_label R bg hRight hr)⟩
  · refine ⟨[],.inl (.inl false),by simp,by simp,fun r hr => ?_⟩
    exact Finset.mem_product.mpr ⟨mem_menu.mpr (no_ordinary_label R bg hLeft hr),Finset.mem_univ _⟩

end

end LeanPapers.DirectSums.Lists.RoutedProduct
