import LeanPapers.DirectSums.PoweredBlockRouting
import LeanPapers.DirectSums.CompressionPAC

/-! A global constant-record scheme assembled from local record routers. -/

namespace LeanPapers.DirectSums.Lists

namespace RoutedProduct

noncomputable section

def functionCount (X : Type) (n : ℕ) [Fintype X] : ℕ := by
  classical
  exact Fintype.card (X → Option (Fin n))

structure Network (A : Bool → ℕ) (d : ℕ) where
  X : ℕ → Type
  finiteX : ∀ j, Fintype (X j)
  F : ∀ j (side : Bool), PartialClass (X j) (Fin (A side))
  width : ℕ → Bool → ℕ
  palette : ℕ → ℕ
  router : ∀ j side, BlockRouter (F j side) d (palette j) (width j side)
  earlierFits : ∀ i j, i < j → ∀ side,
    @functionCount (X i) (A side) (finiteX i) ≤ palette j

variable {A : Bool → ℕ} {d : ℕ} (R : Network A d)

abbrev Input := Σ j, R.X j

abbrev TrainingRecord := (Input R × Input R) × (Fin (A false) × Fin (A true))

def localAt (j : ℕ) (fallback : R.X j) (x : Input R) : R.X j :=
  if h : x.1 = j then cast (congrArg R.X h) x.2 else fallback

def restrictConcept (j : ℕ) (side : Bool) (f : R.X j → Option (Fin (A side)))
    (x : Input R) : Option (Fin (A side)) :=
  if h : x.1 = j then f (cast (congrArg R.X h) x.2) else none

def margin (side : Bool) : PartialClass (Input R) (Fin (A side)) :=
  {g | ∃ j, ∃ f ∈ R.F j side, g = restrictConcept R j side f}

def point (x : Input R × Input R) (side : Bool) : Input R :=
  if side then x.2 else x.1

def project (r : TrainingRecord R) : (side : Bool) → Input R × Fin (A side)
  | false => (r.1.1,r.2.1)
  | true => (r.1.2,r.2.2)

theorem project_point (r : TrainingRecord R) (s : Bool) :
    (project R r s).1 = point R r.1 s := by cases s <;> rfl

private abbrev MessageState (d : ℕ) :=
  Unit ⊕ ((Bool × (Fin d → Bool)) ⊕ (Bool × Fin d))

def onStage {j : ℕ} (side : Bool) (fallback : R.X j) (r : TrainingRecord R) :
    R.X j × Fin (A side) :=
  (localAt R j fallback (project R r side).1,(project R r side).2)

def localMenu (side : Bool) (bits : Fin d → Bool) (M : List (TrainingRecord R))
    (x : Input R) : Finset (Fin (A side)) :=
  if h : M.length = d then
    {(R.router x.1 side).predict
      (fun i => (onStage R side x.2 (M.get (i.cast h.symm)),bits i)) x.2}
  else ∅

theorem localMenu_card (side : Bool) (bits : Fin d → Bool) (M : List (TrainingRecord R))
    (x : Input R) : (localMenu R side bits M x).card ≤ 1 := by
  unfold localMenu
  split <;> simp

noncomputable def conceptNumber (j : ℕ) (side : Bool) :
    (R.X j → Option (Fin (A side))) ≃ Fin (@functionCount (R.X j) (A side) (R.finiteX j)) := by
  classical
  letI := R.finiteX j
  letI : DecidableEq (R.X j) := Classical.decEq _
  exact Fintype.equivFin _

def colorOf (later : Bool) (coordinate : Fin d)
    (a b : TrainingRecord R) (y : Input R) : Fin (R.palette y.1) :=
  (R.router y.1 later).color coordinate
    (onStage R later y.2 a).1 (onStage R later y.2 b).1

def colorMenu (later : Bool) (coordinate : Fin d) (M : List (TrainingRecord R))
    (earlierPoint laterPoint : Input R) : Finset (Fin (A (!later))) :=
  match M with
  | a::b::_ =>
    let value := colorOf R later coordinate a b laterPoint
    let number := conceptNumber R earlierPoint.1 (!later)
    if h : value.val < @functionCount (R.X earlierPoint.1) (A (!later)) (R.finiteX earlierPoint.1) then
      (number.symm ⟨value.val,h⟩ earlierPoint.2).elim ∅ (fun z => {z})
    else ∅
  | _ => ∅

theorem colorMenu_card (later : Bool) (i : Fin d) (M : List (TrainingRecord R))
    (x y : Input R) : (colorMenu R later i M x y).card ≤ 1 := by
  have hOne (z : Option (Fin (A (!later)))) : (z.elim (∅ : Finset _) (fun a => {a})).card ≤ 1 := by
    cases z <;> simp
  unfold colorMenu
  split
  · dsimp only
    split
    · exact hOne _
    · simp
  · simp

private def decode (M : List (TrainingRecord R)) (state : MessageState d)
    (q : Input R × Input R) : Finset (Fin (A false) × Fin (A true)) :=
  match state with
  | .inl _ =>
    if q.1.1 = q.2.1 then (R.router q.1.1 false).full ×ˢ (R.router q.2.1 true).full else ∅
  | .inr (.inl (false,bits)) => localMenu R false bits M q.1 ×ˢ Finset.univ
  | .inr (.inl (true,bits)) => Finset.univ ×ˢ localMenu R true bits M q.2
  | .inr (.inr (false,i)) => Finset.univ ×ˢ colorMenu R false i M q.2 q.1
  | .inr (.inr (true,i)) => colorMenu R true i M q.1 q.2 ×ˢ Finset.univ

private theorem decode_card {C : ℕ} (hA : ∀ side, A side ≤ C)
    (hW : ∀ j, R.width j false * R.width j true ≤ C)
    (M : List (TrainingRecord R)) (state : MessageState d) (q : Input R × Input R) :
    (decode R M state q).card ≤ C := by
  rcases state with _ | ⟨side,bits⟩ | ⟨side,i⟩
  · dsimp [decode]
    split
    · rename_i h
      rw [Finset.card_product]
      exact (Nat.mul_le_mul (R.router q.1.1 false).full_card (R.router q.2.1 true).full_card).trans
        (by simpa only [← h] using hW q.1.1)
    · simp
  · cases side
    · change ((localMenu R false bits M q.1) ×ˢ Finset.univ).card ≤ C
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
      exact ((Nat.mul_le_mul_right _ (localMenu_card R false bits M q.1)).trans_eq (one_mul _)).trans (hA true)
    · change (Finset.univ ×ˢ localMenu R true bits M q.2).card ≤ C
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
      exact ((Nat.mul_le_mul_left _ (localMenu_card R true bits M q.2)).trans_eq (mul_one _)).trans (hA false)
  · cases side
    · change (Finset.univ ×ˢ colorMenu R false i M q.2 q.1).card ≤ C
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
      exact ((Nat.mul_le_mul_left _ (colorMenu_card R false i M q.2 q.1)).trans_eq (mul_one _)).trans (hA false)
    · change ((colorMenu R true i M q.1 q.2) ×ˢ Finset.univ).card ≤ C
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
      exact ((Nat.mul_le_mul_right _ (colorMenu_card R true i M q.1 q.2)).trans_eq (one_mul _)).trans (hA true)

private theorem mem_predict_decode (later : Bool) (bits : Fin d → Bool)
    (M : List (TrainingRecord R)) (r : TrainingRecord R) :
    r.2 ∈ decode R M (.inr (.inl (later,bits))) r.1 ↔
      (project R r later).2 ∈ localMenu R later bits M (point R r.1 later) := by
  cases later <;> simp [decode,project,point]

private theorem mem_color_decode (later : Bool) (i : Fin d)
    (M : List (TrainingRecord R)) (r : TrainingRecord R) :
    r.2 ∈ decode R M (.inr (.inr (later,i))) r.1 ↔
      (project R r (!later)).2 ∈ colorMenu R later i M
        (point R r.1 (!later)) (point R r.1 later) := by
  rcases r with ⟨⟨x,y⟩,⟨u,v⟩⟩
  cases later
  · change (u,v) ∈ Finset.univ ×ˢ colorMenu R false i M y x ↔ v ∈ colorMenu R false i M y x
    exact ⟨fun h => (Finset.mem_product.mp h).2,fun h => Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩⟩
  · change (u,v) ∈ colorMenu R true i M x y ×ˢ Finset.univ ↔ u ∈ colorMenu R true i M x y
    exact ⟨fun h => (Finset.mem_product.mp h).1,fun h => Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩⟩

structure Chart (side : Bool) (S : Finset (TrainingRecord R)) where
  stage : ℕ
  data : ↥S → R.X stage × Fin (A side)
  data_eq : ∀ p, project R p.val side = (⟨stage,(data p).1⟩,(data p).2)
  concept : R.X stage → Option (Fin (A side))
  concept_mem : concept ∈ R.F stage side
  realizes : ∀ p, concept (data p).1 = some (data p).2

theorem stage_chart (side : Bool) (S : Finset (TrainingRecord R))
    (h : ∃ g ∈ margin R side,
      ∀ p : ↥S, g (project R p.val side).1 = some (project R p.val side).2) :
    Nonempty (Chart R side S) := by
  obtain ⟨_,⟨j,f,hf,rfl⟩,hfit⟩ := h
  have he (p : ↥S) : (project R p.val side).1.1 = j := by
    by_contra hp
    have := hfit p
    simp [restrictConcept,hp] at this
  let data (p : ↥S) : R.X j × Fin (A side) :=
    (cast (congrArg R.X (he p)) (project R p.val side).1.2,(project R p.val side).2)
  have hcast (x : Input R) (h : x.1 = j) :
      (⟨j,cast (congrArg R.X h) x.2⟩ : Input R) = x := by
    rcases x with ⟨i,x⟩
    dsimp at h
    subst i
    rfl
  refine ⟨⟨j,data,fun p => Prod.ext (hcast _ (he p)).symm rfl,f,hf,fun p => ?_⟩⟩
  simpa only [restrictConcept,dif_pos (he p)] using hfit p

theorem Chart.point_eq {side : Bool} {S : Finset (TrainingRecord R)}
    (C : Chart R side S) (p : ↥S) :
    point R p.val.1 side = ⟨C.stage,(C.data p).1⟩ :=
  (project_point R _ _).symm.trans (congrArg Prod.fst (C.data_eq p))

theorem Chart.label_eq {side : Bool} {S : Finset (TrainingRecord R)}
    (C : Chart R side S) (p : ↥S) :
    (project R p.val side).2 = (C.data p).2 :=
  congrArg Prod.snd (C.data_eq p)

theorem Chart.onStage_eq {side : Bool} {S : Finset (TrainingRecord R)}
    (C : Chart R side S) (fallback : R.X C.stage) (p : ↥S) :
    onStage R side fallback p.val = C.data p := by
  unfold onStage
  rw [C.data_eq p]
  simp [localAt]

theorem Chart.fits_full {side : Bool} {S : Finset (TrainingRecord R)}
    (C : Chart R side S) (p : ↥S) :
    (project R p.val side).2 ∈ (R.router (point R p.val.1 side).1 side).full := by
  rw [C.label_eq R p,C.point_eq R p]
  exact (R.router C.stage side).full_fit C.concept C.concept_mem _ _ (C.realizes p)

theorem Chart.color_eq {side : Bool} {S : Finset (TrainingRecord R)}
    (C : Chart R side S) (i : Fin d) (p q t : ↥S) :
    colorOf R side i p.val q.val ⟨C.stage,(C.data t).1⟩ =
      (R.router C.stage side).color i (C.data p).1 (C.data q).1 := by
  unfold colorOf
  rw [C.onStage_eq R _ p,C.onStage_eq R _ q]

private theorem different_stages (later : Bool) {S : Finset (TrainingRecord R)}
    (hs : S.Nonempty) (early : Chart R (!later) S) (late : Chart R later S)
    (hlt : early.stage < late.stage) :
    ∃ (M : List (TrainingRecord R)) (state : MessageState d),
      M.length ≤ max d 2 ∧ (∀ r ∈ M, r ∈ S) ∧
        ∀ r ∈ S, r.2 ∈ decode R M state r.1 := by
  classical
  letI : Nonempty (↥S) := hs.to_subtype
  have hroute := (R.router late.stage later).route (↥S) late.data
    ⟨late.concept,late.concept_mem,late.realizes⟩
  rcases hroute with ⟨take,bits,hFit⟩ | ⟨i,hCol⟩
  · let message := List.ofFn (fun i => (take i).val)
    refine ⟨message,.inr (.inl (later,bits)),by
      simpa only [message,List.length_ofFn] using le_max_left d 2,?_,?_⟩
    · intro row hrow
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hrow
      exact (take j).property
    · intro r hr
      let q : ↥S := ⟨r,hr⟩
      rw [mem_predict_decode]
      change (project R q.val later).2 ∈ localMenu R later bits message (point R q.val.1 later)
      rw [late.label_eq R q,late.point_eq R q]
      unfold localMenu
      have hm : message.length = d := List.length_ofFn
      rw [dif_pos hm,Finset.mem_singleton]
      have hData : (fun j : Fin d => (onStage R later (late.data q).1
          (message.get (j.cast hm.symm)),bits j)) = fun j => (late.data (take j),bits j) := by
        funext j
        have Hg : message.get (j.cast hm.symm) = (take j).val := by
          change (List.ofFn (fun i => (take i).val)).get (j.cast hm.symm) = (take j).val
          rw [List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self]
        rw [Hg,late.onStage_eq R _]
      rw [hData,hFit]
  · let number := conceptNumber R early.stage (!later)
    let code := (number early.concept).castLE (R.earlierFits _ _ hlt _)
    obtain ⟨p,q,hpq⟩ := hCol code
    refine ⟨[p.val,q.val],.inr (.inr (later,i)),by
      exact le_max_right d 2,?_,?_⟩
    · intro row hrow
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrow
      rcases hrow with rfl | rfl
      · exact p.property
      · exact q.property
    · intro r hr
      let t : ↥S := ⟨r,hr⟩
      rw [mem_color_decode]
      change (project R t.val (!later)).2 ∈ colorMenu R later i [p.val,q.val]
        (point R t.val.1 (!later)) (point R t.val.1 later)
      rw [early.label_eq R t,early.point_eq R t,late.point_eq R t]
      dsimp only [colorMenu]
      have hActual : colorOf R later i p.val q.val ⟨late.stage,(late.data t).1⟩ = code :=
        (late.color_eq R i p q t).trans hpq
      rw [hActual]
      have hCode : code.val < @functionCount (R.X early.stage) (A (!later)) (R.finiteX early.stage) :=
        (number early.concept).isLt
      rw [dif_pos hCode]
      have hEq : (⟨code.val,hCode⟩ : Fin (@functionCount (R.X early.stage)
          (A (!later)) (R.finiteX early.stage))) = number early.concept := Fin.ext rfl
      have hRec : (conceptNumber R early.stage (!later)).symm ⟨code.val,hCode⟩ = early.concept := by
        change number.symm ⟨code.val,hCode⟩ = _
        rw [hEq,Equiv.symm_apply_apply]
      rw [hRec,early.realizes]
      exact Finset.mem_singleton_self _

/-- Staggered local routers yield a product scheme. Cross-stage samples
either predict the later component from a bounded tuple, or use its
pair color to transmit the earlier concept. -/
theorem compressible {C : ℕ} (hA : ∀ side, A side ≤ C)
    (hW : ∀ j, R.width j false * R.width j true ≤ C) :
    Compressible (product (margin R false) (margin R true)) C := by
  classical
  refine ⟨⟨max d 2,MessageState d,inferInstance,decode R,decode_card R hA hW,?_⟩⟩
  intro S hRep
  by_cases hs : S.Nonempty
  · obtain ⟨_,⟨f,hf,g,hg,rfl⟩,hfit⟩ := hRep
    have hm (p : ↥S) :
        f p.val.1.1 = some p.val.2.1 ∧ g p.val.1.2 = some p.val.2.2 := by
      have he := hfit p.val p.property
      change pairLabels (f p.val.1.1) (g p.val.1.2) = some p.val.2 at he
      rcases h₁ : f p.val.1.1 with _ | u <;> rcases h₂ : g p.val.1.2 with _ | v <;>
        simp [pairLabels,h₁,h₂] at he ⊢
      exact ⟨by simpa using congrArg Prod.fst he,by simpa using congrArg Prod.snd he⟩
    obtain ⟨left⟩ := stage_chart R false S ⟨f,hf,fun p => (hm p).1⟩
    obtain ⟨right⟩ := stage_chart R true S ⟨g,hg,fun p => (hm p).2⟩
    rcases lt_trichotomy left.stage right.stage with h | he | h
    · exact different_stages R true hs left right h
    · refine ⟨[],.inl (),by simp,by simp,fun r hr => ?_⟩
      let q : ↥S := ⟨r,hr⟩
      have hstage : r.1.1.1 = r.1.2.1 :=
        (congrArg Sigma.fst (left.point_eq R q)).trans
          (he.trans (congrArg Sigma.fst (right.point_eq R q)).symm)
      simp only [decode,if_pos hstage,Finset.mem_product]
      exact ⟨left.fits_full R q,right.fits_full R q⟩
    · exact different_stages R false hs right left h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨[],.inl (),by simp,by simp,by simp⟩

end

end RoutedProduct
end LeanPapers.DirectSums.Lists
