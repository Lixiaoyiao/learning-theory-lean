import LeanPapers.DirectSums.DirectedGirth
import LeanPapers.DirectSums.OrderedSeedRamsey
import LeanPapers.DirectSums.SpectrumBlocks
import Mathlib.Data.Fintype.Pigeonhole

/-! Finite ordered seed blocks and their one-record prediction property. -/

namespace LeanPapers.DirectSums

namespace SeedWalk

theorem map {X Y : Type} {A : X → X → Prop} {B : Y → Y → Prop} {n : ℕ} {x y : X}
    (p : SeedWalk A n x y) (f : X → Y) (h : ∀ u v, A u v → B (f u) (f v)) :
    SeedWalk B n (f x) (f y) := by
  induction p with
  | nil => exact .nil _
  | cons ha _ ih => exact .cons (h _ _ ha) ih

theorem exists_short_closed {X : Type} [Fintype X] [Nonempty X] {R : X → X → Prop}
    (h : ∀ x, ∃ y, R x y) :
    ∃ n, 0 < n ∧ n ≤ Fintype.card X ∧ ∃ x, SeedWalk R n x x := by
  classical
  choose f hf using h
  let z : X := Classical.arbitrary _
  have hw (n : ℕ) (x : X) : SeedWalk R n x (f^[n] x) := by
    induction n generalizing x with
    | zero => exact .nil _
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact .cons (hf _) (ih _)
  obtain ⟨i,j,hij,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card X+1) => f^[i.val] z) (by simp)
  have mk (i j : Fin (Fintype.card X+1)) (hlt : i < j) (heq : f^[i.val] z = f^[j.val] z) :
      ∃ n, 0 < n ∧ n ≤ Fintype.card X ∧ ∃ x, SeedWalk R n x x := by
    refine ⟨j.val-i.val,by omega,by omega,f^[i.val] z,?_⟩
    have hEq : (f^[j.val-i.val]) ((f^[i.val]) z) = f^[i.val] z := by
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel hlt.le,← heq]
    have ht := hw (j.val-i.val) (f^[i.val] z)
    rw [hEq] at ht
    exact ht
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact mk i j hlt heq
  · exact mk j i hlt heq.symm

end SeedWalk

namespace Lists

structure OrderedSeedTemplate (a : ℕ) where
  m : ℕ
  W : Type
  repr : Fin m ≃ W × Fin a
  out : W → W → Prop
  defLabel : Fin a
  block_order : ∀ i j u v, (repr i).1 ≠ (repr j).1 →
    (repr u).1 = (repr i).1 → (repr v).1 = (repr j).1 → (u < v ↔ i < j)

namespace OrderedSeedTemplate

noncomputable def edge {a : ℕ} (J : OrderedSeedTemplate a) (i j : Fin J.m) : Fin a := by
  classical
  exact if J.out (J.repr i).1 (J.repr j).1 then J.defLabel else (J.repr j).2

noncomputable def trace {a N : ℕ} (J : OrderedSeedTemplate a)
    (host : Fin N → Fin N → Fin a) (w : OrderedSeedCopy J.edge host) (x : Fin N) :
    Option (Fin a) := by
  classical
  exact if h : ∃ i, w.position i = x then some (J.repr (Classical.choose h)).2 else none

theorem trace_at {a N : ℕ} (J : OrderedSeedTemplate a)
    {host : Fin N → Fin N → Fin a} (w : OrderedSeedCopy J.edge host) (i : Fin J.m) :
    J.trace host w (w.position i) = some (J.repr i).2 := by
  classical
  have h : ∃ j, w.position j = w.position i := ⟨i,rfl⟩
  have hi := w.position.injective (Classical.choose_spec h)
  unfold trace
  rw [dif_pos h,hi]

def stageClass {a N : ℕ} (J : OrderedSeedTemplate a)
    (host : Fin N → Fin N → Fin a) : PartialClass (Fin N) (Fin a) :=
  Set.range (J.trace host)

def prediction {a X : ℕ} (host : Fin X → Fin X → Fin a)
    (r : Fin X × Fin a) (x : Fin X) : Fin a :=
  if x = r.1 then r.2 else host r.1 x

/-- On a short defined sample one of its actual records predicts every
record. If none did, its error arcs would yield a forbidden short walk. -/
theorem short_prediction {a N n T : ℕ} (J : OrderedSeedTemplate a)
    {host : Fin N → Fin N → Fin a} (x : Fin n → Fin N) (w : Fin n → Fin a)
    (hn : 0 < n) (hnT : n ≤ T)
    (hclosed : ∀ ℓ, 0 < ℓ → ℓ ≤ T → ∀ u, ¬SeedWalk J.out ℓ u u)
    (hrep : ∃ f ∈ J.stageClass host, ∀ i, f (x i) = some (w i)) :
    ∃ q, ∀ i, prediction host (x q,w q) (x i) = w i := by
  classical
  obtain ⟨_,⟨e,rfl⟩,hreal⟩ := hrep
  have hpoints (i : Fin n) : ∃ p, e.position p = x i ∧ (J.repr p).2 = w i := by
    have h : ∃ p, e.position p = x i := by
      by_contra! h
      have hi := hreal i
      unfold trace at hi
      rw [dif_neg (not_exists.mpr h)] at hi
      cases hi
    obtain ⟨p,hp⟩ := h
    refine ⟨p,hp,?_⟩
    have ht := hreal i
    rw [← hp,J.trace_at] at ht
    exact Option.some.inj ht
  choose p hp hw using hpoints
  let error (q i : Fin n) := prediction host (x q,w q) (x i) ≠ w i
  by_contra! h
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨ℓ,hℓ,hℓn,u,hwalk⟩ := SeedWalk.exists_short_closed (R := error) h
  apply hclosed ℓ hℓ ((show ℓ ≤ n by simpa using hℓn).trans hnT) ((J.repr (p u)).1)
  refine hwalk.map (fun i => (J.repr (p i)).1) (fun q i he => ?_)
  by_contra! ha
  apply he
  by_cases hxi : x i = x q
  · simp only [prediction,if_pos hxi]
    have he' := (hreal q).symm.trans (hxi ▸ hreal i)
    exact Option.some.inj he'
  · have hne : p q ≠ p i := fun h => hxi ((hp i).symm.trans
      ((congrArg e.position h.symm).trans (hp q)))
    have hlabel := e.edge_eq (p q) (p i) hne
    rw [hp q,hp i,edge,if_neg ha,hw i] at hlabel
    simpa only [prediction,if_neg hxi] using hlabel


/-- Every label in an out-neighbor block has the same ordered edge data
relative to the given retained positions. -/
theorem common_out_block_moves {a : ℕ} (J : OrderedSeedTemplate a)
    (hloop : ∀ x, ¬J.out x x) (hantisymm : ∀ x y, J.out x y → ¬J.out y x)
    (R : Finset (Fin J.m)) (z : J.W) (hz : ∀ i ∈ R, J.out (J.repr i).1 z) :
    ∃ (n : ℕ) (shape : Fin n → Fin n → Fin a) (tag : Fin a → OrderedSeedCopy shape J.edge)
      (query : Fin n),
      n ≤ R.card+1 ∧
      (∀ y, J.repr ((tag y).position query) = (z,y)) ∧
      (∀ x ∈ R, ∃ i : Fin n, ∀ y, (tag y).position i = x) := by
  classical
  let point (y : Fin a) := J.repr.symm (z,y)
  have hp (y : Fin a) : J.repr (point y) = (z,y) := J.repr.apply_symm_apply _
  have hdiff (x : Fin J.m) (hx : x ∈ R) : (J.repr x).1 ≠ z := by
    intro he
    exact hloop z (he ▸ hz x hx)
  have hnot (y : Fin a) : point y ∉ R :=
    fun hy => hdiff _ hy (by rw [hp])
  let anchor := point J.defLabel
  let support := insert anchor R
  let n := support.card
  let pos := support.orderEmbOfFin (show support.card = n from rfl)
  have hmem (i : Fin n) : pos i ∈ support := support.orderEmbOfFin_mem rfl i
  have hsource (x : Fin J.m) (hx : x ∈ support) : ∃ i, pos i = x := by
    have hf : x ∈ Finset.univ.image pos := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hx
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hf
    exact ⟨i,he⟩
  let move (y : Fin a) (i : Fin n) := if pos i = anchor then point y else pos i
  have hfixed (y : Fin a) {i : Fin n} (h : pos i ≠ anchor) : move y i = pos i := if_neg h
  have hnew (y : Fin a) {i : Fin n} (h : pos i = anchor) : move y i = point y := if_pos h
  have hordinary {i : Fin n} (h : pos i ≠ anchor) : pos i ∈ R :=
    (Finset.mem_insert.mp (hmem i)).resolve_left h
  have hstrict (y : Fin a) : StrictMono (move y) := by
    intro i j hij
    have hl : pos i < pos j := pos.strictMono hij
    by_cases hi : pos i = anchor
    · have hj : pos j ≠ anchor := fun hj => hl.ne (hi.trans hj.symm)
      rw [hnew y hi,hfixed y hj]
      have hne : (J.repr (pos i)).1 ≠ (J.repr (pos j)).1 := by
        rw [hi,hp]
        exact (hdiff _ (hordinary hj)).symm
      exact (J.block_order _ _ _ _ hne (by rw [hi,hp,hp]) rfl).mpr hl
    · rw [hfixed y hi]
      by_cases hj : pos j = anchor
      · rw [hnew y hj]
        have hne : (J.repr (pos i)).1 ≠ (J.repr (pos j)).1 := by
          rw [hj,hp]
          exact hdiff _ (hordinary hi)
        exact (J.block_order _ _ _ _ hne rfl (by rw [hj,hp,hp])).mpr hl
      · rw [hfixed y hj]
        exact hl
  let shape (i j : Fin n) := J.edge (pos i) (pos j)
  let tag (y : Fin a) : OrderedSeedCopy shape J.edge := by
    let hm := hstrict y
    refine ⟨⟨⟨move y,hm.injective⟩,fun {_ _} => hm.le_iff_le⟩,?_⟩
    intro i j hij
    change J.edge (move y i) (move y j) = J.edge (pos i) (pos j)
    by_cases hi : pos i = anchor
    · have hj : pos j ≠ anchor := fun hj => hij (pos.injective (hi.trans hj.symm))
      have hzj := hantisymm _ _ (hz _ (hordinary hj))
      simp only [hnew y hi,hfixed y hj,hi,edge,anchor,hp,hzj,if_false]
    · rw [hfixed y hi]
      by_cases hj : pos j = anchor
      · have hzi := hz _ (hordinary hi)
        simp only [hnew y hj,hj,edge,anchor,hp,hzi,if_true]
      · rw [hfixed y hj]
  obtain ⟨q,hq⟩ := hsource anchor (Finset.mem_insert_self _ _)
  refine ⟨n,shape,tag,q,?_,fun y => ?_,fun x hx => ?_⟩
  · exact Finset.card_insert_le _ _
  · change J.repr (move y q) = (z,y)
    rw [hnew y hq,hp]
  · obtain ⟨i,hi⟩ := hsource x (Finset.mem_insert_of_mem hx)
    have he : pos i ≠ anchor := fun h => hnot J.defLabel (by change anchor ∈ R; rw [← hi.symm.trans h]; exact hx)
    exact ⟨i,fun y => (hfixed y he).trans hi⟩


private abbrev RecordCode (d a : ℕ) :=
  Σ n : Fin (d+1), Fin n.val → Fin (d+1) × Fin a

private abbrev DecoderTable (d a : ℕ) :=
  RecordCode d a → Fin (d+1) → Fin (d+1) → Finset (Fin a)

private def decodedRecord {a d n N : ℕ} {shape : Fin n → Fin n → Fin a}
    {host : Fin N → Fin N → Fin a} (p : OrderedSeedCopy shape host)
    (r : Fin (d+1) × Fin a) : Option (Fin N × Fin a) :=
  if h : r.1.val < n then some (p.position ⟨r.1.val,h⟩,r.2) else none

private def decoderColor {a d n N : ℕ} {shape : Fin n → Fin n → Fin a}
    {host : Fin N → Fin N → Fin a} (p : OrderedSeedCopy shape host)
    (decode : List (Fin N × Fin a) → Fin (d+1) → Fin N → Finset (Fin a)) :
    DecoderTable d a :=
  fun msg state query =>
    if h : query.val < n then
      decode ((List.ofFn (fun i => decodedRecord p (msg.2 i))).filterMap id)
        state (p.position ⟨query.val,h⟩)
    else ∅

/-- The finite ordered host can rule out every decoder below the full
alphabet width at the specified record and auxiliary-state budgets. -/
theorem exists_stage_rejects_bounded_decoder {a d : ℕ} (J : OrderedSeedTemplate a)
    (hloop : ∀ x, ¬J.out x x) (hantisymm : ∀ x y, J.out x y → ¬J.out y x)
    (hcommon : ∀ S : Finset J.W, S.card ≤ d → ∃ z, ∀ x ∈ S, J.out x z) :
    ∃ (N : ℕ) (host : Fin N → Fin N → Fin a), ∀
      (decode : List (Fin N × Fin a) → Fin (d+1) → Fin N → Finset (Fin a)),
        (∀ M s x, (decode M s x).card < a) →
        ∃ S : Finset (Fin N × Fin a), Represents (J.stageClass host) S ∧
          ∀ M : List (Fin N × Fin a), ∀ s, M.length ≤ d → (∀ r ∈ M, r ∈ S) →
            ∃ r ∈ S, r.2 ∉ decode M s r.1 := by
  classical
  have hShapes :
      ∃ shapes : List (OrderedSeedShape (Fin a)), ∀ k ≤ d+1,
        ∀ c : Fin k → Fin k → Fin a, OrderedSeedShape.mk k c ∈ shapes := by
    let A := Σ n : Fin (d+2), Fin n.val → Fin n.val → Fin a
    let spec (x : A) : OrderedSeedShape (Fin a) := ⟨x.1.val,x.2⟩
    refine ⟨(Finset.univ : Finset A).toList.map spec,fun k hk c => ?_⟩
    exact List.mem_map.mpr ⟨⟨⟨k,by omega⟩,c⟩,by simp,rfl⟩
  obtain ⟨shapes,hshapes⟩ := hShapes
  let A := DecoderTable d a
  letI : Nonempty A := ⟨fun _ _ _ => ∅⟩
  let r := Fintype.card A - 1
  have hr : Fintype.card A = r+1 := by
    have hp : 0 < Fintype.card A := Fintype.card_pos
    omega
  let code : A ≃ Fin (r+1) := Fintype.equivFinOfCardEq hr
  obtain ⟨N,host,hRam⟩ := orderedEdgeRamsey_family (r := r) J.edge J.defLabel shapes
  refine ⟨N,host,fun decode hwidth => ?_⟩
  obtain ⟨t,ht⟩ := hRam (fun _ e => code (decoderColor e decode))
  let record (i : Fin J.m) : Fin N × Fin a := (t.position i,(J.repr i).2)
  let S := Finset.univ.image record
  refine ⟨S,?_,?_⟩
  · refine ⟨J.trace host t,⟨t,rfl⟩,fun r hr => ?_⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    exact J.trace_at t i
  · intro M s hlen hsub
    have hp (i : Fin M.length) : ∃ j, record j = M.get i := by
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hsub _ (List.get_mem M i))
      exact ⟨j,hj⟩
    choose retained hretained using hp
    let R := Finset.univ.image retained
    let P := R.image (fun i => (J.repr i).1)
    have hR : R.card ≤ d := (Finset.card_image_le.trans_eq (by simp)).trans hlen
    have hP : P.card ≤ d := Finset.card_image_le.trans hR
    obtain ⟨z,hz⟩ := hcommon P hP
    obtain ⟨n,shape,move,q,hn,hquery,hmoves⟩ := J.common_out_block_moves hloop hantisymm R z
      (fun i hi => hz _ (Finset.mem_image_of_mem _ hi))
    have hn' : n ≤ d+1 := by omega
    have hidx (i : Fin M.length) : ∃ j : Fin n, ∀ y, (move y).position j = retained i :=
      hmoves (retained i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    choose pos hpos using hidx
    let msg : RecordCode d a :=
      ⟨⟨M.length,by omega⟩,fun i => ((pos i).castLE hn',(M.get i).2)⟩
    let query : Fin (d+1) := q.castLE hn'
    have hEval (y : Fin a) :
        decoderColor ((move y).trans t) decode msg s query =
          decode M s (t.position ((move y).position q)) := by
      have hRec (i : Fin M.length) :
          decodedRecord ((move y).trans t) (msg.2 i) = some (M.get i) := by
        have hb : (msg.2 i).1.val < n := (pos i).isLt
        unfold decodedRecord
        rw [dif_pos hb]
        congr 1
        refine Prod.ext ?_ rfl
        change t.position ((move y).position (pos i)) = (M.get i).1
        rw [hpos i y]
        exact congrArg Prod.fst (hretained i)
      have hList :
          (List.ofFn (fun i => decodedRecord ((move y).trans t) (msg.2 i))).filterMap id = M := by
        change (List.ofFn (fun i : Fin M.length => decodedRecord
          ((move y).trans t) (msg.2 i))).filterMap id = M
        simp_rw [hRec]
        change (List.ofFn (some ∘ M.get)).filterMap id = M
        rw [← List.map_ofFn,List.filterMap_map]
        exact (List.filterMap_some (l := List.ofFn M.get)).trans (List.ofFn_get M)
      have hq : query.val < n := q.isLt
      unfold decoderColor
      rw [dif_pos hq,hList]
      rfl
    have hsame (y : Fin a) :
        decode M s (t.position ((move y).position q)) =
          decode M s (t.position ((move J.defLabel).position q)) := by
      have hc := ht ⟨n,shape⟩ (hshapes n hn' shape) (move y) (move J.defLabel)
      exact (hEval y).symm.trans ((congrFun (congrFun (congrFun (code.injective hc) msg) s)
        query).trans (hEval J.defLabel))
    let L := decode M s (t.position ((move J.defLabel).position q))
    have hsmall : L.card < a := hwidth _ _ _
    have hmiss : ∃ y : Fin a, y ∉ L := by
      by_contra! hAll
      have hL : L = Finset.univ := Finset.eq_univ_of_forall hAll
      simp [hL] at hsmall
    obtain ⟨y,hy⟩ := hmiss
    let j := (move y).position q
    refine ⟨record j,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    change (J.repr j).2 ∉ decode M s (t.position j)
    rw [hquery y,hsame y]
    exact hy

end OrderedSeedTemplate

end Lists
end LeanPapers.DirectSums
