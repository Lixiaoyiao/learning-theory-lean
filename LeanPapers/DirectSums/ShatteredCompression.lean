import LeanPapers.DirectSums.OrderedUnusedBlock
import LeanPapers.DirectSums.FiniteAlphabetCartesian
import LeanPapers.DirectSums.ShatteredLists
import LeanPapers.DirectSums.CompressionCompactness
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma

/-! Extracting a compressed first margin from a scheme on a product
with an arbitrarily large Cartesian shattered second margin. -/

namespace LeanPapers.DirectSums.Lists

open CompressionGrid

universe u v w z
variable {X : Type u} {Y : Type v} {Z : Type w} {V : Type z}
variable {F : PartialClass X Y} {G : PartialClass Z V}

private noncomputable def normalize {p : ℕ} (E : Finset (X × Y)) (x : X) (e : Fin p ↪ V)
    (L : Finset (Y × V)) : Finset (↥E × Fin p) := by
  classical
  exact Finset.univ.filter (fun r => r.1.val.1 = x ∧ (r.1.val.2,e r.2) ∈ L)

private theorem mem_normalize {p : ℕ} {E : Finset (X × Y)} {x : X} {e : Fin p ↪ V}
    {L : Finset (Y × V)} {r : ↥E × Fin p} :
    r ∈ normalize E x e L ↔ r.1.val.1 = x ∧ (r.1.val.2,e r.2) ∈ L := by
  classical
  simp [normalize]

private theorem normalize_card_le {p : ℕ} (E : Finset (X × Y)) (x : X) (e : Fin p ↪ V)
    (L : Finset (Y × V)) : (normalize E x e L).card ≤ L.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun r : ↥E × Fin p => (r.1.val.2,e r.2))
  · exact fun _ hr => (mem_normalize.mp hr).2
  · intro a ha b hb he
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext ((mem_normalize.mp ha).1.trans ((mem_normalize.mp hb).1.symm))
        (congrArg Prod.fst he)
    · exact e.injective (congrArg Prod.snd he)

private noncomputable def commonLabels {p : ℕ} {E : Finset (X × Y)}
    (L : Finset (↥E × Fin p)) : Finset Y := by
  classical
  exact (Finset.univ.filter (fun r : ↥E => ∀ i, (r,i) ∈ L)).image (fun r => r.val.2)

private theorem fits_commonLabels {p : ℕ} {E : Finset (X × Y)} {L : Finset (↥E × Fin p)}
    (r : ↥E) (hr : ∀ i, (r,i) ∈ L) : r.val.2 ∈ commonLabels L := by
  classical
  unfold commonLabels
  exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,rfl⟩

private theorem commonLabels_card_le {p k : ℕ} {E : Finset (X × Y)}
    {L : Finset (↥E × Fin p)} (hp : 0 < p) (hL : L.card ≤ k) :
    (commonLabels L).card ≤ k/p := by
  classical
  let C := Finset.univ.filter (fun r : ↥E => ∀ i, (r,i) ∈ L)
  have h : C ×ˢ (Finset.univ : Finset (Fin p)) ⊆ L := by
    intro r hr
    obtain ⟨hr,_⟩ := Finset.mem_product.mp hr
    exact (Finset.mem_filter.mp hr).2 r.2
  have hc := (Finset.card_le_card h).trans hL
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at hc
  exact Finset.card_image_le.trans ((Nat.le_div_iff_mul_le hp).mpr hc)

private abbrev PositionSketch (A : Type*) (d p : ℕ) :=
  Σ l : Fin (d+1), Fin l.val → A × Fin (d+1) × Fin p

private abbrev NormalizedTable (A : Type*) (State : Type) (d p : ℕ) :=
  PositionSketch A d p → State → A → Fin (d+1) → Finset (A × Fin p)

private def atRight {p N : ℕ} (x : Fin N ↪ Z) (L : Fin N → Fin p ↪ V)
    (r : (X × Y) × (Fin N × Fin p)) : (X × Z) × (Y × V) :=
  ((r.1.1,x r.2.1),(r.1.2,L r.2.1 r.2.2))

private def liftSlot {n N d p : ℕ} (φ : Fin n ↪o Fin N)
    (x : Fin N ↪ Z) (L : Fin N → Fin p ↪ V)
    (r : (X × Y) × (Fin (d+1) × Fin p)) : Option ((X × Z) × (Y × V)) :=
  if h : r.2.1.val < n then
    some (atRight x L (r.1,φ ⟨r.2.1.val,h⟩,r.2.2))
  else none

private noncomputable def relativeTable {n N p k : ℕ} (C : Scheme (product F G) k)
    (E : Finset (X × Y)) (x : Fin N ↪ Z) (L : Fin N → Fin p ↪ V)
    (φ : Fin n ↪o Fin N) : NormalizedTable (↥E) C.State C.budget p :=
  fun msg s record q =>
    if h : q.val < n then
      let target := φ ⟨q.val,h⟩
      let message := (List.ofFn (fun i => liftSlot φ x L
        ((msg.2 i).1.val,(msg.2 i).2))).filterMap id
      normalize E record.val.1 (L target) (C.decode message s (record.val.1,x target))
    else ∅

private abbrev MarginState (State : Type) (d p : ℕ) :=
  State × (Σ l : Fin (d+1), Fin l.val → Positions d p) × Fin (d+1)

private def labeledGridRecord {d p N : ℕ} (hp : 0 < p)
    (φ : Positions d p ↪o Fin N) (x : Fin N ↪ Z) (L : Fin N → Fin p ↪ V)
    (r : (X × Y) × Positions d p) : (X × Z) × (Y × V) :=
  atRight x L (r.1,φ r.2,periodicLabel hp r.2)

private noncomputable def extractedDecoder {p N k : ℕ} {C : Scheme (product F G) k}
    (E : Finset (X × Y)) (hp : 0 < p) (t : Positions C.budget p ↪o Fin N)
    (x : Fin N ↪ Z) (L : Fin N → Fin p ↪ V)
    (M : List (X × Y)) (s : MarginState C.State C.budget p) (a : X) : Finset Y := by
  classical
  exact if h : M.length = s.2.1.1.val then
    let message := List.ofFn (fun i => labeledGridRecord hp t x L (M.get (i.cast h.symm),s.2.1.2 i))
    let q := t (blockPosition s.2.2 ⟨0,hp⟩)
    commonLabels (normalize E a (L q) (C.decode message s.1 (a,x q)))
  else ∅

private theorem extractedDecoder_card {p N k : ℕ} {C : Scheme (product F G) k}
    (E : Finset (X × Y)) (hp : 0 < p) (t : Positions C.budget p ↪o Fin N)
    (x : Fin N ↪ Z) (L : Fin N → Fin p ↪ V)
    (M : List (X × Y)) (s : MarginState C.State C.budget p) (a : X) :
    (extractedDecoder E hp t x L M s a).card ≤ k/p := by
  classical
  unfold extractedDecoder
  split
  · exact commonLabels_card_le hp ((normalize_card_le _ _ _ _).trans (C.card_decode _ _ _))
  · simp


private theorem local_extraction {p k : ℕ} (hp : 0 < p)
    (C : Scheme (product F G) k) (hG : ∀ n, CartesianShatters G p n) (E : Finset (X × Y)) :
    ∃ decode : List (X × Y) → MarginState C.State C.budget p → X → Finset Y,
      (∀ M s x, (decode M s x).card ≤ k/p) ∧
      ∀ S ⊆ E, Represents F S →
        ∃ M : List (X × Y), ∃ s, M.length ≤ C.budget ∧ (∀ r ∈ M, r ∈ S) ∧
          ∀ r ∈ S, r.2 ∈ decode M s r.1 := by
  classical
  let d := C.budget
  letI := C.finiteState
  letI : Fintype C.State := Fintype.ofFinite _
  let Color := NormalizedTable (↥E) C.State d p
  letI : Fintype (PositionSketch (↥E) d p) := inferInstanceAs
    (Fintype (Σ l : Fin (d+1), Fin l.val → (↥E) × Fin (d+1) × Fin p))
  letI : Fintype (Finset (↥E × Fin p)) := Finset.fintype
  letI : Finite Color := by
    dsimp only [Color,NormalizedTable]
    infer_instance
  letI : Fintype Color := Fintype.ofFinite _
  letI : Nonempty Color := ⟨fun _ _ _ _ => ∅⟩
  let R := Fintype.card Color - 1
  have hR : Fintype.card Color = R+1 := by
    have hp : 0 < Fintype.card Color := Fintype.card_pos
    omega
  let color := Fintype.equivFinOfCardEq hR
  let base (n : ℕ) (_ _ : Fin n) := PUnit.unit
  let shapes := List.ofFn (fun i : Fin (d+2) => (⟨i.val,base i.val⟩ : OrderedSeedShape PUnit))
  have hShapes (n : ℕ) (hn : n ≤ d+1) : (⟨n,base n⟩ : OrderedSeedShape PUnit) ∈ shapes :=
    List.mem_ofFn.mpr ⟨⟨n,by omega⟩,rfl⟩
  obtain ⟨N,host,hRam⟩ := orderedEdgeRamsey_family (r := R)
    (base ((d+1)*p)) PUnit.unit shapes
  obtain ⟨x,L,hSh⟩ := hG N
  obtain ⟨t,hT⟩ := hRam (fun _ e => color (relativeTable C E x L e.position))
  let label (j : Fin N) : Fin p :=
    if h : ∃ i, t.position i = j then periodicLabel hp (Classical.choose h) else ⟨0,hp⟩
  have hlab (i : Positions d p) : label (t.position i) = periodicLabel hp i := by
    have he : ∃ j, t.position j = t.position i := ⟨i,rfl⟩
    unfold label
    rw [dif_pos he,t.position.injective (Classical.choose_spec he)]
  obtain ⟨g,hg,hgL⟩ := hSh label
  let decoder := extractedDecoder (C := C) E hp t.position x L
  refine ⟨decoder,extractedDecoder_card E hp t.position x L,fun S hSE hRep => ?_⟩
  obtain ⟨f,hf,hFit⟩ := hRep
  let recd : (X × Y) × Positions d p → (X × Z) × (Y × V) := labeledGridRecord hp t.position x L
  let grid := S ×ˢ (Finset.univ : Finset (Positions d p))
  have hGrid : Represents (product F G) (grid.image recd) := by
    refine ⟨fun u => pairLabels (f u.1) (g u.2),⟨f,hf,g,hg,rfl⟩,fun r hr => ?_⟩
    obtain ⟨⟨v,i⟩,hv,rfl⟩ := Finset.mem_image.mp hr
    have hf' := hFit v (Finset.mem_product.mp hv).1
    have hg' := hgL (t.position i)
    rw [hlab] at hg'
    change pairLabels (f v.1) (g (x (t.position i))) =
      some (v.2,L (t.position i) (periodicLabel hp i))
    simp only [hf',hg',pairLabels]
  obtain ⟨M,s,hM,hSub,hGood⟩ := C.consistent _ hGrid
  obtain ⟨J,hJ,hLen,hRows⟩ := liftRecords recd grid M hSub
  have hLength : J.length ≤ d := hLen.trans_le hM
  let retained := Finset.univ.image (fun i : Fin J.length => (J.get i).2)
  have hRet : retained.card ≤ d := (Finset.card_image_le.trans_eq (by simp)).trans hLength
  obtain ⟨b,n,φ,q,hn,hshift,hkeeps⟩ := exists_shiftable_query hp retained hRet
  have hIndex (i : Fin J.length) : ∃ j : Fin n, ∀ v, φ v j = (J.get i).2 :=
    hkeeps _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  choose slot hslot using hIndex
  let len : Fin (d+1) := ⟨J.length,by omega⟩
  let saved : List (X × Y) := J.map Prod.fst
  let state : MarginState C.State d p := (s,⟨len,fun i => (J.get i).2⟩,b)
  have hInS (i : Fin J.length) : (J.get i).1 ∈ S :=
    (Finset.mem_product.mp (hRows _ (List.get_mem J i))).1
  let sketch : PositionSketch (↥E) d p := ⟨len,fun i =>
    (⟨(J.get i).1,hSE (hInS i)⟩,(slot i).castLE hn,periodicLabel hp (J.get i).2)⟩
  let ψ (v : Fin p) : OrderedSeedCopy (base n) (base ((d+1)*p)) := ⟨φ v,fun _ _ _ => rfl⟩
  have hDecode (v : Fin p) (r : ↥E) :
      relativeTable C E x L ((ψ v).trans t).position sketch s r (q.castLE hn) =
        normalize E r.val.1 (L (t.position (blockPosition b v)))
          (C.decode M s (r.val.1,x (t.position (blockPosition b v)))) := by
    have hRec (i : Fin J.length) :
        liftSlot ((ψ v).trans t).position x L ((sketch.2 i).1.val,(sketch.2 i).2)
        = some (recd (J.get i)) := by
      have hbound : ((sketch.2 i).2.1.val) < n := (slot i).isLt
      unfold liftSlot
      rw [dif_pos hbound]
      have hj : (⟨(slot i).val,hbound⟩ : Fin n) = slot i := Fin.ext rfl
      change some (atRight x L ((J.get i).1,t.position (φ v ⟨(slot i).val,hbound⟩),
        periodicLabel hp (J.get i).2)) = some (recd (J.get i))
      rw [hj,hslot i v]
      rfl
    have hList :
        (List.ofFn (fun i => liftSlot ((ψ v).trans t).position x L
          ((sketch.2 i).1.val,(sketch.2 i).2))).filterMap id = M := by
      change (List.ofFn (fun i : Fin J.length => liftSlot ((ψ v).trans t).position x L
        ((sketch.2 i).1.val,(sketch.2 i).2))).filterMap id = M
      simp_rw [hRec]
      change (List.ofFn (some ∘ recd ∘ J.get)).filterMap id = M
      rw [← List.map_ofFn,List.filterMap_map]
      change (List.ofFn (recd ∘ J.get)).filterMap some = M
      rw [List.filterMap_some,← List.map_ofFn,List.ofFn_get,hJ]
    have hq : (q.castLE hn).val < n := q.isLt
    have hQuery : ((ψ v).trans t).position ⟨(q.castLE hn).val,hq⟩ =
        t.position (blockPosition b v) := by
      change t.position (φ v q) = _
      rw [hshift]
    unfold relativeTable
    rw [dif_pos hq,hList,hQuery]
  let zero : Fin p := ⟨0,hp⟩
  have hStable (v : Fin p) (r : ↥E) :
      normalize E r.val.1 (L (t.position (blockPosition b v)))
          (C.decode M s (r.val.1,x (t.position (blockPosition b v)))) =
      normalize E r.val.1 (L (t.position (blockPosition b zero)))
          (C.decode M s (r.val.1,x (t.position (blockPosition b zero)))) := by
    have he := color.injective (hT ⟨n,base n⟩ (hShapes n hn) (ψ v) (ψ zero))
    exact (hDecode v r).symm.trans
      ((congrFun (congrFun (congrFun (congrFun he sketch) s) r) (q.castLE hn)).trans
        (hDecode zero r))
  refine ⟨saved,state,by simpa only [saved,List.length_map] using hLength,?_,fun r hr => ?_⟩
  · intro r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact (Finset.mem_product.mp (hRows u hu)).1
  · let rr : ↥E := ⟨r,hSE hr⟩
    have hMsg : (List.ofFn (fun i : Fin J.length =>
        labeledGridRecord hp t.position x L
          (saved.get (i.cast (List.length_map (f := Prod.fst)).symm),(J.get i).2))) = M := by
      have hFun : (fun i : Fin J.length =>
          labeledGridRecord hp t.position x L
            (saved.get (i.cast (List.length_map (f := Prod.fst)).symm),(J.get i).2)) = recd ∘ J.get := by
        funext i
        have hg : saved.get (i.cast (List.length_map (f := Prod.fst)).symm) = (J.get i).1 := by
          simp only [saved,List.get_eq_getElem,Fin.val_cast,List.getElem_map]
        rw [hg]
        rfl
      rw [hFun,← List.map_ofFn,List.ofFn_get,hJ]
    change r.2 ∈ extractedDecoder E hp t.position x L saved state r.1
    unfold extractedDecoder
    have hl : saved.length = state.2.1.1.val := List.length_map Prod.fst
    rw [dif_pos hl,hMsg]
    apply fits_commonLabels rr
    intro v
    have hRec : recd (r,blockPosition b v) ∈ grid.image recd :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hr,Finset.mem_univ _⟩)
    have htFit := hGood _ hRec
    change (r.2,L (t.position (blockPosition b v)) (periodicLabel hp (blockPosition b v))) ∈
      C.decode M s (r.1,x (t.position (blockPosition b v))) at htFit
    rw [periodicLabel_position] at htFit
    rw [← hStable v rr]
    exact mem_normalize.mpr ⟨rfl,htFit⟩


/-- A product scheme can be compressed at the integer-divided width
when its second factor shatters arbitrarily large Cartesian patterns. -/
theorem Scheme.extract_margin_of_cartesianShatters {p k : ℕ} (hp : 0 < p)
    (C : Scheme (Lists.product F G) k) (hG : ∀ n, CartesianShatters G p n) :
    Compressible F (k/p) := by
  letI := C.finiteState
  exact compressible_of_local_decoders (State := MarginState C.State C.budget p)
    F C.budget (k/p) (local_extraction hp C hG)

private theorem compressible_positive {k : ℕ} (hF : Nondegenerate F) (hC : Compressible F k) :
    0 < k := by
  obtain ⟨f,hf,x,y,hy⟩ := hF
  obtain ⟨C⟩ := hC
  have hS : Represents F ({(x,y)} : Finset (X × Y)) := by
    refine ⟨f,hf,fun r hr => ?_⟩
    obtain rfl := Finset.mem_singleton.mp hr
    exact hy
  obtain ⟨M,s,_,_,hFit⟩ := C.consistent _ hS
  exact (Finset.card_pos.mpr ⟨y,hFit (x,y) (Finset.mem_singleton_self _)⟩).trans_le (C.card_decode _ _ _)

/-- Lemma C.2. An arbitrarily large Cartesian shattered factor of
arity p forces the product compression width to be at least p times
the other factor's compression width. -/
theorem ExactCompression.mul_le_of_cartesianShatters {p a k : ℕ}
    (hF : ExactCompression F a) (hFn : Nondegenerate F) (hp : 0 < p)
    (hG : ∀ n, CartesianShatters G p n) (hC : Compressible (product F G) k) :
    a*p ≤ k := by
  obtain ⟨C⟩ := hC
  have h := C.extract_margin_of_cartesianShatters hp hG
  exact (Nat.le_div_iff_mul_le hp).mp (hF.2.2 _ (compressible_positive hFn h) h)


/-- The strengthened lower bound for finite label alphabets. The
argument applies to partial factors and retains the same upper bound. -/
theorem finite_alphabet_compression_bounds
    {X_1 Y_1 X_2 Y_2 : Type} [Fintype Y_1] [Fintype Y_2]
    {F_1 : PartialClass X_1 Y_1} {F_2 : PartialClass X_2 Y_2}
    {a b k l c : ℕ} (hFn : Nondegenerate F_1) (hGn : Nondegenerate F_2)
    (hBF : ExactCompression F_1 a) (hBG : ExactCompression F_2 b)
    (hKF : ExactPACListWidth F_1 k) (hKG : ExactPACListWidth F_2 l)
    (hP : ExactCompression (product F_1 F_2) c) :
    max (a*l) (k*b) ≤ c ∧ c ≤ a*b := by
  obtain ⟨f,hf,x,y,hy⟩ := hFn
  obtain ⟨g,hg,z,v,hv⟩ := hGn
  have hB := compression_bounds hBF hBG hP hf hy hg hv
  refine ⟨max_le ?_ ?_,hB.2⟩
  · by_cases h : l = 1
    · simpa only [h,Nat.mul_one] using ((le_max_left a b).trans hB.1)
    · exact hBF.mul_le_of_cartesianShatters ⟨f,hf,x,y,hy⟩ hKG.1
        (hKG.cartesianShatters (by have := hKG.1; omega)) hP.2.1
  · by_cases h : k = 1
    · simpa only [h,Nat.one_mul] using ((le_max_right a b).trans hB.1)
    · obtain ⟨C⟩ := hP.2.1
      rw [mul_comm]
      exact hBG.mul_le_of_cartesianShatters ⟨g,hg,z,v,hv⟩ hKF.1
        (hKF.cartesianShatters (by have := hKF.1; omega)) ⟨C.swapFactors⟩

end LeanPapers.DirectSums.Lists
