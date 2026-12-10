import LeanPapers.DirectSums.DSMixedTagGeometry

/-! The counting step that reduces the tag alphabets to two values. -/

namespace LeanPapers.DirectSums.DS

open scoped BigOperators

set_option maxHeartbeats 500000

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Lower bounds on the number of triples incident to a tag vertex,
once the local configurations of its incident slices are ruled out. -/
def localTripleCharge (degree : ℕ) : ℕ :=
  if 5 ≤ degree then 5 else if degree = 4 then 6 else 7

private theorem five_le_localTripleCharge (d : ℕ) : 5 ≤ localTripleCharge d := by
  unfold localTripleCharge
  split
  · decide
  · split <;> decide

private theorem six_le_localTripleCharge {d : ℕ} (h : d ≤ 4) :
    6 ≤ localTripleCharge d := by
  have hn : ¬5 ≤ d := by omega
  unfold localTripleCharge
  rw [if_neg hn]
  split <;> decide

private theorem seven_le_localTripleCharge {d : ℕ} (h : d ≤ 3) :
    7 ≤ localTripleCharge d := by
  have hn : ¬5 ≤ d := by omega
  have he : d ≠ 4 := by omega
  simp [localTripleCharge,hn,he]

theorem card_image_le_of_fiber_charge {I J : Type*} [DecidableEq J]
    (E : Finset I) (f : I → J) (charge : I → ℕ) (q : ℕ)
    (hQ : ∀ j ∈ E.image f, q ≤ ∑ e ∈ E with f e = j, charge e) :
    (E.image f).card * q ≤ ∑ e ∈ E, charge e := by
  calc
    _ = ∑ _ ∈ E.image f, q := by simp
    _ ≤ ∑ j ∈ E.image f, ∑ e ∈ E with f e = j, charge e :=
      Finset.sum_le_sum hQ
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun e he => Finset.mem_image_of_mem f he) charge

private theorem left_degree_le_right_tags (E : Finset (A × B)) (a : A) :
    (E.filter (fun p => p.1 = a)).card ≤ (E.image Prod.snd).card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
  · intro p hp q hq he
    exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he

private theorem right_degree_le_left_tags (E : Finset (A × B)) (b : B) :
    (E.filter (fun p => p.2 = b)).card ≤ (E.image Prod.fst).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
  · intro p hp q hq he
    exact Prod.ext he ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)

/-- On a bipartite tag graph with total budget twenty, the local charges
five, six and seven force at most two occupied tag values on either
side. The hypotheses are the local bounds obtained by the separate
finite checks on the incident binary slices. -/
theorem two_tags_each_side_of_local_bounds
    (E : Finset (A × B)) (weight : A × B → ℕ)
    (hTotal : ∑ p ∈ E, weight p ≤ 20)
    (hLeft : ∀ a ∈ E.image Prod.fst,
      localTripleCharge (E.filter (fun p => p.1 = a)).card ≤
      ∑ p ∈ E with p.1 = a, weight p)
    (hRight : ∀ b ∈ E.image Prod.snd,
      localTripleCharge (E.filter (fun p => p.2 = b)).card ≤
      ∑ p ∈ E with p.2 = b, weight p) :
    (E.image Prod.fst).card ≤ 2 ∧ (E.image Prod.snd).card ≤ 2 := by
  have hL₅ := (card_image_le_of_fiber_charge E Prod.fst weight 5
    (fun a ha => (five_le_localTripleCharge _).trans (hLeft a ha))).trans hTotal
  have hR₅ := (card_image_le_of_fiber_charge E Prod.snd weight 5
    (fun b hb => (five_le_localTripleCharge _).trans (hRight b hb))).trans hTotal
  have hL₄ : (E.image Prod.fst).card ≤ 4 := by omega
  have hR₄ : (E.image Prod.snd).card ≤ 4 := by omega
  have hL₆ := (card_image_le_of_fiber_charge E Prod.fst weight 6
    (fun a ha => (six_le_localTripleCharge ((left_degree_le_right_tags E a).trans hR₄)).trans
      (hLeft a ha))).trans hTotal
  have hR₆ := (card_image_le_of_fiber_charge E Prod.snd weight 6
    (fun b hb => (six_le_localTripleCharge ((right_degree_le_left_tags E b).trans hL₄)).trans
      (hRight b hb))).trans hTotal
  have hL₃ : (E.image Prod.fst).card ≤ 3 := by omega
  have hR₃ : (E.image Prod.snd).card ≤ 3 := by omega
  have hL₇ := (card_image_le_of_fiber_charge E Prod.fst weight 7
    (fun a ha => (seven_le_localTripleCharge ((left_degree_le_right_tags E a).trans hR₃)).trans
      (hLeft a ha))).trans hTotal
  have hR₇ := (card_image_le_of_fiber_charge E Prod.snd weight 7
    (fun b hb => (seven_le_localTripleCharge ((right_degree_le_left_tags E b).trans hL₃)).trans
      (hRight b hb))).trans hTotal
  omega

private theorem finite_trace_atMost_of_decoding {I Y : Type*} [Fintype I]
    (V : Finset (I → Y)) (index : Fin 8 ≃ I)
    (code : I → Y → Bool) (decode : I → Bool → Y)
    (hInv : ∀ f ∈ V, ∀ i, decode i (code i (f i)) = f i)
    (hV : AtMost (↑V : Set (I → Y)) 1 3) :
    letI := Classical.decEq (Fin 8 → Bool)
    AtMost (↑(V.image (fun f i => code (index i) (f (index i)))) : Set (Fin 8 → Bool)) 1 3 := by
  classical
  letI := Classical.decEq (Fin 8 → Bool)
  intro n h
  obtain ⟨x,W,hW,hFit⟩ := h
  let label (i : Fin n) := index (x i)
  let lift (w : Fin n → Bool) (i : Fin n) := decode (label i) (w i)
  have hRep (w : Fin n → Bool) (hw : w ∈ W) :
      ∃ f ∈ V, ∀ i, w i = code (label i) (f (label i)) := by
    obtain ⟨g,hg,hgFit⟩ := hFit w hw
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨f,hf,hgFit⟩
  have hForm (w : Fin n → Bool) (hw : w ∈ W) :
      ∃ f ∈ V, ∀ i, lift w i = f (label i) := by
    obtain ⟨f,hf,hEq⟩ := hRep w hw
    refine ⟨f,hf,fun i => ?_⟩
    unfold lift
    rw [hEq,hInv f hf]
  have hDecode (w : Fin n → Bool) (hw : w ∈ W) (i : Fin n) :
      code (label i) (lift w i) = w i := by
    obtain ⟨f,hf,hEq⟩ := hRep w hw
    unfold lift
    rw [hEq,hInv f hf]
  apply hV
  refine ⟨x.trans index.toEmbedding,W.image lift,?_ ,?_⟩
  · apply cube_one_iff.mpr
    refine ⟨hW.nonempty.image _,fun w hw i => ?_⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨u,hu,hne,hSame⟩ := (cube_one_iff.mp hW).2 v hv i
    refine ⟨lift u,Finset.mem_image_of_mem _ hu,fun he => hne (funext (fun j => ?_)),
      fun j hj => congrArg (decode (label j)) (hSame j hj)⟩
    rw [← hDecode u hu j,← hDecode v hv j,he]
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact hForm v hv

/-- Recoding the labels of a finite trace into two bits per input
preserves every active direction. -/
theorem low_activity_of_binary_decoding {I Y : Type*} [Fintype I]
    (V : Finset (I → Y)) (index : Fin 8 ≃ I)
    (code : I → Y → Bool) (decode : I → Bool → Y)
    (hInv : ∀ f ∈ V, ∀ i, decode i (code i (f i)) = f i)
    (hV : AtMost (↑V : Set (I → Y)) 1 3) (hNE : V.Nonempty) :
    ∃ w ∈ V, (activeDirections V w).card ≤ 4 := by
  classical
  letI := Classical.decEq (Fin 8 → Bool)
  let map (w : I → Y) (i : Fin 8) : Bool := code (index i) (w (index i))
  let W := V.image map
  have hDS : AtMost (↑W : Set (Fin 8 → Bool)) 1 3 :=
    finite_trace_atMost_of_decoding V index code decode hInv hV
  obtain ⟨v,hv,hBound⟩ := exists_binary_eight_low_activity (hNE.image map) hDS
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  refine ⟨w,hw,?_⟩
  apply (Finset.card_le_card_of_injOn index.symm ?_ index.symm.injective.injOn).trans hBound
  intro i hi
  obtain ⟨u,hu,hne,hSame⟩ := (mem_activeDirections_iff_neighbor hw i).mp hi
  have hmw : map w ∈ W := Finset.mem_image_of_mem _ hw
  apply (mem_activeDirections_iff_neighbor hmw (index.symm i)).mpr
  refine ⟨map u,Finset.mem_image_of_mem _ hu,fun he => hne ?_,fun j hj => ?_⟩
  · have he' : code i (u i) = code i (w i) := by simpa [map] using he
    rw [← hInv u hu i,← hInv w hw i,he']
  · have hji : index j ≠ i := fun he => hj (index.injective (he.trans (index.apply_symm_apply i).symm))
    exact congrArg (code (index j)) (hSame (index j) hji)

private theorem finset_bool_encoding {K : Type*} (S : Finset K) (h : S.card ≤ 2) :
    ∃ encode : K → Bool, ∃ decode : Bool → Option K,
      ∀ k ∈ S, decode (encode k) = some k := by
  classical
  let e : ↥S ↪ Bool := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).toEmbedding.trans
    ((⟨Fin.castLE h,Fin.castLE_injective h⟩ : Fin S.card ↪ Fin 2).trans finTwoEquiv.toEmbedding)
  let encode (k : K) := if hk : k ∈ S then e ⟨k,hk⟩ else false
  let decode (b : Bool) : Option K := if hb : ∃ k : ↥S, e k = b then some hb.choose.val else none
  refine ⟨encode,decode,fun k hk => ?_⟩
  have he : ∃ i : ↥S, e i = e ⟨k,hk⟩ := ⟨⟨k,hk⟩,rfl⟩
  change decode (if hk : k ∈ S then e ⟨k,hk⟩ else false) = some k
  rw [dif_pos hk]
  unfold decode
  rw [dif_pos he,e.injective he.choose_spec]

/-- Eight-coordinate two-tag traces with at most two observed labels per
tag already fall under the binary degree bound. -/
theorem twoTagTrace_low_activity_of_two_tags_each
    (V : Finset ((A × B) × (Fin 6 → Bool))) (hNE : V.Nonempty)
    (hDS : AtMost (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 3)
    (hA : ((V.image Prod.fst).image Prod.fst).card ≤ 2)
    (hB : ((V.image Prod.fst).image Prod.snd).card ≤ 2) :
    ∃ p w, (p,w) ∈ V ∧
      (activeDirections (twoTagWordTrace V) (twoTagRow (p,w))).card ≤ 4 := by
  classical
  let J := Fin 6 ⊕ Bool
  let L := Bool ⊕ (A ⊕ B)
  let index : Fin 8 ≃ J := finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finTwoEquiv)
  obtain ⟨cA,dA,hAfit⟩ := finset_bool_encoding _ hA
  obtain ⟨cB,dB,hBfit⟩ := finset_bool_encoding _ hB
  let code : J → L → Bool
    | .inl _,.inl b => b
    | .inr false,.inr (.inl a) => cA a
    | .inr true,.inr (.inr b) => cB b
    | _,_ => false
  let decode : J → Bool → L
    | .inl _,b => .inl b
    | .inr false,b => (dA b).elim (.inl false) (fun a => .inr (.inl a))
    | .inr true,b => (dB b).elim (.inl false) (fun b => .inr (.inr b))
  have hInv (f : J → L) (hf : f ∈ twoTagWordTrace V) (i : J) :
      decode i (code i (f i)) = f i := by
    obtain ⟨⟨p,w⟩,h,rfl⟩ := mem_twoTagWordTrace.mp hf
    cases i with
    | inl i => rfl
    | inr j =>
      cases j
      · have h := hAfit p.1 (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem Prod.fst h))
        simp [code,decode,twoTagRow,h]
      · have h := hBfit p.2 (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem Prod.fst h))
        simp [code,decode,twoTagRow,h]
  have hSet : (↑(twoTagWordTrace V) : Set (J → L)) =
      twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool))) := by
    ext f
    exact mem_twoTagWordTrace
  have hBDS : AtMost (↑(twoTagWordTrace V) : Set (J → L)) 1 3 := by rwa [hSet]
  have hNonempty : (twoTagWordTrace V).Nonempty := by
    obtain ⟨r,hr⟩ := hNE
    exact ⟨_,mem_twoTagWordTrace.mpr ⟨r,hr,rfl⟩⟩
  obtain ⟨f,hf,hBound⟩ :=
    low_activity_of_binary_decoding _ index code decode hInv hBDS hNonempty
  obtain ⟨⟨p,w⟩,h,rfl⟩ := mem_twoTagWordTrace.mp hf
  exact ⟨p,w,h,hBound⟩



/-- Given the local bounds for each occupied tag vertex, a two-tag trace
of ordinary DS dimension at most three cannot have five moves at every
row. This isolates the finite local checks from the global argument. -/
theorem twoTagTrace_low_activity_of_local_bounds
    (V : Finset ((A × B) × (Fin 6 → Bool))) (hNE : V.Nonempty)
    (hDS : AtMost (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 3) :
    let E := @Finset.image _ _ (Classical.decEq (A × B)) Prod.fst V
    let weight (p : A × B) := (shatteredBinaryTriples (twoTagSlice V p)).card
    (∀ a ∈ E.image Prod.fst,
      localTripleCharge (E.filter (fun p => p.1 = a)).card ≤
      ∑ p ∈ E with p.1 = a, weight p) →
    (∀ b ∈ E.image Prod.snd,
      localTripleCharge (E.filter (fun p => p.2 = b)).card ≤
      ∑ p ∈ E with p.2 = b, weight p) →
    ∃ p w, (p,w) ∈ V ∧
      (activeDirections (twoTagWordTrace V) (twoTagRow (p,w))).card ≤ 4 := by
  classical
  intro E weight hL hR
  have hT : ∑ p ∈ E, weight p ≤ 20 := twoTagSlice_total_triples_le V hDS
  obtain ⟨hA,hB⟩ := two_tags_each_side_of_local_bounds E weight hT hL hR
  have hE : E = V.image Prod.fst := by
    ext p
    simp only [E,Finset.mem_image]
  rw [hE] at hA hB
  exact twoTagTrace_low_activity_of_two_tags_each V hNE hDS hA hB

end LeanPapers.DirectSums.DS
