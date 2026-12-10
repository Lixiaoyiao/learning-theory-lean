import LeanPapers.DirectSums.DSMixedTagGeometry

/-! Reduction of general eight-position traces to six binary coordinates and two tags. -/

namespace LeanPapers.DirectSums.DS

open scoped Classical
noncomputable section

/-- The two-tag obstruction on the finite observed labels of an arbitrary alphabet. -/
def TwoTagLowActivity (Y : Type*) : Prop :=
  ∀ (V : Finset ((Y × Y) × (Fin 6 → Bool))), V.Nonempty →
    AtMost (twoTagRow '' (↑V : Set ((Y × Y) × (Fin 6 → Bool)))) 1 3 →
    ∃ p w, (p,w) ∈ V ∧
      (activeDirections (twoTagWordTrace V) (twoTagRow (p,w))).card ≤ 4

private theorem recode_trace_atMost {I J Y L : Type*}
    (V : Finset (I → Y)) (index : J ≃ I) (code : J → Y → L) (decode : J → L → Y)
    (hInv : ∀ f ∈ V, ∀ i, decode i (code i (f (index i))) = f (index i))
    {d : ℕ} (hV : AtMost (↑V : Set (I → Y)) 1 d) :
    AtMost (↑(V.image (fun f i => code i (f (index i)))) : Set (J → L)) 1 d := by
  intro n h
  obtain ⟨x,W,hW,hFit⟩ := h
  let lift (w : Fin n → L) (i : Fin n) := decode (x i) (w i)
  have hRep (w : Fin n → L) (hw : w ∈ W) :
      ∃ f ∈ V, ∀ i, w i = code (x i) (f (index (x i))) := by
    obtain ⟨g,hg,hgFit⟩ := hFit w hw
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨f,hf,hgFit⟩
  have hForm (w : Fin n → L) (hw : w ∈ W) :
      ∃ f ∈ V, ∀ i, lift w i = f (index (x i)) := by
    obtain ⟨f,hf,hEq⟩ := hRep w hw
    refine ⟨f,hf,fun i => ?_⟩
    unfold lift
    rw [hEq,hInv f hf]
  have hDecode (w : Fin n → L) (hw : w ∈ W) (i : Fin n) :
      code (x i) (lift w i) = w i := by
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
      fun j hj => congrArg (decode (x j)) (hSame j hj)⟩
    rw [← hDecode u hu j,← hDecode v hv j,he]
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact hForm v hv

private theorem activeDirections_card_le_recode {I J Y L : Type*} [Fintype I] [Fintype J]
    (V : Finset (I → Y)) (index : J ≃ I) (code : J → Y → L) (decode : J → L → Y)
    (hInv : ∀ f ∈ V, ∀ i, decode i (code i (f (index i))) = f (index i))
    {w : I → Y} (hw : w ∈ V) :
    letI := Classical.decEq (J → L)
    (activeDirections V w).card ≤
      (activeDirections (V.image (fun f i => code i (f (index i)))) (fun i => code i (w (index i)))).card := by
  letI := Classical.decEq (J → L)
  let map (f : I → Y) (i : J) := code i (f (index i))
  let W := V.image map
  change _ ≤ (activeDirections W (map w)).card
  apply Finset.card_le_card_of_injOn index.symm ?_ index.symm.injective.injOn
  intro i hi
  obtain ⟨u,hu,hne,hSame⟩ := (mem_activeDirections_iff_neighbor hw i).mp hi
  have hmw : map w ∈ W := Finset.mem_image_of_mem _ hw
  apply (mem_activeDirections_iff_neighbor hmw (index.symm i)).mpr
  refine ⟨map u,Finset.mem_image_of_mem _ hu,fun he => hne ?_,fun j hj => ?_⟩
  · have he' : u (index (index.symm i)) = w (index (index.symm i)) :=
      (hInv u hu _).symm.trans ((congrArg (decode (index.symm i)) he).trans (hInv w hw _))
    simpa using he'
  · have hji : index j ≠ i := fun he => hj (index.injective (he.trans (index.apply_symm_apply i).symm))
    exact congrArg (code j) (hSame (index j) hji)

private theorem exists_binary_six_reindex {Y : Type*}
    (V : Finset (Fin 8 → Y))
    (h : (Finset.univ.filter (fun i : Fin 8 => 2 < (V.image (fun f => f i)).card)).card ≤ 2) :
    ∃ e : Fin 6 ⊕ Bool ≃ Fin 8, ∀ j, (V.image (fun f => f (e (.inl j)))).card ≤ 2 := by
  let P (i : Fin 8) := 2 < (V.image (fun f => f i)).card
  let U := (Finset.univ : Finset (Fin 8)).filter (fun i => ¬P i)
  have hFull := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 8))) P
  rw [Finset.card_univ,Fintype.card_fin] at hFull
  have hSix : 6 ≤ U.card := by
    change (Finset.univ.filter P).card ≤ 2 at h
    change (Finset.univ.filter P).card + U.card = 8 at hFull
    omega
  obtain ⟨S,hSU,hS⟩ := Finset.exists_subset_card_eq hSix
  let p (i : Fin 8) := i ∈ S
  let ea : Fin 6 ≃ {i : Fin 8 // p i} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hS])
  let ec : {i : Fin 8 // ¬p i} ≃ ↥(Sᶜ) :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
  let eb : Bool ≃ {i : Fin 8 // ¬p i} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_congr ec,Fintype.card_bool,Fintype.card_coe,Finset.card_compl,Fintype.card_fin,hS])
  let e := (Equiv.sumCongr ea eb).trans (Equiv.sumCompl p)
  refine ⟨e,fun j => ?_⟩
  have hm : ((ea j).val) ∈ U := hSU (ea j).property
  exact le_of_not_gt (Finset.mem_filter.mp hm).2

set_option maxHeartbeats 1200000 in
/-- Any eight-position trace with six binary coordinates embeds in the
two-tag form, preserving directional activity and its ordinary DS bound. -/
theorem exists_eight_trace_low_activity_of_twoTag {Y : Type*}
    (hTwo : TwoTagLowActivity Y) (V : Finset (Fin 8 → Y))
    (hNE : V.Nonempty) (hDS : AtMost (↑V : Set (Fin 8 → Y)) 1 3)
    (h : (Finset.univ.filter (fun i : Fin 8 => 2 < (V.image (fun f => f i)).card)).card ≤ 2) :
    ∃ w ∈ V, (activeDirections V w).card ≤ 4 := by
  letI := Classical.decEq ((Fin 6 ⊕ Bool) → Bool ⊕ (Y ⊕ Y))
  obtain ⟨index,hBin⟩ := exists_binary_six_reindex V h
  let U (j : Fin 6) := V.image (fun f => f (index (.inl j)))
  let bitEmb (j : Fin 6) : ↥(U j) ↪ Bool := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe,Fintype.card_bool]; exact hBin j))
  let bit (j : Fin 6) (y : Y) : Bool :=
    if hy : y ∈ U j then bitEmb j ⟨y,hy⟩ else false
  obtain ⟨w₀,hw₀⟩ := hNE
  letI (j : Fin 6) : Nonempty ↥(U j) :=
    ⟨⟨w₀ (index (.inl j)),Finset.mem_image_of_mem _ hw₀⟩⟩
  let anchor := w₀ (index (.inr false))
  let code : Fin 6 ⊕ Bool → Y → Bool ⊕ (Y ⊕ Y)
    | .inl j,y => .inl (bit j y)
    | .inr false,y => .inr (.inl y)
    | .inr true,y => .inr (.inr y)
  let decode : Fin 6 ⊕ Bool → Bool ⊕ (Y ⊕ Y) → Y
    | .inl j,.inl b => (Function.invFun (bitEmb j) b).val
    | .inr false,.inr (.inl y) => y
    | .inr true,.inr (.inr y) => y
    | _,_ => anchor
  have hInv (f : Fin 8 → Y) (hf : f ∈ V) (i : Fin 6 ⊕ Bool) :
      decode i (code i (f (index i))) = f (index i) := by
    cases i with
    | inl j =>
      have hmem : f (index (.inl j)) ∈ U j := Finset.mem_image_of_mem _ hf
      change (Function.invFun (bitEmb j) (bit j (f (index (.inl j))))).val = _
      rw [show bit j (f (index (.inl j))) = bitEmb j ⟨f (index (.inl j)),hmem⟩ from dif_pos hmem,
        Function.leftInverse_invFun (bitEmb j).injective]
    | inr j => cases j <;> rfl
  let pack (f : Fin 8 → Y) := ((f (index (.inr false)),f (index (.inr true))),
    fun j : Fin 6 => bit j (f (index (.inl j))))
  let W := V.image pack
  let encode (f : Fin 8 → Y) (i : Fin 6 ⊕ Bool) := code i (f (index i))
  have hEncode (f : Fin 8 → Y) : twoTagRow (pack f) = encode f := by
    funext i
    cases i with
    | inl j => rfl
    | inr j => cases j <;> rfl
  have hSet : twoTagWordTrace W = V.image encode := by
    ext f
    rw [mem_twoTagWordTrace,Finset.mem_image]
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨g,hg,(hEncode g).symm⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨pack g,Finset.mem_image_of_mem _ hg,hEncode g⟩
  have hDS' : AtMost (twoTagRow '' (↑W : Set ((Y × Y) × (Fin 6 → Bool)))) 1 3 := by
    have hEq : (↑(twoTagWordTrace W) : Set ((Fin 6 ⊕ Bool) → Bool ⊕ (Y ⊕ Y))) =
        twoTagRow '' (↑W : Set ((Y × Y) × (Fin 6 → Bool))) := Set.ext (fun _ => mem_twoTagWordTrace)
    rw [← hEq,hSet]
    exact recode_trace_atMost V index code decode hInv hDS
  obtain ⟨p,b,hpb,hAct⟩ := hTwo W ⟨pack w₀,Finset.mem_image_of_mem _ hw₀⟩ hDS'
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hpb
  rw [← he,hEncode w,hSet] at hAct
  exact ⟨w,hw,(activeDirections_card_le_recode V index code decode hInv hw).trans hAct⟩

set_option maxHeartbeats 1200000 in
/-- The left marginal of every eight-position product witness uses at least
three nonbinary coordinates. The analogous right statement follows by swapping. -/
theorem product_eight_nonbinary_positions_left_of_twoTag {X Y Z L : Type*}
    {F : Set (X → Y)} {G : Set (Z → L)} (hTwo : TwoTagLowActivity Y)
    (hF : AtMost F 1 3) (hG : AtMost G 1 3)
    {x : Fin 8 ↪ X × Z} {rows : Finset (Fin 8 → Y × L)}
    (hc : Cube 1 rows) (hFit : ∀ w ∈ rows, ∃ h ∈ product F G, ∀ j, w j = h (x j)) :
    3 ≤ (Finset.univ.filter (fun i : Fin 8 => 2 < (rows.image (fun w => (w i).1)).card)).card := by
  letI := Classical.decEq (Fin 8 → Y)
  let proj (v : Fin 8 → Y × L) (i : Fin 8) : Y := (v i).1
  let V := rows.image proj
  have hProj : ∀ v ∈ V, ∃ f ∈ F, v = f ∘ (Prod.fst ∘ x) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_,⟨f,hf,g,hg,rfl⟩,hfit⟩ := hFit w hw
    exact ⟨f,hf,funext (fun i => congrArg Prod.fst (hfit i))⟩
  have hDS : AtMost (↑V : Set (Fin 8 → Y)) 1 3 := atMost_of_indexed_trace 1 3 (by decide) hF _ hProj
  by_contra! h
  have hs : (Finset.univ.filter (fun i : Fin 8 => 2 < (V.image (fun f => f i)).card)).card ≤ 2 := by
    simpa only [V,Finset.image_image,Function.comp_def,proj,Nat.lt_succ_iff] using h
  obtain ⟨v,hv,hAct⟩ := exists_eight_trace_low_activity_of_twoTag hTwo V (hc.nonempty.image proj) hDS hs
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  have h5 : 5 ≤ (activeDirections V (proj w)).card := eight_witness_marginal_activity hG hc hFit hw
  omega

end
end LeanPapers.DirectSums.DS
