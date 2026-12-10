import LeanPapers.DirectSums.DSThreeExtremum
import LeanPapers.DirectSums.DSCappedSpectra

/-! Sharp lower-endpoint examples and ordinary DS product extrema. -/

namespace LeanPapers.DirectSums.DS

/-- Place two independent concept classes on disjoint input blocks. -/
def disjointBlocks {X Z Y : Type*} (F : Set (X → Y)) (G : Set (Z → Y)) :
    Set (X ⊕ Z → Y) :=
  {h | (h ∘ Sum.inl) ∈ F ∧ (h ∘ Sum.inr) ∈ G}

private theorem HasDim.join_slices {X Z W Y : Type*} {F : Set (X → Y)}
    {G : Set (Z → Y)} {H : Set (W → Y)} {a b : ℕ}
    (hF : HasDim F 1 a) (hG : HasDim G 1 b) (i : X ↪ W) (j : Z ↪ W)
    (disj : ∀ x z, i x ≠ j z)
    (join : ∀ f ∈ F, ∀ g ∈ G,
      ∃ h ∈ H, (∀ x, h (i x) = f x) ∧ (∀ z, h (j z) = g z)) :
    HasDim H 1 (a+b) := by
  classical
  obtain ⟨x,V,hV,hfitV⟩ := hF
  obtain ⟨z,U,hU,hfitU⟩ := hG
  let coord : Fin (a+b) → W := Fin.addCases (i ∘ x) (j ∘ z)
  have hcoord : Function.Injective coord := by
    intro l m
    refine Fin.addCases ?_ ?_ l <;> intro u <;> refine Fin.addCases ?_ ?_ m <;> intro v hv
    all_goals simp only [coord,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] at hv
    · exact congrArg (Fin.castAdd b) (x.injective (i.injective hv))
    · exact False.elim (disj (x u) (z v) hv)
    · exact False.elim (disj (x v) (z u) hv.symm)
    · exact congrArg (Fin.natAdd a) (z.injective (j.injective hv))
  let row : ((Fin a → Y) × (Fin b → Y)) → Fin (a+b) → Y :=
    fun uv => Fin.addCases uv.1 uv.2
  have hinj : Function.Injective row := by
    intro p p' h
    exact Prod.ext (funext fun u => by simpa [row] using congrFun h (Fin.castAdd b u))
      (funext fun u => by simpa [row] using congrFun h (Fin.natAdd a u))
  let S := (V ×ˢ U).image row
  have hmem (v : Fin a → Y) (u : Fin b → Y) (hv : v ∈ V) (hu : u ∈ U) : row (v,u) ∈ S :=
    Finset.mem_image.mpr ⟨(v,u),Finset.mem_product.mpr ⟨hv,hu⟩,rfl⟩
  refine ⟨⟨coord,hcoord⟩,S,cube_one_iff.mpr ⟨(hV.nonempty.product hU.nonempty).image _,?_⟩,?_⟩
  · intro w hw d
    obtain ⟨⟨v,u⟩,hvu,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hv,hu⟩ := Finset.mem_product.mp hvu
    refine Fin.addCases ?_ ?_ d
    · intro k
      obtain ⟨v',hv',hne,hoff⟩ := (cube_one_iff.mp hV).2 v hv k
      refine ⟨row (v',u),hmem _ _ hv' hu,fun h => hne (congrArg Prod.fst (hinj h)),?_⟩
      intro j hj
      revert hj
      refine Fin.addCases ?_ ?_ j <;> intro l hl
      · simpa only [row,Fin.addCases_left] using hoff l (fun h => hl (congrArg (Fin.castAdd b) h))
      · simp [row]
    · intro k
      obtain ⟨u',hu',hne,hoff⟩ := (cube_one_iff.mp hU).2 u hu k
      refine ⟨row (v,u'),hmem _ _ hv hu',fun h => hne (congrArg Prod.snd (hinj h)),?_⟩
      intro j hj
      revert hj
      refine Fin.addCases ?_ ?_ j <;> intro l hl
      · simp [row]
      · simpa only [row,Fin.addCases_right] using hoff l (fun h => hl (congrArg (Fin.natAdd a) h))
  · intro w hw
    obtain ⟨⟨v,u⟩,hvu,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hv,hu⟩ := Finset.mem_product.mp hvu
    obtain ⟨f,hf,hvfit⟩ := hfitV v hv
    obtain ⟨g,hg,hufit⟩ := hfitU u hu
    obtain ⟨h,hh,hi,hj⟩ := join f hf g hg
    refine ⟨h,hh,?_⟩
    intro k
    refine Fin.addCases ?_ ?_ k
    · intro l
      simp [coord,row,hi,hvfit]
    · intro l
      simp [coord,row,hj,hufit]

private theorem induced_block_witness {X W Y : Type*} {F : Set (X → Y)} {H : Set (W → Y)}
    {n m : ℕ} {x : Fin m ↪ W} {rows : Finset (Fin m → Y)}
    (hC : Cube 1 rows) (hFit : ∀ r ∈ rows, ∃ h ∈ H, ∀ j, r j = h (x j))
    (idx : Fin n ↪ Fin m) (i : X ↪ W) (p : Fin n → X)
    (hp : ∀ k, x (idx k) = i (p k))
    (hres : ∀ h ∈ H, h ∘ i ∈ F) :
    HasDim F 1 n := by
  classical
  have hip : Function.Injective p := fun k l h =>
    idx.injective (x.injective ((hp k).trans ((congrArg i h).trans (hp l).symm)))
  letI := Classical.decEq (Fin n → Y)
  refine ⟨⟨p,hip⟩,rows.image (fun r k => r (idx k)),hC.project idx,?_⟩
  intro r hr
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨h,hh,hvf⟩ := hFit v hv
  exact ⟨h ∘ i,hres h hh,fun k => (hvf _).trans (congrArg h (hp k))⟩

/-- Disjoint block placement adds the two ordinary marginal dimensions. -/
theorem Exact.disjointBlocks {X Z Y : Type*} {F : Set (X → Y)} {G : Set (Z → Y)}
    {a b : ℕ} (hF : Exact F 1 a) (hG : Exact G 1 b) : Exact (disjointBlocks F G) 1 (a+b) := by
  classical
  constructor
  · exact hF.1.join_slices hG.1 ⟨Sum.inl,Sum.inl_injective⟩ ⟨Sum.inr,Sum.inr_injective⟩
      (fun _ _ => Sum.inl_ne_inr) (fun f hf g hg => ⟨Sum.elim f g,⟨hf,hg⟩,fun _ => rfl,fun _ => rfl⟩)
  · intro m hm
    obtain ⟨x,rows,hC,hFit⟩ := hm
    let L : Finset (Fin m) := Finset.univ.filter (fun k => ∃ v, x k = Sum.inl v)
    let R : Finset (Fin m) := Finset.univ.filter (fun k => ¬ ∃ v, x k = Sum.inl v)
    let el : Fin L.card ≃ ↥L := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
    let er : Fin R.card ≃ ↥R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
    let il : Fin L.card ↪ Fin m := el.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    let ir : Fin R.card ↪ Fin m := er.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    have hl (k : Fin L.card) : ∃ v, x (il k) = Sum.inl v :=
      (Finset.mem_filter.mp (el k).property).2
    have hr (k : Fin R.card) : ∃ v, x (ir k) = Sum.inr v := by
      have hn := (Finset.mem_filter.mp (er k).property).2
      cases h : x (ir k) with
      | inl v => exact (hn ⟨v,h⟩).elim
      | inr v => exact ⟨v,rfl⟩
    choose vl hvl using hl
    choose vr hvr using hr
    have ha := hF.2 L.card (induced_block_witness hC hFit il
      ⟨Sum.inl,Sum.inl_injective⟩ vl hvl (fun _ h => h.1))
    have hb := hG.2 R.card (induced_block_witness hC hFit ir
      ⟨Sum.inr,Sum.inr_injective⟩ vr hvr (fun _ h => h.2))
    have hc : L.card+R.card = m := by
      simpa [L,R] using (Finset.univ : Finset (Fin m)).card_filter_add_card_filter_not
        (fun k => ∃ v, x k = Sum.inl v)
    omega

/-- Join product witnesses on the two matched pairs of independent blocks. -/
theorem HasDim.disjointBlocks_product
    {X₁ X₂ Z₁ Z₂ Y V : Type*} {F₁ : Set (X₁ → Y)} {F₂ : Set (X₂ → Y)}
    {G₁ : Set (Z₁ → V)} {G₂ : Set (Z₂ → V)} {a b : ℕ}
    (h₁ : HasDim (product F₁ G₁) 1 a) (h₂ : HasDim (product F₂ G₂) 1 b) :
    HasDim (product (disjointBlocks F₁ F₂) (disjointBlocks G₁ G₂)) 1 (a+b) := by
  let i : X₁ × Z₁ ↪ (X₁ ⊕ X₂) × (Z₁ ⊕ Z₂) :=
    ⟨fun p => (.inl p.1,.inl p.2),fun p q h => Prod.ext
      (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))⟩
  let j : X₂ × Z₂ ↪ (X₁ ⊕ X₂) × (Z₁ ⊕ Z₂) :=
    ⟨fun p => (.inr p.1,.inr p.2),fun p q h => Prod.ext
      (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))⟩
  apply h₁.join_slices h₂ i j (fun _ _ h => Sum.inl_ne_inr (congrArg Prod.fst h))
  rintro _ ⟨f₁,hf₁,g₁,hg₁,rfl⟩ _ ⟨f₂,hf₂,g₂,hg₂,rfl⟩
  exact ⟨_,⟨Sum.elim f₁ f₂,⟨hf₁,hf₂⟩,Sum.elim g₁ g₂,⟨hg₁,hg₂⟩,rfl⟩,fun _ => rfl,fun _ => rfl⟩


/-- Ordinary DS dimension zero bounds every single-input label set by one. -/
theorem AtMost.labelCap_one_of_zero {X Y : Type*} {F : Set (X → Y)}
    (hF : AtMost F 1 0) : LabelCap F 1 := by
  classical
  intro x
  by_cases h : F.Nonempty
  · obtain ⟨f,hf⟩ := h
    refine ⟨{f x},by simp,fun g hg => Finset.mem_singleton.mpr ?_⟩
    by_contra hne
    have hw : HasDim F 1 1 := by
      let r : Fin 1 → Y := fun _ => f x
      let s : Fin 1 → Y := fun _ => g x
      have hrs : r ≠ s := fun h => hne (congrFun h 0).symm
      have off (i : Fin 1) (a b : Fin 1 → Y) : SameOff i a b :=
        fun j h => False.elim (h (Subsingleton.elim j i))
      refine ⟨⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩,{r,s},cube_one_iff.mpr ⟨by simp,?_⟩,?_⟩
      · intro t ht i
        rcases Finset.mem_insert.mp ht with he | he
        · subst t
          exact ⟨s,by simp,Ne.symm hrs,off i s r⟩
        · have he := Finset.mem_singleton.mp he
          subst t
          exact ⟨r,by simp,hrs,off i r s⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with he | he
        · subst t
          exact ⟨f,hf,fun _ => rfl⟩
        · have he := Finset.mem_singleton.mp he
          subst t
          exact ⟨g,hg,fun _ => rfl⟩
    exact Nat.not_succ_le_zero 0 (hF 1 hw)
  · exact ⟨∅,by simp,fun f hf => (h ⟨f,hf⟩).elim⟩

/-- The product keeps the other dimension when the left factor has dimension zero. -/
theorem ordinary_product_exact_of_left_zero {X Y Z L : Type*} {F : Set (X → Y)} {G : Set (Z → L)}
    {b : ℕ} (x : X) (hF : Exact F 1 0) (hG : Exact G 1 b) : Exact (product F G) 1 b := by
  obtain ⟨_,rows,hC,hRep⟩ := hF.1
  obtain ⟨row,hr⟩ := hC.nonempty
  obtain ⟨f,hf,_⟩ := hRep row hr
  exact ⟨hG.1.productRight x hf,fun n hn =>
    (capped_spectrum_unit_side_exact (by decide) hF.2.labelCap_one_of_zero x hf hG).2 n hn.swap⟩

/-- The product keeps the other dimension when the right factor has dimension zero. -/
theorem ordinary_product_exact_of_right_zero {X Y Z L : Type*} {F : Set (X → Y)} {G : Set (Z → L)}
    {a : ℕ} (z : Z) (hF : Exact F 1 a) (hG : Exact G 1 0) : Exact (product F G) 1 a := by
  have h := ordinary_product_exact_of_left_zero z hG hF
  exact ⟨h.1.swap,fun n hn => h.2 n hn.swap⟩

private abbrev binaryBox (d : ℕ) := box (fun _ : Fin d => 2)

private theorem binaryBox_exact (d : ℕ) : Exact (binaryBox d) 1 d := by
  refine ⟨box_witness _ (fun _ => by decide) (Function.Embedding.refl (Fin d))
    (fun _ => le_rfl),?_⟩
  simpa using atMost_card_domain (binaryBox d) 1

private theorem class_nonempty_of_witness {X Y : Type*} {F : Set (X → Y)} {n : ℕ}
    (h : HasDim F 1 n) : F.Nonempty := by
  obtain ⟨_,rows,hC,hFit⟩ := h
  obtain ⟨r,hr⟩ := hC.nonempty
  obtain ⟨f,hf,_⟩ := hFit r hr
  exact ⟨f,hf⟩

/-- The lower and upper bounds of Theorem 6.2 for any two positive marginals. -/
theorem ordinary_product_bounds {X Y Z L : Type*} {F : Set (X → Y)} {G : Set (Z → L)}
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hF : Exact F 1 a) (hG : Exact G 1 b) :
    HasDim (product F G) 1 (max (max a b) (a+b-2)) ∧
      AtMost (product F G) 1 (min (2*a+b-1) (a+2*b-1)) := by
  refine ⟨?_,ordinary_product_bound ha hb hF.2 hG.2⟩
  obtain ⟨f,hf⟩ := class_nonempty_of_witness hF.1
  obtain ⟨g,hg⟩ := class_nonempty_of_witness hG.1
  have hl : HasDim (product F G) 1 a := by
    obtain ⟨z,_,_,_⟩ := hG.1
    exact hF.1.productLeft (z ⟨0,hb⟩) hg
  have hr : HasDim (product F G) 1 b := by
    obtain ⟨x,_,_,_⟩ := hF.1
    exact hG.1.productRight (x ⟨0,ha⟩) hf
  have hp : HasDim (product F G) 1 (a+b-2) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    simpa only [Nat.succ_eq_add_one,show u+1+(v+1)-2 = u+v by omega] using
      HasDim.pin_product (by decide : 1 ≤ 1) hF.1 hG.1
  rw [max_assoc]
  rcases le_total b (a+b-2) with h | h
  · rw [max_eq_right h]
    rcases le_total a (a+b-2) with h' | h'
    · simpa only [max_eq_right h'] using hp
    · simpa only [max_eq_left h'] using hl
  · rw [max_eq_left h]
    rcases le_total a b with h' | h'
    · simpa only [max_eq_right h'] using hr
    · simpa only [max_eq_left h'] using hl

/-- Full binary classes attain the common lower endpoint on positive marginal dimensions. -/
theorem ordinary_product_lower_endpoint_attained {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (F : Set (Fin a → ℕ)) (G : Set (Fin b → ℕ)),
      Exact F 1 a ∧ Exact G 1 b ∧ Exact (product F G) 1 (max (max a b) (a+b-2)) := by
  let F := binaryBox a
  let G := binaryBox b
  have hF : Exact F 1 a := binaryBox_exact a
  have hG : Exact G 1 b := binaryBox_exact b
  refine ⟨F,G,hF,hG,(ordinary_product_bounds ha hb hF hG).1,?_⟩
  simpa using product_finite_domains_upper (F := F) (G := G) (by decide : 0 < 1)

/-- Repeated independent six-cycle blocks contribute two directions per
marginal and five directions to the paired product. -/
private theorem sixCycleBlocks_witness (t : ℕ) :
    ∃ (X : Type) (F : Set (X → ℕ)),
      Exact F 1 (2*t) ∧ HasDim (product F F) 1 (5*t) := by
  induction t with
  | zero =>
    have h := anchoredBox_exact 0 2 1 (by decide) (by decide)
    have hz : (fun _ => 0) ∈ anchoredBox 0 2 := by
      rintro (x | x)
      · exact Nat.zero_lt_succ 1
      · exact Nat.zero_lt_succ 0
    exact ⟨_,_,h,h.1.productLeft (.inr ()) hz⟩
  | succ t ih =>
    obtain ⟨X,F,hF,hP⟩ := ih
    refine ⟨X ⊕ SixCycles.Input,disjointBlocks F SixCycles.conceptClass,?_,?_⟩
    · simpa only [Nat.mul_succ] using hF.disjointBlocks SixCycles.marginal_exact
    · simpa only [Nat.mul_succ] using hP.disjointBlocks_product SixCycles.square_five

/-- Six-cycle blocks plus independent anchored inputs give the general extremal lower bound. -/
theorem ordinary_product_sixCycle_lower (a b : ℕ) :
    ∃ (X Z : Type) (F : Set (X → ℕ)) (G : Set (Z → ℕ)),
      Exact F 1 a ∧ Exact G 1 b ∧ HasDim (product F G) 1 (a+b+min a b/2) := by
  let t := min a b/2
  obtain ⟨X,F,hF,hP⟩ := sixCycleBlocks_witness t
  let u := a-2*t
  let v := b-2*t
  have hat : 2*t ≤ a := (Nat.mul_div_le _ _).trans (min_le_left _ _)
  have hbt : 2*t ≤ b := (Nat.mul_div_le _ _).trans (min_le_right _ _)
  have hu := anchoredBox_exact u 2 1 (by decide) (by decide)
  have hv := anchoredBox_exact v 2 1 (by decide) (by decide)
  have hAnchors : HasDim (product (anchoredBox u 2) (anchoredBox v 2)) 1 (u+v) :=
    (anchoredBox_slice_witness u 2 1 (by decide) (by decide)).anchored_product le_rfl
      (anchoredBox_slice_witness v 2 1 (by decide) (by decide))
  refine ⟨_,_,disjointBlocks F (anchoredBox u 2),disjointBlocks F (anchoredBox v 2),?_,?_,?_⟩
  · simpa only [show 2*t+u = a by dsimp [u]; omega] using hF.disjointBlocks hu
  · simpa only [show 2*t+v = b by dsimp [v]; omega] using hF.disjointBlocks hv
  · simpa only [show 5*t+(u+v) = a+b+t by dsimp [u,v]; omega] using
      hP.disjointBlocks_product hAnchors

private def ordinaryProductWitnessLengths (a b : ℕ) : Set ℕ :=
  {d | ∃ (X Y Z L : Type) (F : Set (X → Y)) (G : Set (Z → L)),
    Exact F 1 a ∧ Exact G 1 b ∧ HasDim (product F G) 1 d}

/-- The supremal product DS dimension at prescribed ordinary marginal dimensions. -/
noncomputable def ordinaryProductExtremum (a b : ℕ) : ℕ :=
  sSup (ordinaryProductWitnessLengths a b)

private theorem ordinaryProductWitnessLengths_nonempty (a b : ℕ) :
    (ordinaryProductWitnessLengths a b).Nonempty := by
  obtain ⟨X,Z,F,G,hF,hG,h⟩ := ordinary_product_sixCycle_lower a b
  exact ⟨_,X,ℕ,Z,ℕ,F,G,hF,hG,h⟩

theorem ordinaryProductExtremum_upper {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ordinaryProductExtremum a b ≤ min (2*a+b-1) (a+2*b-1) := by
  refine csSup_le (ordinaryProductWitnessLengths_nonempty a b) ?_
  rintro d ⟨X,Y,Z,L,F,G,hF,hG,h⟩
  exact ordinary_product_bound ha hb hF.2 hG.2 d h

theorem ordinaryProductExtremum_lower {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a+b+min a b/2 ≤ ordinaryProductExtremum a b := by
  obtain ⟨X,Z,F,G,hF,hG,h⟩ := ordinary_product_sixCycle_lower a b
  refine le_csSup ⟨min (2*a+b-1) (a+2*b-1),?_⟩ ⟨X,ℕ,Z,ℕ,F,G,hF,hG,h⟩
  rintro d ⟨X',Y',Z',L',F',G',hF',hG',hh⟩
  exact ordinary_product_bound ha hb hF'.2 hG'.2 d hh

/-- With a rank-one marginal, the largest product dimension is one more than the other. -/
theorem ordinaryProductExtremum_one {b : ℕ} (hb : 0 < b) :
    ordinaryProductExtremum 1 b = b+1 := by
  have hl := ordinaryProductExtremum_lower (by decide : 0 < 1) hb
  have hu := ordinaryProductExtremum_upper (by decide : 0 < 1) hb
  omega

/-- A rank-two marginal adds precisely three directions to the extremal product. -/
theorem ordinaryProductExtremum_two {b : ℕ} (hb : 2 ≤ b) :
    ordinaryProductExtremum 2 b = b+3 := by
  have hl := ordinaryProductExtremum_lower (by decide : 0 < 2) (by omega : 0 < b)
  have hu := ordinaryProductExtremum_upper (by decide : 0 < 2) (by omega : 0 < b)
  omega

/-- A zero left marginal leaves the supremal product dimension equal to the right dimension. -/
theorem ordinaryProductExtremum_zero_left (b : ℕ) : ordinaryProductExtremum 0 b = b := by
  have hUpper : ∀ d ∈ ordinaryProductWitnessLengths 0 b, d ≤ b := by
    rintro d ⟨X,Y,Z,L,F,G,hF,hG,h⟩
    exact hG.2 d (capped_second_projection hF.2.labelCap_one_of_zero
      (by decide : 1 ≤ 1) (by decide : 1*1 < 1+1) h)
  obtain ⟨X,Z,F,G,hF,hG,h⟩ := ordinary_product_sixCycle_lower 0 b
  have hAttained : b ∈ ordinaryProductWitnessLengths 0 b :=
    ⟨X,ℕ,Z,ℕ,F,G,hF,hG,by simpa using h⟩
  exact le_antisymm (csSup_le ⟨b,hAttained⟩ hUpper)
    (le_csSup ⟨b,fun d hd => hUpper d hd⟩ hAttained)

/-- A zero right marginal leaves the supremal product dimension equal to the left dimension. -/
theorem ordinaryProductExtremum_zero_right (a : ℕ) : ordinaryProductExtremum a 0 = a := by
  have hUpper : ∀ d ∈ ordinaryProductWitnessLengths a 0, d ≤ a := by
    rintro d ⟨X,Y,Z,L,F,G,hF,hG,h⟩
    exact hF.2 d (capped_first_projection hG.2.labelCap_one_of_zero
      (by decide : 1 ≤ 1) (by decide : 1*1 < 1+1) h)
  obtain ⟨X,Z,F,G,hF,hG,h⟩ := ordinary_product_sixCycle_lower a 0
  have hAttained : a ∈ ordinaryProductWitnessLengths a 0 :=
    ⟨X,ℕ,Z,ℕ,F,G,hF,hG,by simpa using h⟩
  exact le_antisymm (csSup_le ⟨a,hAttained⟩ hUpper)
    (le_csSup ⟨a,fun d hd => hUpper d hd⟩ hAttained)

end LeanPapers.DirectSums.DS

