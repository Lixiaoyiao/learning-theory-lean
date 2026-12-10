import LeanPapers.DirectSums.DSFiberProduct
import Mathlib.Logic.Equiv.Fin.Basic

/-! Independent free binary coordinates extend a DS witness. -/

namespace LeanPapers.DirectSums.DS

private theorem HasDim.append_bits
    {X Z Y : Type*} {F : Set (X → Y)} {G : Set (Z → Y)} {n k : ℕ}
    (hF : HasDim F 1 n) (base : X ↪ Z) (tail : Fin k ↪ Z)
    (hSep : ∀ x i, base x ≠ tail i)
    (labels : Fin k → Bool → Y) (hLabels : ∀ i, Function.Injective (labels i))
    (hExtend : ∀ f ∈ F, ∀ bits : Fin k → Bool,
      ∃ g ∈ G, (∀ x, g (base x) = f x) ∧ (∀ i, g (tail i) = labels i (bits i))) :
    HasDim G 1 (n+k) := by
  classical
  obtain ⟨x,W,hW,hFit⟩ := hF
  let e : Fin n ⊕ Fin k ≃ Fin (n+k) := finSumFinEquiv
  let inputs : Fin n ⊕ Fin k ↪ Z := ⟨Sum.elim (base ∘ x) tail,by
    intro u v h
    cases u with
    | inl i =>
      cases v with
      | inl j => exact congrArg Sum.inl (x.injective (base.injective h))
      | inr j => exact False.elim (hSep (x i) j h)
    | inr i =>
      cases v with
      | inl j => exact False.elim (hSep (x j) i h.symm)
      | inr j => exact congrArg Sum.inr (tail.injective h)⟩
  let combine (p : (Fin n → Y) × (Fin k → Bool)) : Fin (n+k) → Y :=
    fun j => Sum.elim p.1 (fun i => labels i (p.2 i)) (e.symm j)
  let R := (W ×ˢ (Finset.univ : Finset (Fin k → Bool))).image combine
  have hi (p : (Fin n → Y) × (Fin k → Bool)) (j : Fin n) :
      combine p (e (.inl j)) = p.1 j := by simp [combine]
  have ht (p : (Fin n → Y) × (Fin k → Bool)) (j : Fin k) :
      combine p (e (.inr j)) = labels j (p.2 j) := by simp [combine]
  have hm (w : Fin n → Y) (hw : w ∈ W) (b : Fin k → Bool) : combine (w,b) ∈ R :=
    Finset.mem_image.mpr ⟨(w,b),Finset.mem_product.mpr ⟨hw,Finset.mem_univ _⟩,rfl⟩
  refine ⟨e.symm.toEmbedding.trans inputs,R,?_,?_⟩
  · apply cube_one_iff.mpr
    have hOld := (cube_one_iff.mp hW).2
    refine ⟨?_,?_⟩
    · obtain ⟨w,hw⟩ := hW.nonempty
      exact ⟨_,hm w hw (fun _ => false)⟩
    · intro r hr i
      obtain ⟨⟨w,b⟩,hwb,rfl⟩ := Finset.mem_image.mp hr
      have hw := (Finset.mem_product.mp hwb).1
      obtain ⟨j,rfl⟩ := e.surjective i
      cases j with
      | inl j =>
        obtain ⟨v,hv,hne,hSame⟩ := hOld w hw j
        refine ⟨combine (v,b),hm v hv b,?_,?_⟩
        · intro he
          apply hne
          funext a
          simpa only [hi] using congrFun he (e (.inl a))
        · intro a ha
          obtain ⟨z,rfl⟩ := e.surjective a
          cases z with
          | inl l =>
            simpa only [hi] using hSame l (fun hz => ha (congrArg e (congrArg Sum.inl hz)))
          | inr l => simp only [ht]
      | inr j =>
        let c := Function.update b j (!(b j))
        refine ⟨combine (w,c),hm w hw c,?_,?_⟩
        · intro he
          have h := hLabels j (by simpa only [ht] using congrFun he (e (.inr j)))
          change Function.update b j (!(b j)) j = b j at h
          rw [Function.update_self] at h
          cases b j <;> simp_all
        · intro a ha
          obtain ⟨z,rfl⟩ := e.surjective a
          cases z with
          | inl l => simp only [hi]
          | inr l =>
            have hne : l ≠ j := fun hz => ha (congrArg e (congrArg Sum.inr hz))
            simp only [ht,c,Function.update_of_ne hne]
  · intro w hw
    obtain ⟨⟨v,b⟩,hvb,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨f,hf,hfFit⟩ := hFit v (Finset.mem_product.mp hvb).1
    obtain ⟨g,hg,hOld,hNew⟩ := hExtend f hf b
    refine ⟨g,hg,fun j => ?_⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i with
    | inl i =>
      rw [hi]
      have hcoord : (e.symm.toEmbedding.trans inputs) (e (.inl i)) = base (x i) := by
        simp [inputs,e]
      rw [hcoord,hOld]
      exact hfFit i
    | inr i =>
      rw [ht]
      have hcoord : (e.symm.toEmbedding.trans inputs) (e (.inr i)) = tail i := by simp [inputs,e]
      rw [hcoord,hNew]

private def padBit {X : Type*} (f : X → ℕ) (b : Bool) : X ⊕ Bool → ℕ :=
  Sum.elim f (fun j => if j then b.toNat else 0)

/-- Add a free binary input and a separate constant anchor. -/
def freeBitPadding {X : Type*} (F : Set (X → ℕ)) : Set (X ⊕ Bool → ℕ) :=
  {g | ∃ f ∈ F, ∃ b, g = padBit f b}

private theorem boolToNat_injective : Function.Injective Bool.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all

private theorem padding_dim_lower {X : Type*} {F : Set (X → ℕ)} {n : ℕ} (h : HasDim F 1 n) :
    HasDim (freeBitPadding F) 1 (n+1) := by
  let base : X ↪ X ⊕ Bool := ⟨Sum.inl,Sum.inl_injective⟩
  let tail : Fin 1 ↪ X ⊕ Bool := ⟨fun _ => .inr true,fun i j _ => Subsingleton.elim i j⟩
  apply h.append_bits base tail (fun _ _ => Sum.inl_ne_inr) (fun _ => Bool.toNat)
  · intro _
    exact boolToNat_injective
  · intro f hf bits
    exact ⟨padBit f (bits 0),⟨f,hf,bits 0,rfl⟩,fun _ => rfl,fun i => by fin_cases i; rfl⟩

private theorem padding_dim_upper {X : Type*} {F : Set (X → ℕ)} {n : ℕ} (h : AtMost F 1 n) :
    AtMost (freeBitPadding F) 1 (n+1) := by
  classical
  intro m hm
  obtain ⟨x,rows,hC,hFit⟩ := hm
  have hAnchor (i : Fin m) : x i ≠ .inr false := by
    intro he
    obtain ⟨w,hw⟩ := hC.nonempty
    obtain ⟨v,hv,hne,hOff⟩ := (cube_one_iff.mp hC).2 w hw i
    obtain ⟨_,⟨f,hf,b,rfl⟩,hwF⟩ := hFit w hw
    obtain ⟨_,⟨g,hg,c,rfl⟩,hvF⟩ := hFit v hv
    apply hne (eq_of_sameOff_of_eq hOff ?_)
    rw [hwF,hvF,he]
    rfl
  let S : Finset (Fin m) := Finset.univ.filter (fun i => ∃ z, Sum.inl z = x i)
  have hS : (Finset.univ \ S).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hTail (a : Fin m) (ha : a ∉ S) : x a = .inr true := by
      cases he : x a with
      | inl z => exact False.elim (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,he.symm⟩))
      | inr b =>
        cases b
        · exact False.elim (hAnchor a he)
        · rfl
    exact x.injective ((hTail _ (Finset.mem_sdiff.mp hi).2).trans
      (hTail _ (Finset.mem_sdiff.mp hj).2).symm)
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let s : Fin S.card ↪ Fin m := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hPre (i : Fin S.card) : ∃ z, Sum.inl z = x (s i) :=
    (Finset.mem_filter.mp (e i).property).2
  choose project hProject using hPre
  have hsInj : Function.Injective project := by
    intro i j hij
    apply s.injective (x.injective ?_)
    exact (hProject i).symm.trans ((congrArg Sum.inl hij).trans (hProject j))
  have hDim : HasDim F 1 S.card := by
    letI := Classical.decEq (Fin S.card → ℕ)
    refine ⟨⟨project,hsInj⟩,rows.image (fun w j => w (s j)),hC.project s,?_⟩
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨_,⟨f,hf,b,rfl⟩,hvF⟩ := hFit v hv
    refine ⟨f,hf,fun j => ?_⟩
    change v (s j) = f (project j)
    rw [hvF,← hProject j]
    rfl
  have hl := h _ hDim
  have he := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ,Fintype.card_fin] at he
  omega

/-- Padding by a single free bit increases the ordinary marginal dimension
by one and supplies a constant input for product constructions. -/
theorem Exact.freeBitPadding {X : Type*} {F : Set (X → ℕ)} {n : ℕ} (h : Exact F 1 n) :
    Exact (freeBitPadding F) 1 (n+1) := ⟨padding_dim_lower h.1,padding_dim_upper h.2⟩

/-- Padding both factors by a free bit and an anchor adds two independent
directions to every existing product witness. -/
theorem HasDim.freeBitPadding_product {X Z : Type*} {F : Set (X → ℕ)} {G : Set (Z → ℕ)}
    {n : ℕ} (h : HasDim (product F G) 1 n) :
    HasDim (product (freeBitPadding F) (freeBitPadding G)) 1 (n+2) := by
  let base : X × Z ↪ (X ⊕ Bool) × (Z ⊕ Bool) :=
    ⟨fun p => (.inl p.1,.inl p.2),fun _ _ he => Prod.ext
      (Sum.inl.inj (congrArg Prod.fst he)) (Sum.inl.inj (congrArg Prod.snd he))⟩
  let tail : Fin 2 ↪ (X ⊕ Bool) × (Z ⊕ Bool) :=
    ⟨fun i => if i = 0 then (.inr true,.inr false) else (.inr false,.inr true),by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all⟩
  let label (i : Fin 2) (b : Bool) : ℕ × ℕ :=
    if i = 0 then (b.toNat,0) else (0,b.toNat)
  refine h.append_bits base tail ?_ label ?_ ?_
  · intro x i h
    fin_cases i <;> exact Sum.inl_ne_inr (congrArg Prod.fst h)
  · intro i b c he
    apply boolToNat_injective
    by_cases hi : i = 0 <;> simpa [label,hi] using he
  · rintro _ ⟨f,hf,g,hg,rfl⟩ bits
    refine ⟨fun p => (padBit f (bits 0) p.1,padBit g (bits 1) p.2),
      ⟨_,⟨f,hf,_,rfl⟩,_,⟨g,hg,_,rfl⟩,rfl⟩,fun _ => rfl,fun i => ?_⟩
    fin_cases i <;> simp [tail,label,padBit]

/-- The universal upper bound for two ordinary DS-dimension-three factors. -/
theorem ordinary_product_atMost_eight_of_three {X Y Z L : Type*}
    {F : Set (X → Y)} {G : Set (Z → L)} (hF : AtMost F 1 3) (hG : AtMost G 1 3) :
    AtMost (product F G) 1 8 := by
  simpa using ordinary_product_bound (by decide : 0 < 3) (by decide : 0 < 3) hF hG

/-- A finite class of ordinary DS dimension three whose square admits
a seven-direction witness. Together with the universal upper bound,
this gives the paper's (7 le M(3,3) le 8). -/
theorem ordinary_three_square_seven_witness :
    ∃ (X : Type) (_ : Fintype X) (F : Set (X → ℕ)),
      Exact F 1 3 ∧ HasDim (product F F) 1 7 :=
  ⟨_,inferInstance,_,SixCycles.marginal_exact.freeBitPadding,
    SixCycles.square_five.freeBitPadding_product⟩


/-- Largest possible ordinary DS product-witness length for two
ordinary DS-dimension-three classes. -/
noncomputable def ordinaryThreeExtremum : ℕ :=
  sSup {n : ℕ | ∃ (X Y Z L : Type) (F : Set (X → Y)) (G : Set (Z → L)),
    Exact F 1 3 ∧ Exact G 1 3 ∧ HasDim (product F G) 1 n}

/-- The unrestricted extremum for marginal dimensions \(3,3\) lies in
\(\{7,8\}\). -/
theorem ordinaryThreeExtremum_eq_seven_or_eight :
    ordinaryThreeExtremum = 7 ∨ ordinaryThreeExtremum = 8 := by
  let S : Set ℕ := {n | ∃ (X Y Z L : Type) (F : Set (X → Y)) (G : Set (Z → L)),
    Exact F 1 3 ∧ Exact G 1 3 ∧ HasDim (product F G) 1 n}
  have hUpper : ∀ n ∈ S, n ≤ 8 := by
    rintro n ⟨X,Y,Z,L,F,G,hF,hG,h⟩
    exact ordinary_product_atMost_eight_of_three hF.2 hG.2 n h
  obtain ⟨X,_,F,hF,hSq⟩ := ordinary_three_square_seven_witness
  have hSeven : 7 ∈ S := ⟨X,ℕ,X,ℕ,F,F,hF,hF,hSq⟩
  have hLo : 7 ≤ sSup S := le_csSup ⟨8,fun _ h => hUpper _ h⟩ hSeven
  have hHi : sSup S ≤ 8 := csSup_le ⟨7,hSeven⟩ (fun _ h => hUpper _ h)
  change sSup S = 7 ∨ sSup S = 8
  omega

end LeanPapers.DirectSums.DS
