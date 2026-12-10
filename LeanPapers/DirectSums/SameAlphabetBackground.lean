import LeanPapers.DirectSums.FiniteLabelWidthExamples
import LeanPapers.DirectSums.StaggeredCompressionEndpoints

/-! Finite background completion with an unchanged label alphabet. -/

namespace LeanPapers.DirectSums.Lists

namespace FiniteBackground

def menu (a b : ℕ) : Finset (Fin a) :=
  Finset.univ.filter (fun y => y.val < b)

theorem mem_menu {a b : ℕ} {y : Fin a} : y ∈ menu a b ↔ y.val < b := by simp [menu]

theorem card_menu {a b : ℕ} (hba : b ≤ a) : (menu a b).card = b := by
  let e : Fin b ↪ Fin a := ⟨Fin.castLE hba,Fin.castLE_injective _⟩
  have he : menu a b = Finset.univ.map e := by
    ext y
    constructor
    · intro hy
      exact Finset.mem_map.mpr ⟨⟨y.val,mem_menu.mp hy⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · rintro hy
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
      exact mem_menu.mpr z.isLt
  simp [he]

/-- At an ordinary label the total completion agrees with its partial
witness. Background labels may be chosen independently everywhere. -/
def complete {X : Type} {a : ℕ} (F : PartialClass X (Fin a)) (b : ℕ) :
    PartialClass X (Fin a) :=
  {h | ∃ f ∈ F, ∃ g : X → Fin a,
    (∀ x, b ≤ (g x).val → f x = some (g x)) ∧ h = fun x => some (g x)}

theorem total {X : Type} {a b : ℕ} {F : PartialClass X (Fin a)} :
    ∀ f ∈ complete F b, ∀ x, ∃ y, f x = some y := by
  rintro _ ⟨_,_,g,_,rfl⟩ x
  exact ⟨g x,rfl⟩

theorem extend_concepts {X : Type} {a b : ℕ} (F : PartialClass X (Fin a))
    (hb : 0 < b) (hba : b ≤ a) :
    ∀ f ∈ F, ∃ g ∈ complete F b, ∀ x y, f x = some y → g x = some y := by
  intro f hf
  let bg : Fin a := ⟨0,hb.trans_le hba⟩
  let g (x : X) := (f x).getD bg
  refine ⟨fun x => some (g x),⟨f,hf,g,?_,rfl⟩,fun x y h => by simp [g,h]⟩
  intro x h
  cases hx : f x with
  | none => simp [g,hx,bg,hb.not_ge] at h
  | some v => simp [g,hx]

theorem nondegenerate {X : Type} {a b : ℕ} {F : PartialClass X (Fin a)}
    (hF : Nondegenerate F) (hb : 0 < b) (hba : b ≤ a) : Nondegenerate (complete F b) := by
  obtain ⟨f,hf,x,y,hy⟩ := hF
  obtain ⟨g,hg,hFit⟩ := extend_concepts F hb hba f hf
  exact ⟨g,hg,x,y,hFit _ _ hy⟩

theorem exactCompression_complete {X : Type} {a b : ℕ} {F : PartialClass X (Fin a)}
    (hF : ExactCompression F a) (hb : 0 < b) (hba : b ≤ a) :
    ExactCompression (complete F b) a :=
  ⟨hF.1,by simpa using compressible_full_alphabet (complete F b),
    fun j hj h => hF.2.2 j hj
      (compressible_pullback_equiv (Equiv.refl _) (extend_concepts F hb hba) h)⟩

theorem product_width_preserved_lower {X Z : Type} {a b c d k : ℕ}
    {F : PartialClass X (Fin a)} {G : PartialClass Z (Fin b)}
    (hc : 0 < c) (hd : 0 < d) (hca : c ≤ a) (hdb : d ≤ b)
    (hC : Compressible (product (complete F c) (complete G d)) k) :
    Compressible (product F G) k := by
  apply compressible_pullback_equiv (Equiv.refl _) _ hC
  rintro _ ⟨f,hf,g,hg,rfl⟩
  obtain ⟨f',hf',hF⟩ := extend_concepts F hc hca f hf
  obtain ⟨g',hg',hG⟩ := extend_concepts G hd hdb g hg
  refine ⟨fun x => pairLabels (f' x.1) (g' x.2),⟨f',hf',g',hg',rfl⟩,fun x y h => ?_⟩
  cases h₁ : f x.1 with
  | none => simp [pairLabels,h₁] at h
  | some u =>
    cases h₂ : g x.2 with
    | none => simp [pairLabels,h₁,h₂] at h
    | some v =>
      have he : (u,v) = y := Option.some.inj (by simpa only [pairLabels,h₁,h₂] using h)
      subst y
      simp only [Equiv.refl_apply,hF _ _ h₁,hG _ _ h₂,pairLabels]

private def partition {a b : ℕ} (hba : b ≤ a) : Fin a ≃ Fin (a-b) ⊕ Fin b where
  toFun y := if h : y.val < b then Sum.inr ⟨y.val,h⟩ else Sum.inl ⟨y.val-b,by omega⟩
  invFun y := y.elim (fun z => ⟨z.val+b,by omega⟩) (fun z => z.castLE hba)
  left_inv y := by
    dsimp only
    split
    · rfl
    · apply Fin.ext
      change y.val-b+b = y.val
      omega
  right_inv y := by
    cases y with
    | inl y =>
      have hno : ¬y.val+b < b := by omega
      simp only [Sum.elim_inl,dif_neg hno]
      exact congrArg Sum.inl (Fin.ext (Nat.add_sub_cancel _ _))
    | inr y =>
      simp only [Sum.elim_inr,Fin.val_castLE,dif_pos y.isLt]

private theorem ordinary_of_partition {a b : ℕ} (hba : b ≤ a) {y : Fin a} {v : Fin (a-b)}
    (he : partition hba y = Sum.inl v) : b ≤ y.val := by
  by_contra! h
  simp [partition,h] at he

theorem pacListLearnable_complete {X : Type} {a b : ℕ} {F : PartialClass X (Fin a)}
    (hK : PACListLearnable F 1) (hba : b < a) : PACListLearnable (complete F b) (b+1) := by
  let e := partition hba.le
  let default : Fin (a-b) := ⟨0,by omega⟩
  have hOld := (ordinaryProjection_pac hK e default).backgroundCompletion b
  apply pacListLearnable_iff_expected.mpr
  apply (pacListLearnable_iff_expected.mp hOld).pullback id e e.symm e.symm_apply_apply
  rintro _ ⟨f,hF,g,hg,rfl⟩
  let g' := e ∘ g
  refine ⟨fun x => some (g' x),⟨_,⟨f,hF,rfl⟩,g',?_,rfl⟩,fun x y hy => ?_⟩
  · intro x y he
    have ht := hg x (ordinary_of_partition hba.le he)
    change (f x).bind (fun z => (e z).elim some (fun _ => none)) = some y
    rw [ht]
    change e (g x) = Sum.inl y at he
    simp [he]
  · exact congrArg (fun y => y.map e) hy

private noncomputable def recordMenu {X : Type} {a b : ℕ} (M : List (X × Fin a))
    (x : X) : Finset (Fin a) := by
  classical
  exact (M.find? (fun r => decide (r.1 = x ∧ b ≤ r.2.val))).elim (menu a b)
    (fun y => insert y.2 (menu a b))

private theorem recordMenu_width {X : Type} {a b : ℕ} (hba : b ≤ a)
    (M : List (X × Fin a)) (x : X) : (recordMenu (b := b) M x).card ≤ b+1 := by
  classical
  unfold recordMenu
  cases (M.find? (fun r => decide (r.1 = x ∧ b ≤ r.2.val))) with
  | none => exact (card_menu hba).le.trans (Nat.le_succ _)
  | some r => exact (Finset.card_insert_le ..).trans (by rw [card_menu hba])

private theorem recordMenu_background {X : Type} {a b : ℕ}
    (M : List (X × Fin a)) (x : X) (y : Fin a) (hy : y.val < b) :
    y ∈ recordMenu (b := b) M x := by
  classical
  unfold recordMenu
  cases (M.find? (fun r => decide (r.1 = x ∧ b ≤ r.2.val))) with
  | none => exact mem_menu.mpr hy
  | some r => exact Finset.mem_insert_of_mem (mem_menu.mpr hy)

private theorem recordMenu_ordinary {X : Type} {a b : ℕ} (M : List (X × Fin a))
    (f : X → Option (Fin a)) (hM : ∀ r ∈ M, f r.1 = some r.2)
    {r : X × Fin a} (hr : r ∈ M) (h : b ≤ r.2.val) :
    r.2 ∈ recordMenu (b := b) M r.1 := by
  classical
  let pred (s : X × Fin a) := decide (s.1 = r.1 ∧ b ≤ s.2.val)
  have hr' : pred r = true := by simp [pred,h]
  have hFound : ∃ z, M.find? pred = some z :=
    Option.isSome_iff_exists.mp (by rw [List.isSome_find?]; exact List.any_eq_true.mpr ⟨r,hr,hr'⟩)
  obtain ⟨z,hz⟩ := hFound
  have ht := List.find?_some hz
  have hXZ : z.1 = r.1 := (of_decide_eq_true ht).1
  have hrf : f z.1 = some r.2 := by rw [hXZ]; exact hM _ hr
  have hy := Option.some.inj ((hM _ (List.mem_of_find?_eq_some hz)).symm.trans hrf)
  unfold recordMenu
  rw [hz]
  change r.2 ∈ insert z.2 (menu a b)
  rw [hy]
  exact Finset.mem_insert_self _ _

private theorem unbounded_ordinary_support {X : Type} {a b : ℕ} {F : PartialClass X (Fin a)}
    (hba : b+1 < a) (hB : ExactCompression F a) (n : ℕ) :
    ∃ e : Fin n ↪ X, ∃ f ∈ F, ∃ lab : Fin n → Fin a,
      ∀ i, f (e i) = some (lab i) ∧ b ≤ (lab i).val := by
  classical
  by_contra hNo
  have hBounded : Compressible F (b+1) := by
    refine ⟨⟨n,Unit,inferInstance,fun M _ x => recordMenu (b := b) M x,
      fun M s x => recordMenu_width (by omega) M x,?_⟩⟩
    intro S hS
    obtain ⟨f,hf,hFit⟩ := hS
    let P := S.filter (fun r => b ≤ r.2.val)
    have hP : P.card ≤ n := by
      by_contra! hBig
      obtain ⟨T,hSub,hCT⟩ := Finset.exists_subset_card_eq hBig.le
      let u : Fin n ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using hCT)).symm
      have heq (i : Fin n) : f (u i).val.1 = some (u i).val.2 :=
        hFit _ (Finset.mem_filter.mp (hSub (u i).property)).1
      have hI : Function.Injective (fun i => (u i).val.1) := by
        intro i j hij
        apply u.injective
        apply Subtype.ext
        change (u i).val.1 = (u j).val.1 at hij
        have he : f (u i).val.1 = some (u j).val.2 := by rw [hij]; exact heq j
        exact Prod.ext hij (Option.some.inj ((heq i).symm.trans he))
      exact hNo ⟨⟨fun i => (u i).val.1,hI⟩,f,hf,fun i => (u i).val.2,fun i =>
        ⟨heq i,(Finset.mem_filter.mp (hSub (u i).property)).2⟩⟩
    refine ⟨P.toList,(),by simpa using hP,fun r hr => (Finset.mem_filter.mp
      (Finset.mem_toList.mp hr)).1,fun r hr => ?_⟩
    by_cases he : b ≤ r.2.val
    · exact recordMenu_ordinary P.toList f (fun r hr => hFit _
        (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).1)
        (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hr,he⟩)) he
    · exact recordMenu_background _ _ _ (Nat.lt_of_not_ge he)
  exact hba.not_ge (hB.2.2 _ (Nat.succ_pos _) hBounded)

private theorem complete_shatters {X : Type} {a b n : ℕ} {F : PartialClass X (Fin a)}
    (hb : 0 < b) (hba : b ≤ a)
    (h : ∃ e : Fin n ↪ X, ∃ f ∈ F, ∃ labels : Fin n → Fin a,
      ∀ i, f (e i) = some (labels i) ∧ b ≤ (labels i).val) :
    CartesianShatters (complete F b) (b+1) n := by
  classical
  obtain ⟨x,f,hF,label,hL⟩ := h
  let target (i : Fin n) : Fin (b+1) → Fin a :=
    Fin.cons (label i) (Fin.castLE hba)
  have ht (i : Fin n) : Function.Injective (target i) := by
    intro j k he
    revert he
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
    · intro _
      rfl
    · intro hh
      have e : (label i).val = k.val := congrArg Fin.val hh
      have hle := (hL i).2
      omega
    · intro hh
      have e : j.val = (label i).val := congrArg Fin.val hh
      have hle := (hL i).2
      omega
    · intro he
      exact congrArg Fin.succ (Fin.castLE_injective hba (by simpa only [target,Fin.cons_succ] using he))
  refine ⟨x,fun i => ⟨target i,ht i⟩,fun word => ?_⟩
  let bg : Fin a := ⟨0,hb.trans_le hba⟩
  let g (z : X) := if h : ∃ i, x i = z then target (Classical.choose h) (word (Classical.choose h))
    else bg
  refine ⟨fun z => some (g z),⟨f,hF,g,?_,rfl⟩,fun i => ?_⟩
  · intro z hz
    by_cases he : ∃ i, x i = z
    · let j := Classical.choose he
      have eq : x j = z := Classical.choose_spec he
      have hVal : g z = target j (word j) := dif_pos he
      rw [hVal] at hz ⊢
      rw [← eq]
      let q := word j
      change b ≤ (target j q).val at hz
      change f (x j) = some (target j q)
      refine Fin.cases ?_ (fun i => ?_) q hz
      · exact fun _ => (hL j).1
      · intro he
        exact False.elim (i.isLt.not_ge he)
    · have heq : g z = bg := dif_neg he
      rw [heq] at hz
      exact False.elim (hb.not_ge hz)
  · have hi : ∃ j, x j = x i := ⟨i,rfl⟩
    have eq := x.injective (Classical.choose_spec hi)
    change some (g (x i)) = some (target i (word i))
    unfold g
    rw [dif_pos hi,eq]

/-- An interior PAC width is realized by freely completing the
corresponding background symbols without enlarging the alphabet. -/
theorem exactPAC_complete_interior {X : Type} {a b : ℕ} {F : PartialClass X (Fin a)}
    (hK : PACListLearnable F 1) (hB : ExactCompression F a) (hb : 0 < b)
    (hba : b+1 < a) : ExactPACListWidth (complete F b) (b+1) := by
  refine ⟨Nat.succ_pos _,pacListLearnable_complete hK (by omega),fun k _ hk => ?_⟩
  exact not_pacListLearnable_of_unbounded_cubes (fun n =>
    (complete_shatters hb (by omega) (unbounded_ordinary_support hba hB n)).hasDefinedCube hk)

end FiniteBackground


open Staggered

/-- Synchronized full-alphabet stages attain the upper endpoint even
when both prescribed PAC widths are strictly below their compression widths. -/
theorem exists_finite_label_upper_endpoint_interior {a b k l : ℕ}
    (hk : 2 ≤ k) (hka : k < a) (hl : 2 ≤ l) (hlb : l < b) :
    ∃ (X : Type) (F : PartialClass X (Fin a)) (G : PartialClass X (Fin b)),
      Countable X ∧ Nondegenerate F ∧ Nondegenerate G ∧
      (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G, ∀ x, ∃ v, g x = some v) ∧
      ExactPACListWidth F k ∧ ExactPACListWidth G l ∧
      ExactCompression F a ∧ ExactCompression G b ∧ ExactCompression (product F G) (a*b) := by
  classical
  let r := max a b
  let A (side : Bool) := if side then b else a
  let w (_ : ℕ) (side : Bool) := A side
  have hpos (d : ℕ) (side : Bool) : 0 < w d side := by cases side <;> simp [w,A] <;> omega
  have hpow (d : ℕ) (side : Bool) : w d side ≤ 2^(r+1) := by
    have hA : w d side ≤ r := by cases side <;> simp [w,A,r]
    exact hA.trans (Nat.le_of_lt ((Nat.lt_succ_self _).trans (Nat.lt_pow_self (by decide : 1 < 2))))
  let B := makeSequence (r := r) hpos (fun _ _ => le_rfl) hpow
  let X := StageInput B
  let F := margin B false
  let G := margin B true
  have hF : ExactCompression F a :=
    ⟨by omega,by simpa using compressible_full_alphabet F,fun j _ h => le_of_not_gt
      (fun hlt => margin_lower B false (fun n => ⟨n,le_rfl,le_rfl⟩) j hlt h.polynomialCover)⟩
  have hG : ExactCompression G b :=
    ⟨by omega,by simpa using compressible_full_alphabet G,fun j _ h => le_of_not_gt
      (fun hlt => margin_lower B true (fun n => ⟨n,le_rfl,le_rfl⟩) j hlt h.polynomialCover)⟩
  have hC (m : ℕ) (hm : Compressible (product F G) m) : a*b ≤ m := le_of_not_gt
    (fun hlt => product_lower B (by omega : 0 < a) (by omega : 0 < b)
      (fun n => ⟨n,le_rfl,le_rfl,le_rfl⟩) m hlt hm.polynomialCover)
  let bF := k-1
  let bG := l-1
  have hbF : 0 < bF := by dsimp [bF]; omega
  have hbG : 0 < bG := by dsimp [bG]; omega
  have hfa : bF+1 < a := by dsimp [bF]; omega
  have hgb : bG+1 < b := by dsimp [bG]; omega
  have hFa : bF ≤ a := by omega
  have hGb : bG ≤ b := by omega
  have hBF := FiniteBackground.exactCompression_complete hF hbF hFa
  have hBG := FiniteBackground.exactCompression_complete hG hbG hGb
  have hKF := FiniteBackground.exactPAC_complete_interior (staggered_pacListLearnable_one B false) hF hbF hfa
  have hKG := FiniteBackground.exactPAC_complete_interior (staggered_pacListLearnable_one B true) hG hbG hgb
  have hfK : bF+1 = k := by dsimp [bF]; omega
  have hgK : bG+1 = l := by dsimp [bG]; omega
  letI (d : ℕ) : Fintype (B.stage d).X := (B.stage d).finiteX
  refine ⟨X,FiniteBackground.complete F bF,FiniteBackground.complete G bG,inferInstance,
    FiniteBackground.nondegenerate (nondegenerate_margin B false) hbF hFa,
    FiniteBackground.nondegenerate (nondegenerate_margin B true) hbG hGb,
    FiniteBackground.total,FiniteBackground.total,hfK ▸ hKF,hgK ▸ hKG,hBF,hBG,
    Nat.mul_pos hF.1 hG.1,compressible_product hBF.2.1 hBG.2.1,?_⟩
  intro j _ hj
  exact hC j (FiniteBackground.product_width_preserved_lower hbF hbG hFa hGb hj)

end LeanPapers.DirectSums.Lists
