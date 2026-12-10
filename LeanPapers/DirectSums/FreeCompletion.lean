import LeanPapers.DirectSums.Lists
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finite.Sum

/-! Free completion with an exclusive label for each partial concept. -/

namespace LeanPapers.DirectSums.Lists

universe u v
variable {X : Type u} {Y : Type v}

abbrev CompletionLabel (F : PartialClass X Y) := Y ⊕ ↥F

def completeValue {F : PartialClass X Y} (f : ↥F) (x : X) : CompletionLabel F :=
  match f.val x with
  | some y => Sum.inl y
  | none => Sum.inr f

def freeCompletion (F : PartialClass X Y) : PartialClass X (CompletionLabel F) :=
  {h | ∃ f : ↥F, h = fun x => some (completeValue f x)}

private def ordinaryPart {F : PartialClass X Y} (y : CompletionLabel F) : Option Y :=
  y.elim some (fun _ => none)

private def tagRecord {F : PartialClass X Y} (r : X × Y) : X × CompletionLabel F :=
  (r.1, Sum.inl r.2)

private def ordinaryRecord {F : PartialClass X Y} (r : X × CompletionLabel F) : Option (X × Y) :=
  (ordinaryPart r.2).map (fun y => (r.1,y))

private theorem tag_of_ordinary {F : PartialClass X Y} {r : X × CompletionLabel F}
    {s : X × Y} (hs : ordinaryRecord r = some s) : tagRecord s = r := by
  rcases r with ⟨x,y|f⟩
  · simp only [ordinaryRecord, ordinaryPart, Sum.elim_inl, Option.map_some,
      Option.some.injEq] at hs
    subst s
    rfl
  · simp [ordinaryRecord, ordinaryPart] at hs

private def ordinaryRecords {F : PartialClass X Y} (S : Finset (X × CompletionLabel F)) :
    Finset (X × Y) :=
  S.filterMap ordinaryRecord
    (fun _ _ _ h₁ h₂ => (tag_of_ordinary h₁).symm.trans (tag_of_ordinary h₂))

private def ordinaryMenu {F : PartialClass X Y} (L : Finset (CompletionLabel F)) : Finset Y :=
  L.filterMap ordinaryPart (fun x y z h₁ h₂ => by
    cases x <;> cases y <;> simp_all [ordinaryPart])

private theorem ordinaryMenu_card {F : PartialClass X Y} (L : Finset (CompletionLabel F)) :
    (ordinaryMenu L).card ≤ L.card := by
  apply Finset.card_le_card_of_injOn Sum.inl _ Sum.inl_injective.injOn
  intro a ha
  obtain ⟨b,hb,he⟩ := (Finset.mem_filterMap ordinaryPart).mp ha
  cases b <;> simp_all [ordinaryPart]

private theorem ordinaryMenu_mem {F : PartialClass X Y} {L : Finset (CompletionLabel F)}
    {y : Y} (hy : Sum.inl y ∈ L) : y ∈ ordinaryMenu L :=
  (Finset.mem_filterMap ordinaryPart).mpr ⟨Sum.inl y, hy, rfl⟩

private theorem completes_ordinary {F : PartialClass X Y} {f : ↥F} {x : X} {y : Y}
    (h : completeValue f x = Sum.inl y) : f.val x = some y := by
  cases hx : f.val x <;> simp [completeValue, hx] at h ⊢
  exact h

private theorem completes_private {F : PartialClass X Y} {f g : ↥F} {x : X}
    (h : completeValue f x = Sum.inr g) : f = g := by
  cases hx : f.val x <;> simp [completeValue, hx] at h
  exact h

/-- One observed private label identifies the completed concept. Otherwise the
original scheme is run on the ordinary records. -/
noncomputable def Scheme.freeComplete {F : PartialClass X Y} {w : ℕ}
    (hw : 0 < w) (p : Scheme F w) : Scheme (freeCompletion F) w := by
  classical
  letI := p.finiteState
  let decoder (M : List (X × CompletionLabel F)) (s : Option p.State) (x : X) :
      Finset (CompletionLabel F) :=
    match s with
    | some s => (p.decode (M.filterMap ordinaryRecord) s x).image Sum.inl
    | none =>
      match M.head? with
      | some (_, Sum.inr f) => {completeValue f x}
      | _ => ∅
  refine ⟨max 1 p.budget, Option p.State, inferInstance, decoder, ?_, ?_⟩
  · intro M s x
    cases s with
    | some s => exact Finset.card_image_le.trans (p.card_decode _ _ _)
    | none =>
      cases hm : M.head? with
      | none => simp [decoder, hm]
      | some r =>
        rcases r with ⟨z,y|f⟩
        · simp [decoder, hm]
        · simpa [decoder, hm] using (show 1 ≤ w by omega)
  · intro S hS
    obtain ⟨_,⟨f,rfl⟩,hfit⟩ := hS
    by_cases hpriv : ∃ r ∈ S, ∃ g : ↥F, r.2 = Sum.inr g
    · obtain ⟨r,hr,g,hrg⟩ := hpriv
      have hfg : f = g := completes_private ((Option.some.inj (hfit r hr)).trans hrg)
      rcases r with ⟨x,y⟩
      change y = Sum.inr g at hrg
      subst y
      subst g
      refine ⟨[(x,Sum.inr f)],none,le_max_left _ _,by simpa using hr,?_⟩
      intro t ht
      have he := Option.some.inj (hfit t ht)
      change t.2 ∈ ({completeValue f t.1} : Finset _)
      exact Finset.mem_singleton.mpr he.symm
    · let T := ordinaryRecords S
      have hT : Represents F T := by
        refine ⟨f.val,f.2,?_⟩
        intro r hr
        obtain ⟨s,hs,hsr⟩ := (Finset.mem_filterMap ordinaryRecord).mp hr
        have htag := tag_of_ordinary hsr
        exact completes_ordinary (by simpa only [← htag] using Option.some.inj (hfit s hs))
      obtain ⟨M,s,hM,hMmem,hMfit⟩ := p.consistent _ hT
      have hsub (r : X × Y) (hr : r ∈ M) : tagRecord r ∈ S := by
        obtain ⟨t,ht,htr⟩ := (Finset.mem_filterMap ordinaryRecord).mp (hMmem r hr)
        exact tag_of_ordinary htr ▸ ht
      refine ⟨M.map tagRecord,some s,by simp only [List.length_map]; exact hM.trans (le_max_right _ _),?_,?_⟩
      · intro r hr
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
        exact hsub t ht
      · intro r hr
        rcases r with ⟨x,y|g⟩
        · have hOrd : (x,y) ∈ T := (Finset.mem_filterMap ordinaryRecord).mpr ⟨(x,Sum.inl y),hr,rfl⟩
          have hm : List.filterMap ordinaryRecord (List.map (tagRecord (F := F)) M) = M := by
            rw [List.filterMap_map]
            change M.filterMap some = M
            exact List.filterMap_some
          change Sum.inl y ∈ (p.decode ((M.map tagRecord).filterMap ordinaryRecord) s x).image Sum.inl
          rw [hm]
          exact Finset.mem_image.mpr ⟨y,hMfit (x,y) hOrd,rfl⟩
        · exact False.elim (hpriv ⟨(x,Sum.inr g),hr,g,rfl⟩)

private theorem tag_filterMap {F : PartialClass X Y} (M : List (X × CompletionLabel F))
    (h : ∀ r ∈ M, ∃ t, tagRecord t = r) :
    (M.filterMap ordinaryRecord).map (tagRecord (F := F)) = M := by
  induction M with
  | nil => rfl
  | cons r M ih =>
    obtain ⟨t,rfl⟩ := h r (by simp)
    have hc : ordinaryRecord (tagRecord (F := F) t) = some t := rfl
    rw [List.filterMap_cons, hc]
    change tagRecord t :: (M.filterMap ordinaryRecord).map tagRecord = tagRecord t :: M
    rw [ih (fun a ha => h a (by simp [ha]))]

/-- Running a completed scheme on tagged ordinary records recovers an
ordinary scheme with the same width. -/
noncomputable def Scheme.removeCompletion {F : PartialClass X Y} {w : ℕ}
    (p : Scheme (freeCompletion F) w) : Scheme F w := by
  classical
  refine ⟨p.budget,p.State,p.finiteState,
    fun M s x => ordinaryMenu (p.decode (M.map tagRecord) s x),
    fun M s x => (ordinaryMenu_card _).trans (p.card_decode _ _ _),?_⟩
  intro S hS
  have ht : Represents (freeCompletion F) (S.image (tagRecord (F := F))) := by
    obtain ⟨f,hf,hfit⟩ := hS
    let f' : ↥F := ⟨f,hf⟩
    refine ⟨fun x => some (completeValue f' x),⟨f',rfl⟩,?_⟩
    intro r hr
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    exact congrArg some (show completeValue f' t.1 = Sum.inl t.2 by
      simp [completeValue, f', hfit t ht])
  obtain ⟨M,s,hM,hMsub,hMfit⟩ := p.consistent _ ht
  have hmap := tag_filterMap M (fun r hr =>
    let ⟨t,_,he⟩ := Finset.mem_image.mp (hMsub r hr); ⟨t,he⟩)
  refine ⟨M.filterMap ordinaryRecord,s,(List.length_filterMap_le _ _).trans hM,?_,?_⟩
  · intro r hr
    obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp hr
    obtain ⟨z,hz,hzt⟩ := Finset.mem_image.mp (hMsub t ht)
    have hrz : r = z := by
      have := tag_of_ordinary he
      rw [← hzt] at this
      exact Option.some.inj (congrArg ordinaryRecord this)
    exact hrz ▸ hz
  · intro r hr
    change r.2 ∈ ordinaryMenu (p.decode ((M.filterMap ordinaryRecord).map tagRecord) s r.1)
    rw [hmap]
    exact ordinaryMenu_mem (hMfit (tagRecord r) (Finset.mem_image_of_mem _ hr))

/-- Compression width is invariant under free completion of a single class. -/
theorem compressible_freeCompletion_iff {F : PartialClass X Y} {w : ℕ} (hw : 0 < w) :
    Compressible (freeCompletion F) w ↔ Compressible F w :=
  ⟨fun ⟨p⟩ => ⟨p.removeCompletion⟩, fun ⟨p⟩ => ⟨p.freeComplete hw⟩⟩

theorem exactCompression_freeCompletion_iff {F : PartialClass X Y} {w : ℕ} :
    ExactCompression (freeCompletion F) w ↔ ExactCompression F w := by
  constructor <;> rintro ⟨hp,h₁,h₂⟩
  · exact ⟨hp,(compressible_freeCompletion_iff hp).mp h₁,
      fun v hv h => h₂ v hv ((compressible_freeCompletion_iff hv).mpr h)⟩
  · exact ⟨hp,(compressible_freeCompletion_iff hp).mpr h₁,
      fun v hv h => h₂ v hv ((compressible_freeCompletion_iff hv).mp h)⟩


section Products

universe w z
variable {Z : Type w} {V : Type z}

private def tagFirst {F : PartialClass X Y} (p : Y × V) : CompletionLabel F × V :=
  (Sum.inl p.1,p.2)

private def eraseFirst {F : PartialClass X Y} (p : CompletionLabel F × V) : Option (Y × V) :=
  (ordinaryPart p.1).map (fun y => (y,p.2))

private theorem tagFirst_of_erase {F : PartialClass X Y} {p : CompletionLabel F × V}
    {q : Y × V} (h : eraseFirst p = some q) : tagFirst q = p := by
  rcases p with ⟨y|f,v⟩
  · simp [eraseFirst, ordinaryPart] at h
    subst q
    rfl
  · simp [eraseFirst, ordinaryPart] at h

private def tagFirstRecord {F : PartialClass X Y} (r : (X × Z) × (Y × V)) :
    (X × Z) × (CompletionLabel F × V) :=
  (r.1,tagFirst r.2)

private def eraseFirstRecord {F : PartialClass X Y} (r : (X × Z) × (CompletionLabel F × V)) :
    Option ((X × Z) × (Y × V)) :=
  (eraseFirst r.2).map (fun y => (r.1,y))

private theorem tagFirstRecord_of_erase {F : PartialClass X Y}
    {r : (X × Z) × (CompletionLabel F × V)} {s : (X × Z) × (Y × V)}
    (h : eraseFirstRecord r = some s) : tagFirstRecord s = r := by
  cases he : eraseFirst r.2 with
  | none => simp [eraseFirstRecord, he] at h
  | some z =>
    simp [eraseFirstRecord,he] at h
    subst s
    exact Prod.ext rfl (tagFirst_of_erase he)

private def projectSecondRecord {F : PartialClass X Y}
    (r : (X × Z) × (CompletionLabel F × V)) : Z × V :=
  (r.1.2,r.2.2)

private theorem completedSample_labels {F : PartialClass X Y} {G : PartialClass Z V}
    {S : Finset ((X × Z) × (CompletionLabel F × V))}
    (h : Represents (product (freeCompletion F) G) S) :
    ∃ f : ↥F, ∃ g ∈ G, ∀ r ∈ S,
      completeValue f r.1.1 = r.2.1 ∧ g r.1.2 = some r.2.2 := by
  obtain ⟨_,⟨_,⟨f,rfl⟩,g,hg,rfl⟩,hfit⟩ := h
  refine ⟨f,g,hg,?_⟩
  intro r hr
  have hh := hfit r hr
  change pairLabels (some (completeValue f r.1.1)) (g r.1.2) = some r.2 at hh
  cases hgz : g r.1.2 with
  | none => simp [hgz,pairLabels] at hh
  | some v =>
    simp [pairLabels,hgz] at hh
    exact ⟨congrArg Prod.fst hh,congrArg some (congrArg Prod.snd hh)⟩

/-- Complete the first factor of the product. A private first label identifies
that factor and permits use of a scheme on the second factor alone. -/
noncomputable def Scheme.freeCompleteLeft {F : PartialClass X Y} {G : PartialClass Z V} {w : ℕ}
    (p : Scheme (Lists.product F G) w)
    {f₀ : X → Option Y} (hf₀ : f₀ ∈ F) {x₀ : X} {y₀ : Y} (h₀ : f₀ x₀ = some y₀) :
    Scheme (Lists.product (freeCompletion F) G) w := by
  classical
  let q := p.swapFactors.projectLeft hf₀ h₀
  letI := p.finiteState
  letI := q.finiteState
  let decode (M : List ((X × Z) × (CompletionLabel F × V))) (s : p.State ⊕ q.State)
      (x : X × Z) : Finset (CompletionLabel F × V) :=
    match s with
    | Sum.inl s => (p.decode (M.filterMap eraseFirstRecord) s x).image tagFirst
    | Sum.inr s =>
      match M.head? with
      | some (_,Sum.inr f,_) => {completeValue f x.1} ×ˢ
        q.decode (M.tail.map projectSecondRecord) s x.2
      | _ => ∅
  refine ⟨max p.budget (1+q.budget),p.State ⊕ q.State,inferInstance,decode,?_,?_⟩
  · intro M s x
    cases s with
    | inl s => exact Finset.card_image_le.trans (p.card_decode _ _ _)
    | inr s =>
      cases hm : M.head? with
      | none => simp [decode,hm]
      | some r =>
        rcases r with ⟨_,_|_,_⟩
        · simp [decode,hm]
        · simpa [decode,hm,Finset.card_product] using q.card_decode (M.tail.map projectSecondRecord) s x.2
  · intro S hS
    obtain ⟨f,g,hg,hfit⟩ := completedSample_labels hS
    by_cases hprivate : ∃ r ∈ S, ∃ f' : ↥F, r.2.1 = Sum.inr f'
    · obtain ⟨r,hr,f',hrf⟩ := hprivate
      have hEq : f = f' := completes_private ((hfit r hr).1.trans hrf)
      rcases r with ⟨x,y,v⟩
      change y = Sum.inr f' at hrf
      subst y
      subst f'
      have hG : Represents G (S.image projectSecondRecord) := by
        refine ⟨g,hg,?_⟩
        intro s hs
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
        exact (hfit t ht).2
      obtain ⟨L,s,hL,hLsub,hLfit⟩ := q.consistent _ hG
      obtain ⟨M,hmap,hLen,hSub⟩ := liftRecords projectSecondRecord S L hLsub
      refine ⟨(x,Sum.inr f,v)::M,Sum.inr s,?_,?_,?_⟩
      · simp only [List.length_cons]
        have hM := hLen.trans_le hL
        have := le_max_right p.budget (1+q.budget)
        omega
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hr
        · exact hSub t ht
      · intro t ht
        change t.2 ∈ ({completeValue f t.1.1} : Finset _) ×ˢ q.decode (M.map projectSecondRecord) s t.1.2
        rw [hmap]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_singleton.mpr (hfit t ht).1.symm,
            hLfit (projectSecondRecord t) (Finset.mem_image_of_mem _ ht)⟩
    · let T := S.filterMap eraseFirstRecord
        (fun _ _ _ h₁ h₂ => (tagFirstRecord_of_erase h₁).symm.trans (tagFirstRecord_of_erase h₂))
      have hT : Represents (Lists.product F G) T := by
        refine ⟨fun p : X × Z => pairLabels (f.val p.1) (g p.2),⟨f.val,f.2,g,hg,rfl⟩,?_⟩
        intro r hr
        obtain ⟨t,ht,he⟩ := (Finset.mem_filterMap eraseFirstRecord).mp hr
        have hf := hfit t ht
        rw [← tagFirstRecord_of_erase he] at hf
        change completeValue f r.1.1 = Sum.inl r.2.1 ∧ g r.1.2 = some r.2.2 at hf
        change pairLabels (f.val r.1.1) (g r.1.2) = some r.2
        calc
          _ = pairLabels (some r.2.1) (some r.2.2) := by rw [completes_ordinary hf.1,hf.2]
          _ = some r.2 := by cases r.2; rfl
      obtain ⟨M,s,hM,hSub,hFit⟩ := p.consistent _ hT
      refine ⟨M.map tagFirstRecord, Sum.inl s,?_,?_,?_⟩
      · simpa only [List.length_map] using hM.trans (le_max_left _ _)
      · intro r hr
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
        obtain ⟨a,ha,hea⟩ := (Finset.mem_filterMap eraseFirstRecord).mp (hSub t ht)
        exact tagFirstRecord_of_erase hea ▸ ha
      · intro r hr
        rcases r with ⟨x,y|f',v⟩
        · let t : (X × Z) × (Y × V) := (x,y,v)
          have ht : t ∈ T := (Finset.mem_filterMap eraseFirstRecord).mpr ⟨(x,Sum.inl y,v),hr,rfl⟩
          have hm : List.filterMap eraseFirstRecord (M.map (tagFirstRecord (F := F))) = M := by
            rw [List.filterMap_map]
            change M.filterMap some = M
            exact List.filterMap_some
          change (Sum.inl y,v) ∈ (p.decode ((M.map tagFirstRecord).filterMap eraseFirstRecord) s x).image tagFirst
          rw [hm]
          exact Finset.mem_image.mpr ⟨(y,v),hFit t ht,rfl⟩
        · exact False.elim (hprivate ⟨(x,Sum.inr f',v),hr,f',rfl⟩)

noncomputable def Scheme.removeCompletionLeft {F : PartialClass X Y} {G : PartialClass Z V} {w : ℕ}
    (p : Scheme (Lists.product (freeCompletion F) G) w) : Scheme (Lists.product F G) w := by
  classical
  let table (L : Finset (CompletionLabel F × V)) := L.filterMap eraseFirst
    (fun _ _ _ h₁ h₂ => (tagFirst_of_erase h₁).symm.trans (tagFirst_of_erase h₂))
  refine ⟨p.budget,p.State,p.finiteState,
    fun M s x => table (p.decode (M.map tagFirstRecord) s x),?_,?_⟩
  · intro M s x
    apply le_trans ?_ (p.card_decode (M.map tagFirstRecord) s x)
    refine Finset.card_le_card_of_injOn tagFirst ?_ ?_
    · intro b hb
      obtain ⟨c,hc,he⟩ := (Finset.mem_filterMap eraseFirst).mp hb
      exact tagFirst_of_erase he ▸ hc
    · intro b _ c _ he
      exact Option.some.inj (congrArg eraseFirst he)
  · intro S hS
    have ht : Represents (Lists.product (freeCompletion F) G) (S.image (tagFirstRecord (F := F))) := by
      obtain ⟨_,⟨f,hf,g,hg,rfl⟩,hfit⟩ := hS
      let f' : ↥F := ⟨f,hf⟩
      refine ⟨fun p : X × Z => pairLabels (some (completeValue f' p.1)) (g p.2),
        ⟨_,⟨f',rfl⟩,g,hg,rfl⟩,?_⟩
      intro t ht
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
      have hh := hfit r hr
      change pairLabels (f r.1.1) (g r.1.2) = some r.2 at hh
      cases hF : f r.1.1 <;> cases hG : g r.1.2 <;> simp [pairLabels,hF,hG] at hh
      simp [pairLabels,completeValue,f',tagFirstRecord,tagFirst,hF,hG]
      exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
    obtain ⟨M,s,hM,hSub,hFit⟩ := p.consistent _ ht
    obtain ⟨N,hMap,hLen,hN⟩ := liftRecords tagFirstRecord S M hSub
    refine ⟨N,s,hLen.trans_le hM,hN,?_⟩
    intro r hr
    change r.2 ∈ table (p.decode (N.map tagFirstRecord) s r.1)
    rw [hMap]
    exact (Finset.mem_filterMap eraseFirst).mpr
      ⟨tagFirst r.2,hFit (tagFirstRecord r) (Finset.mem_image_of_mem _ hr),rfl⟩

theorem compressible_freeCompletion_product_iff {F : PartialClass X Y} {G : PartialClass Z V}
    {w : ℕ} {f : X → Option Y} {g : Z → Option V} (hf : f ∈ F) (hg : g ∈ G)
    {x : X} {y : Y} {z : Z} {v : V} (hfx : f x = some y) (hgz : g z = some v) :
    Compressible (product (freeCompletion F) (freeCompletion G)) w ↔
      Compressible (product F G) w := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.removeCompletionLeft.swapFactors.removeCompletionLeft.swapFactors⟩
  · rintro ⟨p⟩
    exact ⟨((p.swapFactors.freeCompleteLeft hg hgz).swapFactors).freeCompleteLeft hf hfx⟩

end Products

end LeanPapers.DirectSums.Lists
