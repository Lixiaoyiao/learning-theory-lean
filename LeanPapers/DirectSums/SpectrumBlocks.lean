import LeanPapers.DirectSums.PACSpectrum

/-! Adding a full-label block to a partial class preserves its compression threshold
and prescribes its PAC threshold when the original PAC width is one. -/

namespace LeanPapers.DirectSums.Lists

open DS
universe u v w
variable {X : Type u} {Z : Type v} {Y : Type w}

private def leftBlock (f : X → Option Y) : X ⊕ Z → Option Y :=
  Sum.elim f (fun _ => none)

private def rightBlock (f : Z → Option Y) : X ⊕ Z → Option Y :=
  Sum.elim (fun _ => none) f

def blockUnion (F : PartialClass X Y) (G : PartialClass Z Y) :
    PartialClass (X ⊕ Z) Y :=
  leftBlock '' F ∪ rightBlock '' G

theorem compressible_of_blockUnion {F : PartialClass X Y} {G : PartialClass Z Y}
    {w : ℕ} (h : Compressible (blockUnion F G) w) : Compressible F w := by
  classical
  obtain ⟨C⟩ := h
  let tag (r : X × Y) : (X ⊕ Z) × Y := (Sum.inl r.1,r.2)
  refine ⟨⟨C.budget,C.State,C.finiteState,fun M s x => C.decode (M.map tag) s (Sum.inl x),
    fun _ _ _ => C.card_decode _ _ _,?_⟩⟩
  intro S hS
  obtain ⟨f,hf,hfit⟩ := hS
  have hrep : Represents (blockUnion F G) (S.image tag) := by
    refine ⟨leftBlock f,Or.inl ⟨f,hf,rfl⟩,?_⟩
    intro r hr
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hr
    exact hfit s hs
  obtain ⟨M,s,hM,hsub,hDecode⟩ := C.consistent _ hrep
  obtain ⟨M',hmap,hlen,hsub'⟩ := liftRecords tag S M hsub
  exact ⟨M',s,hlen ▸ hM,hsub',fun r hr => by
    change r.2 ∈ C.decode (M'.map tag) s (Sum.inl r.1)
    rw [hmap]
    exact hDecode (tag r) (Finset.mem_image_of_mem _ hr)⟩

private theorem HasDefinedCube.blockUnion_right {F : PartialClass X Y} {G : PartialClass Z Y}
    {k n : ℕ} (h : HasDefinedCube G k n) : HasDefinedCube (blockUnion F G) k n := by
  obtain ⟨x,W,hW,hr⟩ := h
  refine ⟨x.trans ⟨Sum.inr,Sum.inr_injective⟩,W,hW,?_⟩
  intro r h
  obtain ⟨f,hf,hfit⟩ := hr r h
  exact ⟨rightBlock f,Or.inr ⟨f,hf,rfl⟩,hfit⟩

private theorem HasDefinedCube.of_blockUnion {F : PartialClass X Y} {G : PartialClass Z Y}
    {k n : ℕ} (h : HasDefinedCube (blockUnion F G) k n) (hn : 0 < n) :
    HasDefinedCube F k n ∨ HasDefinedCube G k n := by
  classical
  obtain ⟨x,W,hW,hrep⟩ := h
  let i₀ : Fin n := ⟨0,hn⟩
  cases h₀ : x i₀ with
  | inl p =>
    have hfit (r : Fin n → Y) (hr : r ∈ W) :
        ∃ f ∈ F, ∀ i, leftBlock (Z := Z) f (x i) = some (r i) := by
      obtain ⟨g,hg,hgfit⟩ := hrep r hr
      rcases hg with ⟨f,hf,rfl⟩ | ⟨f,_,rfl⟩
      · exact ⟨f,hf,hgfit⟩
      · simpa [h₀,rightBlock] using hgfit i₀
    obtain ⟨r,hr⟩ := hW.nonempty
    obtain ⟨f,_,hf⟩ := hfit r hr
    have he (i : Fin n) : ∃ p : X, x i = Sum.inl p := by
      cases hi : x i with
      | inl p => exact ⟨p,rfl⟩
      | inr q => simpa [hi,leftBlock] using hf i
    choose coord hcoord using he
    refine Or.inl ⟨⟨coord,fun i j hij => x.injective
      ((hcoord i).trans ((congrArg Sum.inl hij).trans (hcoord j).symm))⟩,W,hW,?_⟩
    intro r hr
    obtain ⟨g,hg,hgr⟩ := hfit r hr
    exact ⟨g,hg,fun i => by simpa [hcoord i,leftBlock] using hgr i⟩
  | inr q =>
    have hfit (r : Fin n → Y) (hr : r ∈ W) :
        ∃ f ∈ G, ∀ i, rightBlock (X := X) f (x i) = some (r i) := by
      obtain ⟨g,hg,hgfit⟩ := hrep r hr
      rcases hg with ⟨f,_,rfl⟩ | ⟨f,hf,rfl⟩
      · simpa [h₀,leftBlock] using hgfit i₀
      · exact ⟨f,hf,hgfit⟩
    obtain ⟨r,hr⟩ := hW.nonempty
    obtain ⟨f,_,hf⟩ := hfit r hr
    have he (i : Fin n) : ∃ q : Z, x i = Sum.inr q := by
      cases hi : x i with
      | inl p => simpa [hi,rightBlock] using hf i
      | inr q => exact ⟨q,rfl⟩
    choose coord hcoord using he
    refine Or.inr ⟨⟨coord,fun i j hij => x.injective
      ((hcoord i).trans ((congrArg Sum.inr hij).trans (hcoord j).symm))⟩,W,hW,?_⟩
    intro r hr
    obtain ⟨g,hg,hgr⟩ := hfit r hr
    exact ⟨g,hg,fun i => by simpa [hcoord i,rightBlock] using hgr i⟩

theorem PACListLearnable.blockUnion {F : PartialClass X Y} {G : PartialClass Z Y}
    {k : ℕ} (hk : 0 < k) (hF : PACListLearnable F k) (hG : PACListLearnable G k) :
    PACListLearnable (blockUnion F G) k := by
  rw [pacListLearnable_iff_definedAtMost hk] at hF hG ⊢
  obtain ⟨d,hFd⟩ := hF
  obtain ⟨e,hGe⟩ := hG
  refine ⟨max d e,fun n hn => ?_⟩
  by_cases h : n = 0
  · simp [h]
  · exact (hn.of_blockUnion (Nat.pos_of_ne_zero h)).elim
      (fun hc => (hFd _ hc).trans (le_max_left _ _))
      (fun hc => (hGe _ hc).trans (le_max_right _ _))

private def subalphabetBlock {a k : ℕ} (hk : k ≤ a) (d : Fin k) :
    PartialClass ℕ (Fin a) :=
  (fun (f : ℕ → Option (Fin k)) x => (f x).map (Fin.castLE hk)) '' finitePrefixAlphabet d

private theorem subalphabetBlock_shatters {a k : ℕ} (hk : k ≤ a) (d : Fin k) (n : ℕ) :
    CartesianShatters (subalphabetBlock hk d) k n := by
  obtain ⟨x,L,hL⟩ := finitePrefixAlphabet_shatters d n
  let emb : Fin k ↪ Fin a := ⟨Fin.castLE hk,Fin.castLE_injective _⟩
  refine ⟨x,fun i => (L i).trans emb,?_⟩
  intro w
  obtain ⟨f,hf,hfit⟩ := hL w
  exact ⟨_,⟨f,hf,rfl⟩,fun i => by simp [hfit,emb]⟩

private theorem subalphabetBlock_compressible {a k : ℕ} (hk : k ≤ a) (d : Fin k) :
    Compressible (subalphabetBlock hk d) k := by
  classical
  let label : Fin k ↪ Fin a := ⟨Fin.castLE hk,Fin.castLE_injective _⟩
  let all := Finset.univ.map label
  refine ⟨⟨0,PUnit,inferInstance,fun _ _ _ => all,fun _ _ _ => by simp [all],?_⟩⟩
  rintro S ⟨_,⟨f,_,rfl⟩,hfit⟩
  refine ⟨[],PUnit.unit,by simp,by simp,fun r hr => ?_⟩
  have he := hfit r hr
  cases hf : f r.1 with
  | none => simp [hf] at he
  | some y =>
    have hy : label y = r.2 := by simpa [hf,label] using he
    exact Finset.mem_map.mpr ⟨y,Finset.mem_univ _,hy⟩

/-- Starting from a width-one partial PAC class with compression width equal to its
finite alphabet size, adjoin a disjoint block giving any prescribed PAC width up
to that size, and then make the class total by free completion. -/
private theorem realize_pacListWidth_of_seed_with_countability {X : Type} {a k : ℕ} {F : PartialClass X (Fin a)}
    (hB : ExactCompression F a) (hK : PACListLearnable F 1) (hk : 0 < k) (hka : k ≤ a) :
    ∃ (V : Type) (G : PartialClass (X ⊕ ℕ) V), Nondegenerate G ∧
      (∀ g ∈ G, ∀ x, ∃ v, g x = some v) ∧ ExactCompression G a ∧
      pacListWidth G = (k : ℕ∞) ∧ (F.Countable → Countable V) := by
  let d : Fin k := ⟨0,hk⟩
  let R := subalphabetBlock hka d
  let G := blockUnion F R
  have hBG : ExactCompression G a := by
    refine ⟨hB.1,?_,fun v hv hc => hB.2.2 v hv (compressible_of_blockUnion hc)⟩
    simpa using compressible_full_alphabet G
  have hKG : ExactPACListWidth G k := by
    have h1 : PACListLearnable F k := by
      intro ε δ hε hδ
      obtain ⟨m,hm⟩ := hK ε δ hε hδ
      refine ⟨m,fun n hn => ?_⟩
      obtain ⟨A,hA,herr⟩ := hm n hn
      exact ⟨A,fun s x => (hA s x).trans hk,herr⟩
    have h2 : PACListLearnable R k := (subalphabetBlock_compressible hka d).pacListLearnable
    refine ⟨hk,PACListLearnable.blockUnion hk h1 h2,fun j _ hj => ?_⟩
    exact not_pacListLearnable_of_unbounded_cubes (fun n =>
      ((subalphabetBlock_shatters hka d n).hasDefinedCube hj).blockUnion_right)
  refine ⟨CompletionLabel G,freeCompletion G,?_,?_,exactCompression_freeCompletion_iff.mpr hBG,?_,?_⟩
  · obtain ⟨x,L,hL⟩ := subalphabetBlock_shatters hka d 1
    obtain ⟨f,hf,_⟩ := hL (fun _ => d)
    have hfG : rightBlock (X := X) f ∈ G := Or.inr ⟨f,hf,rfl⟩
    exact ⟨fun x => some (completeValue ⟨rightBlock f,hfG⟩ x),⟨⟨rightBlock f,hfG⟩,rfl⟩,
      Sum.inr 0,completeValue ⟨rightBlock f,hfG⟩ (Sum.inr 0),rfl⟩
  · rintro _ ⟨g,rfl⟩ x
    exact ⟨completeValue g x,rfl⟩
  · rw [pacListWidth_freeCompletion,pacListWidth_eq_of_exact hKG]

  · intro hCount
    have hR : R.Countable := (finitePrefixAlphabet_countable d).image _
    have hG : G.Countable := (hCount.image _).union (hR.image _)
    letI := hG.to_subtype
    infer_instance

theorem realize_pacListWidth_of_seed {X : Type} {a k : ℕ} {F : PartialClass X (Fin a)}
    (hB : ExactCompression F a) (hK : PACListLearnable F 1) (hk : 0 < k) (hka : k ≤ a) :
    ∃ (V : Type) (G : PartialClass (X ⊕ ℕ) V), Nondegenerate G ∧
      (∀ g ∈ G, ∀ x, ∃ v, g x = some v) ∧ ExactCompression G a ∧
      pacListWidth G = (k : ℕ∞) := by
  obtain ⟨V,G,hGn,hGt,hBG,hKG,_⟩ := realize_pacListWidth_of_seed_with_countability hB hK hk hka
  exact ⟨V,G,hGn,hGt,hBG,hKG⟩

theorem realize_pacListWidth_of_countable_seed {X : Type} {a k : ℕ} {F : PartialClass X (Fin a)}
    (hB : ExactCompression F a) (hK : PACListLearnable F 1) (hF : F.Countable)
    (hk : 0 < k) (hka : k ≤ a) :
    ∃ (V : Type) (G : PartialClass (X ⊕ ℕ) V), Countable V ∧ Nondegenerate G ∧
      (∀ g ∈ G, ∀ x, ∃ v, g x = some v) ∧ ExactCompression G a ∧ pacListWidth G = (k : ℕ∞) := by
  obtain ⟨V,G,hGn,hGt,hBG,hKG,hV⟩ := realize_pacListWidth_of_seed_with_countability hB hK hk hka
  exact ⟨V,G,hV hF,hGn,hGt,hBG,hKG⟩

/-- The independent product realizes every proposed value once the two
width-one seeds at the stated compression widths have been supplied. -/
theorem pacListWidthProduct_realizes_of_seeds {X Z : Type} {a b k l : ℕ}
    {F : PartialClass X (Fin a)} {G : PartialClass Z (Fin b)}
    (hF : ExactCompression F a) (hG : ExactCompression G b)
    (hKF : PACListLearnable F 1) (hKG : PACListLearnable G 1)
    (hk : 0 < k) (hl : 0 < l) (hka : k ≤ a) (hlb : l ≤ b) :
    ∃ (Y V : Type) (F' : PartialClass (X ⊕ ℕ) Y) (G' : PartialClass (Z ⊕ ℕ) V),
      (∀ f ∈ F', ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G', ∀ z, ∃ v, g z = some v) ∧
      ExactCompression F' a ∧ ExactCompression G' b ∧
      pacListWidth (product F' G') = ((k*l : ℕ) : ℕ∞) := by
  obtain ⟨Y,F',hFn,hFt,hBF,hkF⟩ := realize_pacListWidth_of_seed hF hKF hk hka
  obtain ⟨V,G',hGn,hGt,hBG,hlG⟩ := realize_pacListWidth_of_seed hG hKG hl hlb
  exact ⟨Y,V,F',G',hFt,hGt,hBF,hBG,by
    rw [pacListWidth_product hFn hGn,hkF,hlG,Nat.cast_mul]⟩

end LeanPapers.DirectSums.Lists
