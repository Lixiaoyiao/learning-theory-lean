import LeanPapers.DirectSums.SeedTemplates
import LeanPapers.DirectSums.SeedCubeBound

/-! A width-one PAC seed with any prescribed finite compression width. -/

namespace LeanPapers.DirectSums.Lists

open DS

private structure PACSeedBlock (a d : ℕ) where
  N : ℕ
  host : Fin N → Fin N → Fin a
  concepts : PartialClass (Fin N) (Fin a)
  short : ∀ n, 0 < n → n ≤ d → ∀ (x : Fin n → Fin N) (r : Fin n → Fin a),
    (∃ f ∈ concepts, ∀ i, f (x i) = some (r i)) →
    ∃ q, ∀ i, OrderedSeedTemplate.prediction host (x q,r q) (x i) = r i
  hard : ∀ decoder : List (Fin N × Fin a) → Fin (d+1) → Fin N → Finset (Fin a),
    (∀ M s x, (decoder M s x).card < a) →
    ∃ S : Finset (Fin N × Fin a), Represents concepts S ∧
      ∀ M : List (Fin N × Fin a), ∀ s, M.length ≤ d → (∀ r ∈ M, r ∈ S) →
        ∃ r ∈ S, r.2 ∉ decoder M s r.1

private theorem exists_pacSeedBlock {a : ℕ} (ha : 0 < a) (d : ℕ) :
    Nonempty (PACSeedBlock a d) := by
  classical
  obtain ⟨W,hW,_,out,hloop,hclosed,hcommon⟩ := exists_finite_largeGirth_commonOutNeighbor (max d 2) d
  letI := hW
  letI : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  let L := W ×ₗ Fin a
  let e : Fin (Fintype.card L) ≃o L := Fintype.orderIsoFinOfCardEq L rfl
  let repr : Fin (Fintype.card L) ≃ W × Fin a := e.toEquiv.trans (show L ≃ W × Fin a from Equiv.refl _)
  have hOrder (i j u v : Fin (Fintype.card L)) (hne : (repr i).1 ≠ (repr j).1)
      (hu : (repr u).1 = (repr i).1) (hv : (repr v).1 = (repr j).1) : u < v ↔ i < j := by
    have hRed (x y : Fin (Fintype.card L)) (hxy : (repr x).1 ≠ (repr y).1) :
        x < y ↔ (repr x).1 < (repr y).1 := by
      rw [← e.lt_iff_lt]
      change toLex (repr x) < toLex (repr y) ↔ _
      rw [Prod.Lex.toLex_lt_toLex]
      simp [hxy]
    rw [hRed u v (by simpa only [hu,hv] using hne),hu,hv,hRed i j hne]
  let J : OrderedSeedTemplate a := ⟨_,W,repr,out,⟨0,ha⟩,hOrder⟩
  have hAnti (x y : W) (hxy : out x y) : ¬out y x :=
    fun hyx => hclosed 2 (by decide) (le_max_right _ _) x (.cons hxy (.cons hyx (.nil x)))
  obtain ⟨N,host,hh⟩ := J.exists_stage_rejects_bounded_decoder hloop hAnti hcommon
  exact ⟨⟨N,host,J.stageClass host,fun n hn hnd x r hfit =>
    J.short_prediction x r hn (hnd.trans (le_max_left _ _)) hclosed hfit,hh⟩⟩

private abbrev SeedInput {a : ℕ} (B : ∀ d, PACSeedBlock a d) :=
  Σ d : ℕ, Fin (B d).N

private def stageLift {a : ℕ} (B : ∀ d, PACSeedBlock a d) (d : ℕ)
    (f : Fin (B d).N → Option (Fin a)) (x : SeedInput B) : Option (Fin a) :=
  if h : x.1 = d then f (x.2.cast (congrArg (fun j => (B j).N) h)) else none

private theorem stageLift_same {a : ℕ} {B : ∀ d, PACSeedBlock a d} {d : ℕ}
    (f : Fin (B d).N → Option (Fin a)) (x : Fin (B d).N) :
    stageLift B d f ⟨d,x⟩ = f x := by
  unfold stageLift
  rw [dif_pos rfl,Fin.cast_eq_self]

private theorem stageLift_defined {a : ℕ} {B : ∀ d, PACSeedBlock a d} {d : ℕ}
    {f : Fin (B d).N → Option (Fin a)} {x : SeedInput B} {y : Fin a}
    (h : stageLift B d f x = some y) : x.1 = d := by
  by_contra hx
  simp [stageLift,hx] at h

private def globalSeed {a : ℕ} (B : ∀ d, PACSeedBlock a d) :
    PartialClass (SeedInput B) (Fin a) :=
  {g | ∃ d, ∃ f ∈ (B d).concepts, g = stageLift B d f}

private theorem cube_on_a_stage {a n : ℕ} {B : ∀ d, PACSeedBlock a d}
    (hn : 0 < n) (h : HasDefinedCube (globalSeed B) 1 n) :
    ∃ d, HasDefinedCube (B d).concepts 1 n := by
  obtain ⟨x,W,hW,hrep⟩ := h
  obtain ⟨r,hr⟩ := hW.nonempty
  obtain ⟨_,⟨d,f,hf,rfl⟩,hfit⟩ := hrep r hr
  have hstage (i : Fin n) : (x i).1 = d := stageLift_defined (hfit i)
  let loc (i : Fin n) := (x i).2.cast (congrArg (fun j => (B j).N) (hstage i))
  have rebuild (p : SeedInput B) (he : p.1 = d) :
      (⟨d,p.2.cast (congrArg (fun j => (B j).N) he)⟩ : SeedInput B) = p := by
    rcases p with ⟨j,v⟩
    dsimp at he
    subst j
    rfl
  have hloc (i : Fin n) : (⟨d,loc i⟩ : SeedInput B) = x i := rebuild (x i) (hstage i)
  have hinj : Function.Injective loc := by
    intro i j h
    exact x.injective ((hloc i).symm.trans
      ((congrArg (fun u : Fin (B d).N => (⟨d,u⟩ : SeedInput B)) h).trans (hloc j)))
  refine ⟨d,⟨loc,hinj⟩,W,hW,fun w hw => ?_⟩
  obtain ⟨_,⟨b,g,hg,rfl⟩,hword⟩ := hrep w hw
  let zero : Fin n := ⟨0,hn⟩
  have hb := (stageLift_defined (hword zero)).symm.trans (hstage zero)
  subst b
  refine ⟨g,hg,fun i => ?_⟩
  have hi := hword i
  rw [← hloc i,stageLift_same] at hi
  exact hi

private theorem globalSeed_pac {a : ℕ} (B : ∀ d, PACSeedBlock a d) :
    PACListLearnable (globalSeed B) 1 := by
  obtain ⟨n,hn,hcount⟩ := exists_one_record_cube_threshold a
  let M := max n ((Finset.range n).sup (fun d => (B d).N))
  apply (pacListLearnable_iff_definedAtMost Nat.one_pos).mpr
  refine ⟨M,fun m hm => ?_⟩
  by_cases hpos : 0 < m
  · obtain ⟨d,hd⟩ := cube_on_a_stage hpos hm
    by_cases hnd : n ≤ d
    · have hNot := one_record_rules_out_cube (F := (B d).concepts)
        (OrderedSeedTemplate.prediction (B d).host) hcount
        (fun x w hp => (B d).short n hn hnd x w hp)
      by_contra! hbig
      exact hNot (hd.lowerLength ((le_max_left _ _).trans hbig.le))
    · obtain ⟨pts,_,_,_⟩ := hd
      have hdcard : m ≤ (B d).N := by simpa using Fintype.card_le_of_injective pts pts.injective
      exact hdcard.trans ((Finset.le_sup (f := fun j => (B j).N)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))
  · exact (show m = 0 by omega) ▸ Nat.zero_le M

private theorem globalSeed_exact {a : ℕ} (ha : 0 < a) (B : ∀ d, PACSeedBlock a d) :
    ExactCompression (globalSeed B) a := by
  classical
  refine ⟨ha,by simpa using compressible_full_alphabet (globalSeed B),?_⟩
  rintro w _ ⟨C⟩
  by_contra! hwa
  letI := C.finiteState
  letI := Fintype.ofFinite C.State
  let d := max C.budget (Fintype.card C.State)
  let embedState := Fintype.equivFin C.State
  let tag (r : Fin (B d).N × Fin a) : SeedInput B × Fin a := (⟨d,r.1⟩,r.2)
  let decoder (L : List (Fin (B d).N × Fin a)) (s : Fin (d+1)) (x : Fin (B d).N) :
      Finset (Fin a) :=
    if hs : s.val < Fintype.card C.State then
      C.decode (L.map tag) (embedState.symm ⟨s.val,hs⟩) ⟨d,x⟩
    else ∅
  have hwidth (L s x) : (decoder L s x).card < a := by
    unfold decoder
    split
    · exact (C.card_decode _ _ _).trans_lt hwa
    · simpa using ha
  obtain ⟨S,hS,hbad⟩ := (B d).hard decoder hwidth
  have hRep : Represents (globalSeed B) (S.image tag) := by
    obtain ⟨f,hf,hfit⟩ := hS
    refine ⟨stageLift B d f,⟨d,f,hf,rfl⟩,fun r hr => ?_⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    exact (stageLift_same f u.1).trans (hfit u hu)
  obtain ⟨M,s,hM,hsub,hfit⟩ := C.consistent _ hRep
  obtain ⟨L,hmap,hlen,hmem⟩ := liftRecords tag S M hsub
  have hs : Fintype.card C.State ≤ d+1 := (le_max_right _ _).trans (Nat.le_succ d)
  let state := (embedState s).castLE hs
  obtain ⟨r,hr,hnot⟩ := hbad L state
    (hlen.trans_le (hM.trans (le_max_left _ _))) hmem
  apply hnot
  have hstate : state.val < Fintype.card C.State := (embedState s).isLt
  unfold decoder
  rw [dif_pos hstate,hmap]
  change (tag r).2 ∈ C.decode M (embedState.symm (embedState s)) (tag r).1
  rw [Equiv.symm_apply_apply]
  exact hfit _ (Finset.mem_image_of_mem _ hr)

/-- The width-one seed required for realizing the entire PAC spectrum. -/
theorem exists_pacList_one_compression_seed (a : ℕ) (ha : 0 < a) :
    ∃ (X : Type) (F : PartialClass X (Fin a)), ExactCompression F a ∧ PACListLearnable F 1 := by
  classical
  let B (d : ℕ) := Classical.choice (exists_pacSeedBlock ha d)
  exact ⟨SeedInput B,globalSeed B,globalSeed_exact ha B,globalSeed_pac B⟩

/-- Every allowable factorization of the product PAC width is attained
by total classes at the prescribed finite compression widths. -/
theorem pacListWidthProduct_realizes_spectrum {a b k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hka : k ≤ a) (hlb : l ≤ b) :
    ∃ (X Z Y V : Type) (F : PartialClass X Y) (G : PartialClass Z V),
      (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G, ∀ z, ∃ v, g z = some v) ∧
      ExactCompression F a ∧ ExactCompression G b ∧
      pacListWidth (product F G) = ((k*l : ℕ) : ℕ∞) := by
  obtain ⟨X,F,hBF,hKF⟩ := exists_pacList_one_compression_seed a (hk.trans_le hka)
  obtain ⟨Z,G,hBG,hKG⟩ := exists_pacList_one_compression_seed b (hl.trans_le hlb)
  obtain ⟨Y,V,F',G',hFt,hGt,hF,hG,hP⟩ :=
    pacListWidthProduct_realizes_of_seeds hBF hBG hKF hKG hk hl hka hlb
  exact ⟨X ⊕ ℕ,Z ⊕ ℕ,Y,V,F',G',hFt,hGt,hF,hG,hP⟩


theorem exists_countable_pacList_one_compression_seed (a : ℕ) (ha : 0 < a) :
    ∃ (X : Type) (F : PartialClass X (Fin a)), Countable X ∧ F.Countable ∧
      ExactCompression F a ∧ PACListLearnable F 1 := by
  classical
  let B (d : ℕ) := Classical.choice (exists_pacSeedBlock ha d)
  refine ⟨SeedInput B,globalSeed B,inferInstance,?_,globalSeed_exact ha B,globalSeed_pac B⟩
  have hF : globalSeed B = ⋃ d, stageLift B d '' (B d).concepts := by
    ext g
    simp [globalSeed, eq_comm]
  rw [hF]
  exact Set.countable_iUnion (fun d => (Set.to_countable (B d).concepts).image _)

/-- The exact product PAC width spectrum, already attained on countable
discrete domains and label spaces by total nondegenerate classes. -/
theorem pacListWidthProduct_spectrum_iff {a b : ℕ} {q : ℕ∞} :
    (∃ (X Z Y V : Type) (F : PartialClass X Y) (G : PartialClass Z V),
      Countable X ∧ Countable Z ∧ Countable Y ∧ Countable V ∧
      Nondegenerate F ∧ Nondegenerate G ∧
      (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G, ∀ z, ∃ v, g z = some v) ∧
      ExactCompression F a ∧ ExactCompression G b ∧ pacListWidth (product F G) = q) ↔
    ∃ k l : ℕ, 1 ≤ k ∧ k ≤ a ∧ 1 ≤ l ∧ l ≤ b ∧ q = ((k*l : ℕ) : ℕ∞) := by
  constructor
  · rintro ⟨_,_,_,_,F,G,_,_,_,_,hFn,hGn,_,_,hF,hG,he⟩
    rw [← he]
    exact pacListWidth_product_mem_spectrum hF hG hFn hGn
  · rintro ⟨k,l,hk,hka,hl,hlb,rfl⟩
    obtain ⟨X,P,hX,hP,hBP,hKP⟩ := exists_countable_pacList_one_compression_seed a (hk.trans hka)
    obtain ⟨Z,Q,hZ,hQ,hBQ,hKQ⟩ := exists_countable_pacList_one_compression_seed b (hl.trans hlb)
    obtain ⟨Y,F,hY,hFn,hFt,hBF,hKF⟩ := realize_pacListWidth_of_countable_seed hBP hKP hP hk hka
    obtain ⟨V,G,hV,hGn,hGt,hBG,hKG⟩ := realize_pacListWidth_of_countable_seed hBQ hKQ hQ hl hlb
    letI := hX
    letI := hZ
    refine ⟨X ⊕ ℕ,Z ⊕ ℕ,Y,V,F,G,inferInstance,inferInstance,hY,hV,hFn,hGn,
      hFt,hGt,hBF,hBG,?_⟩
    rw [pacListWidth_product hFn hGn,hKF,hKG,Nat.cast_mul]

end LeanPapers.DirectSums.Lists
