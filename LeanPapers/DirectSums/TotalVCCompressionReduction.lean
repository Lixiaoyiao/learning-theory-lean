import LeanPapers.DirectSums.FiniteAlphabetCartesian
import LeanPapers.DirectSums.Graph
import Mathlib.Data.Fintype.Sigma

/-! The total finite-label width-one compression question reduces to
binary finite-VC sample compression. -/

namespace LeanPapers.DirectSums.Lists

def totalPartial {X Y : Type} (F : Set (X → Y)) : PartialClass X Y :=
  (fun f x => some (f x)) '' F

def BoundedGraphDim {X Y : Type} (F : Set (X → Y)) : Prop :=
  ∃ d : ℕ, ∀ (n : ℕ) (x : Fin n → X), GraphShatters F x → n ≤ d

private theorem GraphShatters.restrictFin {X Y : Type} {F : Set (X → Y)}
    {m n : ℕ} {x : Fin m → X} (h : GraphShatters F x) (hn : n ≤ m) :
    GraphShatters F (fun i : Fin n => x (i.castLE hn)) := by
  obtain ⟨y,hy⟩ := h
  refine ⟨fun i => y (i.castLE hn),fun word => ?_⟩
  let extended (j : Fin m) := if h : j.val < n then word ⟨j.val,h⟩ else false
  obtain ⟨f,hf,hFit⟩ := hy extended
  exact ⟨f,hf,fun i => by
    have he := hFit (i.castLE hn)
    simpa only [extended,Fin.val_castLE,dif_pos i.isLt] using he⟩

private theorem graph_witness_many_traces {X Y : Type} {F : Set (X → Y)}
    {n : ℕ} {x : Fin n → X} (h : GraphShatters F x) :
    ∃ W : Finset (Fin n → Y), 2^n ≤ W.card ∧
      ∀ r ∈ W, ∃ f ∈ F, ∀ i, f (x i) = r i := by
  classical
  obtain ⟨y,hy⟩ := h
  choose f hf hF using hy
  let row (word : Fin n → Bool) (i : Fin n) := f word (x i)
  let W := Finset.univ.image row
  have hInj : Function.Injective row := by
    intro a b hab
    funext i
    have he := congrFun hab i
    change f a (x i) = f b (x i) at he
    have hh : a i = true ↔ b i = true := ⟨
      fun ha => (hF b i).mp (he.symm.trans ((hF a i).mpr ha)),
      fun hb => (hF a i).mp (he.trans ((hF b i).mpr hb))⟩
    cases ha : a i <;> cases hb : b i <;> simp_all
  refine ⟨W,?_,?_⟩
  · rw [show W.card = (Finset.univ : Finset (Fin n → Bool)).card from
      Finset.card_image_of_injective _ hInj,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  · intro u hu
    obtain ⟨word,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨f word,hf word,fun _ => rfl⟩

/-- Total concepts with finite labels and PAC width one have finite
graph dimension. -/
theorem PACListLearnable.boundedGraphDim {X Y : Type} [Fintype Y] {F : Set (X → Y)}
    (h : PACListLearnable (totalPartial F) 1) : BoundedGraphDim F := by
  obtain ⟨c,d,hd⟩ := h.finiteTraceGrowth
  unfold BoundedGraphDim
  by_contra! hNo
  have hWitness (n : ℕ) : ∃ x : Fin n → X, GraphShatters F x := by
    obtain ⟨m,x,hx,hm⟩ := hNo n
    exact ⟨_,GraphShatters.restrictFin hx hm.le⟩
  apply no_polynomial_ratio (a := 2) (k := 1) (c := c) (d := d) (by decide)
  intro n
  obtain ⟨x,hx⟩ := hWitness n
  obtain ⟨W,hW,hrep⟩ := graph_witness_many_traces hx
  have hbound := hd n ⟨x,hx.injective⟩ W (fun u hu => by
    obtain ⟨f,hf,hfit⟩ := hrep u hu
    exact ⟨_,⟨f,hf,rfl⟩,fun i => congrArg some (hfit i)⟩)
  simpa only [one_pow,mul_one] using hW.trans hbound

theorem graph_of_two_cartesian {X Y : Type} {F : Set (X → Y)} {n : ℕ}
    (h : CartesianShatters (totalPartial F) 2 n) :
    ∃ x : Fin n → X, GraphShatters F x := by
  obtain ⟨x,L,hFit⟩ := h
  refine ⟨x,fun i => L i 0,fun b => ?_⟩
  let w (i : Fin n) : Fin 2 := if b i then 0 else 1
  obtain ⟨_,⟨f,hf,rfl⟩,hF⟩ := hFit w
  refine ⟨f,hf,fun i => ?_⟩
  have he := Option.some.inj (hF i)
  cases hb : b i
  · rw [he]
    have hne : L i (1 : Fin 2) ≠ L i 0 := (L i).injective.ne (by decide)
    simp [w,hb,hne]
  · simp [he,w,hb]

/-- In the matched discrete model, finite graph dimension also
implies width-one PAC learning for a total finite-label class. -/
theorem BoundedGraphDim.pacListLearnable_one {X Y : Type} [Fintype Y] {F : Set (X → Y)}
    (h : BoundedGraphDim F) : PACListLearnable (totalPartial F) 1 := by
  obtain ⟨d,hd⟩ := h
  apply (pacListLearnable_iff_definedAtMost Nat.one_pos).mpr
  by_contra! hBad
  have hC : ∀ m, HasDefinedCube (totalPartial F) (2-1) m :=
    unbounded_definedCubes_of_not_finite (fun ⟨d,hd⟩ => hBad d hd)
  have hCart := cartesianShatters_of_unbounded_finite_alphabet_cubes (by decide : 2 ≤ 2) hC (d+1)
  obtain ⟨x,hx⟩ := graph_of_two_cartesian hCart
  exact (Nat.not_succ_le_self _) (hd _ x hx)

noncomputable def successClass {X Y : Type} (F : Set (X → Y)) :
    Set ((X × Y) → Bool) := by
  classical
  exact (fun f r => decide (f r.1 = r.2)) '' F

theorem successClass_bounded {X Y : Type} {F : Set (X → Y)}
    (hF : BoundedGraphDim F) : BoundedGraphDim (successClass F) := by
  classical
  obtain ⟨d,hd⟩ := hF
  refine ⟨d,fun n x hx => hd n (fun i => (x i).1) ?_⟩
  obtain ⟨y,hy⟩ := hx
  refine ⟨fun i => (x i).2,fun word => ?_⟩
  let pattern (i : Fin n) := decide (word i = y i)
  obtain ⟨_,⟨f,hf,rfl⟩,hFit⟩ := hy pattern
  refine ⟨f,hf,fun i => ?_⟩
  have he := hFit i
  cases e₁ : word i <;> cases e₂ : y i <;> simp [pattern,e₁,e₂] at he ⊢
  · exact he
  · exact he
  · exact he
  · exact he


private abbrev LabelCodes (Y : Type) (d : ℕ) :=
  Σ n : Fin (d+1), Fin n.val → Y

private noncomputable def tagRecord {X Y : Type} (r : (X × Y) × Y) : (X × Y) × Bool := by
  classical
  exact ((r.1.1,r.2),decide (r.2 = r.1.2))

private noncomputable def liftSuccessDecoder {X Y : Type} [Fintype Y] {F : Set (X → Y)}
    (C : Scheme (totalPartial (successClass F)) 1)
    (M : List (X × Y)) (state : C.State × LabelCodes Y C.budget) (x : X) : Finset Y := by
  classical
  exact if hLen : M.length = state.2.1.val then
    let binary := List.ofFn (fun i => tagRecord (M.get (i.cast hLen.symm),state.2.2 i))
    let positives := Finset.univ.filter (fun y => true ∈ C.decode binary state.1 (x,y))
    if h : positives.Nonempty then {Classical.choose h} else ∅
  else ∅

/-- Recoding finite labels as binary success indicators preserves
width-one compression in the reverse direction. The synthetic
binary sample includes every possible label at each observed input;
only the indicated label is given a positive bit. -/
theorem compressible_of_successClass {X Y : Type} [Fintype Y] {F : Set (X → Y)}
    (h : Compressible (totalPartial (successClass F)) 1) :
    Compressible (totalPartial F) 1 := by
  classical
  obtain ⟨C⟩ := h
  letI := C.finiteState
  letI : Fintype C.State := Fintype.ofFinite _
  let stateType := C.State × LabelCodes Y C.budget
  letI : Fintype (LabelCodes Y C.budget) := inferInstanceAs (Fintype (Σ n : Fin (C.budget+1), Fin n.val → Y))
  refine ⟨⟨C.budget,stateType,inferInstance,liftSuccessDecoder C,?_ ,?_⟩⟩
  · intro M state x
    unfold liftSuccessDecoder
    split
    · dsimp only
      split <;> simp
    · simp
  · intro S hS
    obtain ⟨_,⟨f,hf,rfl⟩,hFit⟩ := hS
    let grid := S ×ˢ (Finset.univ : Finset Y)
    have hGrid : Represents (totalPartial (successClass F)) (grid.image tagRecord) := by
      refine ⟨fun r => some (decide (f r.1 = r.2)),⟨_,⟨f,hf,rfl⟩,rfl⟩,fun r hr => ?_⟩
      obtain ⟨⟨t,y⟩,ht,rfl⟩ := Finset.mem_image.mp hr
      have he := Option.some.inj (hFit t (Finset.mem_product.mp ht).1)
      simp [tagRecord,he,eq_comm]
    obtain ⟨M,s,hLen,hSubset,hCons⟩ := C.consistent _ hGrid
    obtain ⟨J,hMap,hJLen,hRows⟩ := liftRecords tagRecord grid M hSubset
    let L := J.map Prod.fst
    let n : Fin (C.budget+1) := ⟨J.length,by omega⟩
    let state : stateType := (s,⟨n,fun i => (J.get i).2⟩)
    have hJL : L.length = n.val := List.length_map Prod.fst
    have hRebuild : List.ofFn (fun i : Fin J.length =>
        tagRecord (L.get (i.cast hJL.symm),(J.get i).2)) = M := by
      have hFun : (fun i : Fin J.length =>
          tagRecord (L.get (i.cast hJL.symm),(J.get i).2)) = tagRecord ∘ J.get := by
        funext i
        have hGet : L.get (i.cast hJL.symm) = (J.get i).1 := by
          simp only [L,List.get_eq_getElem,Fin.val_cast,List.getElem_map]
        rw [hGet]
        rfl
      rw [hFun,← List.map_ofFn,List.ofFn_get,hMap]
    refine ⟨L,state,by simpa only [L,List.length_map,hJLen] using hLen,?_,fun r hr => ?_⟩
    · intro r hr
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
      exact (Finset.mem_product.mp (hRows t ht)).1
    · have hTrace (y : Y) : decide (y = r.2) ∈ C.decode M s (r.1,y) :=
        hCons _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hr,Finset.mem_univ _⟩) :
          tagRecord (r,y) ∈ Finset.image tagRecord grid)
      have hTrue : true ∈ C.decode M s (r.1,r.2) := by simpa using hTrace r.2
      have hUnique (y : Y) (hy : true ∈ C.decode M s (r.1,y)) : y = r.2 := by
        by_contra he
        have hFalse : false ∈ C.decode M s (r.1,y) := by simpa [he] using hTrace y
        exact (by decide : true ≠ false)
          ((Finset.card_le_one.mp (C.card_decode _ _ _)) _ hy _ hFalse)
      let P := Finset.univ.filter (fun y : Y => true ∈ C.decode M s (r.1,y))
      have hp : P.Nonempty := ⟨r.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hTrue⟩⟩
      change r.2 ∈ liftSuccessDecoder C L state r.1
      unfold liftSuccessDecoder
      rw [dif_pos hJL,hRebuild,dif_pos hp]
      exact Finset.mem_singleton.mpr ((hUnique _ (Finset.mem_filter.mp (Classical.choose_spec hp)).2).symm)

/-- The remaining implication from width-one PAC learning for total
finite-label classes to width-one compression is equivalent to the
classical binary finite-VC sample-compression theorem. -/
theorem total_width_one_compression_iff_binary_finiteVC :
    (∀ (X Y : Type) [Fintype Y] (F : Set (X → Y)),
      PACListLearnable (totalPartial F) 1 → Compressible (totalPartial F) 1) ↔
    (∀ (X : Type) (F : Set (X → Bool)),
      BoundedGraphDim F → Compressible (totalPartial F) 1) := by
  constructor
  · intro h X F hD
    exact h X Bool F hD.pacListLearnable_one
  · intro h X Y _ F hK
    exact compressible_of_successClass (h (X × Y) (successClass F) (successClass_bounded hK.boundedGraphDim))

end LeanPapers.DirectSums.Lists
