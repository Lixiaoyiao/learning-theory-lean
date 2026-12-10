import LeanPapers.DirectSums.FiniteSubsetRamsey
import LeanPapers.DirectSums.PartiteRamsey
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Prod.Lex

/-! Ordered structural Ramsey for finite graphs with a finite edge alphabet. -/

namespace LeanPapers.DirectSums

open PartiteSeedGraph

structure OrderedSeedCopy {U V L : Type} [Preorder U] [Preorder V]
    (a : U → U → L) (b : V → V → L) where
  position : U ↪o V
  edge_eq : ∀ i j, i ≠ j → b (position i) (position j) = a i j

def OrderedSeedCopy.trans {U V W L : Type} [Preorder U] [Preorder V] [Preorder W]
    {a : U → U → L} {b : V → V → L} {c : W → W → L}
    (x : OrderedSeedCopy a b) (y : OrderedSeedCopy b c) : OrderedSeedCopy a c :=
  ⟨x.position.trans y.position,
    fun _ _ h => (y.edge_eq _ _ (x.position.injective.ne h)).trans (x.edge_eq _ _ h)⟩

private theorem choose_homogeneous_part_patterns {N k r : ℕ} {L : Type}
    (a : Fin k → Fin k → L) (G : PartiteSeedGraph (Fin N) L)
    (projections : List (Fin k ↪o Fin N)) :
    ∃ H : PartiteSeedGraph (Fin N) L,
      ∀ (c : ∀ p : Fin k ↪o Fin N, LocatedPattern H p.toEmbedding a → Fin (r+1)),
        ∃ f : Embedding G H,
          ∀ p ∈ projections, ∀ x y : LocatedPattern G p.toEmbedding a,
            c p (f.mapLocated x) = c p (f.mapLocated y) := by
  induction projections generalizing G with
  | nil => exact ⟨G,fun _ => ⟨.id G,by simp⟩⟩
  | cons p ps ih =>
    obtain ⟨H₀,hH₀⟩ := locatedPartiteRamsey (C := Fin (r+1)) a p.toEmbedding G
    obtain ⟨H,hH⟩ := ih H₀
    refine ⟨H,fun c => ?_⟩
    obtain ⟨g,hg⟩ := hH c
    obtain ⟨f,hf⟩ := hH₀ (fun x => c p (g.mapLocated x))
    refine ⟨f.trans g,fun q hq x y => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hf x y
    · exact hg q hq (f.mapLocated x) (f.mapLocated y)

private theorem lt_of_lex_part {N n : ℕ} {L : Type}
    (G : PartiteSeedGraph (Fin N) L) (e : G.V ↪ Fin n)
    {x y : G.V} (h : G.part x < G.part y) :
    toLex (G.part x,e x) < toLex (G.part y,e y) :=
  Prod.Lex.left _ _ h

/-- An ordered finite edge-colored graph has a finite Ramsey host for
each fixed induced subgraph pattern. Edge colors are checked in both directions. -/
theorem orderedEdgeRamsey {k m r : ℕ} {L : Type} (a : Fin k → Fin k → L)
    (b : Fin m → Fin m → L) (default : L) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (edge : V → V → L),
      ∀ c : OrderedSeedCopy a edge → Fin (r+1), ∃ t : OrderedSeedCopy b edge,
        ∀ x y : OrderedSeedCopy a b, c (x.trans t) = c (y.trans t) := by
  classical
  obtain ⟨N,hRam⟩ := finiteSubsetRamsey k r m
  let Copies := {T : Finset (Fin N) // T.card = m}
  letI : Fintype Copies := Fintype.ofFinite _
  let base : PartiteSeedGraph (Fin N) L :=
    ⟨Copies × Fin m,inferInstance,fun v => v.1.1.orderEmbOfFin v.1.2 v.2,
      fun x y => if x.1 = y.1 then b x.2 y.2 else default⟩
  let Proj := Fin k ↪o Fin N
  letI : Finite Proj := Finite.of_injective (fun p : Proj => (p : Fin k → Fin N))
    (fun x y h => RelEmbedding.ext (fun z => congrFun h z))
  letI : Fintype Proj := Fintype.ofFinite Proj
  let all := (Finset.univ : Finset Proj).toList
  obtain ⟨H,hH⟩ := choose_homogeneous_part_patterns (r := r) a base all
  letI := H.fintype
  let e := (Fintype.equivFin H.V).toEmbedding
  let lex (v : H.V) := toLex (H.part v,e v)
  have hlex : Function.Injective lex :=
    fun x y h => e.injective (congrArg (fun z => (ofLex z).2) h)
  letI : LinearOrder H.V := LinearOrder.lift' lex hlex
  have orderLift {x y : H.V} (h : H.part x < H.part y) : x < y := lt_of_lex_part H e h
  let asOrdered (p : Proj) (v : LocatedPattern H p.toEmbedding a) :
      OrderedSeedCopy a H.edge := by
    have hs : StrictMono v.vertex := fun i j hij =>
      orderLift (by rw [v.part_eq,v.part_eq]; exact p.strictMono hij)
    exact ⟨⟨⟨v.vertex,hs.injective⟩,fun {_ _} => hs.le_iff_le⟩,v.edge_eq⟩
  refine ⟨H.V,H.fintype,inferInstance,H.edge,fun c => ?_⟩
  let c' (p : Proj) (v : LocatedPattern H p.toEmbedding a) := c (asOrdered p v)
  obtain ⟨f,hf⟩ := hH c'
  let shade (S : Finset (Fin N)) : Fin (r+1) :=
    if h : S.card = k then
      if h' : Nonempty (LocatedPattern base (S.orderEmbOfFin h).toEmbedding a)
      then c' (S.orderEmbOfFin h) (f.mapLocated (Classical.choice h'))
      else 0
    else 0
  obtain ⟨color,T,hT,hTshade⟩ := hRam shade
  let loc (i : Fin m) : base.V := (⟨T,hT⟩,i)
  let copy (i : Fin m) : H.V := f.map (loc i)
  have hpart (i : Fin m) : H.part (copy i) = T.orderEmbOfFin hT i := f.part_eq (loc i)
  have hs : StrictMono copy := fun i j hij =>
    orderLift (by rw [hpart,hpart]; exact (T.orderEmbOfFin hT).strictMono hij)
  let t : OrderedSeedCopy b H.edge := by
    refine ⟨⟨⟨copy,hs.injective⟩,fun {_ _} => hs.le_iff_le⟩,fun i j hij => ?_⟩
    have hne : base.part (loc i) ≠ base.part (loc j) :=
      (T.orderEmbOfFin hT).injective.ne hij
    exact (f.edge_eq _ _ hne).trans (by simp [base,loc])
  refine ⟨t,fun x y => ?_⟩
  have hcolor (x : OrderedSeedCopy a b) : c (x.trans t) = color := by
    let p : Proj := x.position.trans (T.orderEmbOfFin hT)
    let S := Finset.univ.image p
    have hS : S.card = k := by simp [S,Finset.card_image_of_injective _ p.injective]
    have hST : S ⊆ T := by
      intro u hu
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact T.orderEmbOfFin_mem hT (x.position i)
    have hp : p = S.orderEmbOfFin hS :=
      Finset.orderEmbOfFin_unique' hS (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    let v : LocatedPattern base (S.orderEmbOfFin hS).toEmbedding a :=
      ⟨loc ∘ x.position,fun i => congrFun (congrArg DFunLike.coe hp) i,
        fun i j h => (by simpa [base,loc] using x.edge_eq i j h)⟩
    have hfound : Nonempty (LocatedPattern base (S.orderEmbOfFin hS).toEmbedding a) := ⟨v⟩

    have hV : c' (S.orderEmbOfFin hS) (f.mapLocated v) = shade S := by
      rw [show shade S = c' (S.orderEmbOfFin hS) (f.mapLocated (Classical.choice hfound)) by
        simp only [shade,dif_pos hS,dif_pos hfound]]
      exact hf (S.orderEmbOfFin hS) (by simp [all]) v (Classical.choice hfound)
    exact hV.trans (hTshade S hST hS)
  exact (hcolor x).trans (hcolor y).symm


/-- A shape to be made homogeneous, including the size of its source. -/
structure OrderedSeedShape (L : Type) where
  size : ℕ
  edge : Fin size → Fin size → L

private theorem orderedEdgeRamsey_fin {k m r : ℕ} {L : Type}
    (a : Fin k → Fin k → L) (b : Fin m → Fin m → L) (default : L) :
    ∃ (N : ℕ) (edge : Fin N → Fin N → L),
      ∀ c : OrderedSeedCopy a edge → Fin (r+1), ∃ t : OrderedSeedCopy b edge,
        ∀ x y : OrderedSeedCopy a b, c (x.trans t) = c (y.trans t) := by
  obtain ⟨V,hV,horder,edge,hRam⟩ := orderedEdgeRamsey (r := r) a b default
  letI := hV
  letI := horder
  let e : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  let q (i j : Fin (Fintype.card V)) := edge (e.symm i) (e.symm j)
  let f : OrderedSeedCopy edge q := ⟨e.toOrderEmbedding,fun i j _ => by simp [q]⟩
  refine ⟨_,q,fun c => ?_⟩
  obtain ⟨t,ht⟩ := hRam (fun x => c (x.trans f))
  exact ⟨t.trans f,fun x y => ht x y⟩

/-- One host works for any prescribed finite list of induced shapes. -/
theorem orderedEdgeRamsey_family {m r : ℕ} {L : Type} (target : Fin m → Fin m → L)
    (default : L) (shapes : List (OrderedSeedShape L)) :
    ∃ (N : ℕ) (host : Fin N → Fin N → L),
      ∀ color : ∀ s : OrderedSeedShape L, OrderedSeedCopy s.edge host → Fin (r+1),
        ∃ t : OrderedSeedCopy target host, ∀ s ∈ shapes,
          ∀ x y : OrderedSeedCopy s.edge target, color s (x.trans t) = color s (y.trans t) := by
  induction shapes generalizing m with
  | nil =>
    exact ⟨m,target,fun _ =>
      ⟨⟨RelEmbedding.refl _,fun _ _ _ => rfl⟩,by simp⟩⟩
  | cons s ss ih =>
    obtain ⟨n,intermediate,hi⟩ := orderedEdgeRamsey_fin (r := r) s.edge target default
    obtain ⟨N,host,hh⟩ := ih intermediate
    refine ⟨N,host,fun color => ?_⟩
    obtain ⟨e,he⟩ := hh color
    obtain ⟨f,hf⟩ := hi (fun p => color s (p.trans e))
    refine ⟨f.trans e,fun q hq x y => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hf x y
    · exact he q hq (x.trans f) (y.trans f)

end LeanPapers.DirectSums
