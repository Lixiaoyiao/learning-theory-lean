import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

/-! The partite lemma for finite edge-colored structures, using Hales–Jewett. -/

namespace LeanPapers.DirectSums

structure PartiteSeedGraph (A L : Type) where
  V : Type
  fintype : Fintype V
  part : V → A
  edge : V → V → L

namespace PartiteSeedGraph

variable {A L : Type}

structure Embedding (G H : PartiteSeedGraph A L) where
  map : G.V ↪ H.V
  part_eq : ∀ v, H.part (map v) = G.part v
  edge_eq : ∀ v w, G.part v ≠ G.part w → H.edge (map v) (map w) = G.edge v w

private noncomputable def combineEdge {D : Type} (e : L) (w : D → L) : L := by
  classical
  exact if h : ∃ d, w d ≠ e then w (Classical.choose h) else e

private theorem combineEdge_eq {D : Type} (e b : L) (w : D → L)
    (hEither : ∀ d, w d = e ∨ w d = b) (hSome : ∃ d, w d = b) :
    combineEdge e w = b := by
  classical
  by_cases he : b = e
  · subst b
    have hnone : ¬∃ d, w d ≠ e := fun ⟨d,hd⟩ => hd ((hEither d).elim id id)
    simp [combineEdge,hnone]
  · have h : ∃ d, w d ≠ e := by
      obtain ⟨d,hd⟩ := hSome
      exact ⟨d,hd ▸ he⟩
    unfold combineEdge
    rw [dif_pos h]
    exact (hEither (Classical.choose h)).resolve_left (Classical.choose_spec h)

variable {P : Type}

structure LocatedPattern (G : PartiteSeedGraph P L) (p : A ↪ P) (a : A → A → L) where
  vertex : A → G.V
  part_eq : ∀ i, G.part (vertex i) = p i
  edge_eq : ∀ i j, i ≠ j → G.edge (vertex i) (vertex j) = a i j

def Embedding.mapLocated {G H : PartiteSeedGraph P L} {p : A ↪ P} {a : A → A → L}
    (f : Embedding G H) (g : LocatedPattern G p a) : LocatedPattern H p a :=
  ⟨f.map ∘ g.vertex,fun i => (f.part_eq _).trans (g.part_eq i),
    fun i j hij => (f.edge_eq _ _ (by simpa only [g.part_eq] using (p.injective.ne hij))).trans
      (g.edge_eq i j hij)⟩

theorem LocatedPattern.vertex_injective {G : PartiteSeedGraph P L} {p : A ↪ P} {a : A → A → L} :
    Function.Injective (LocatedPattern.vertex : LocatedPattern G p a → A → G.V) := by
  intro x y h
  cases x
  cases y
  cases h
  rfl

def Embedding.id (G : PartiteSeedGraph P L) : Embedding G G :=
  ⟨Function.Embedding.refl _,fun _ => rfl,fun _ _ _ => rfl⟩

def Embedding.trans {G H J : PartiteSeedGraph P L} (f : Embedding G H) (g : Embedding H J) :
    Embedding G J :=
  ⟨f.map.trans g.map,fun x => (g.part_eq _).trans (f.part_eq _),
    fun x y h => (g.edge_eq _ _ (by simpa only [f.part_eq] using h)).trans (f.edge_eq _ _ h)⟩

/-- The Hales–Jewett blow-up made on selected parts of a graph lifts to
an embedding of every part of the graph. For edges involving outside
parts, a tagged variable coordinate gives the old edge explicitly. -/
theorem locatedPartiteRamsey [Fintype P] [Fintype A] {C : Type} [Finite C] [Nonempty C]
    (a : A → A → L) (p : A ↪ P) (G : PartiteSeedGraph P L) :
    ∃ H : PartiteSeedGraph P L, ∀ c : LocatedPattern H p a → C,
      ∃ f : Embedding G H, ∀ x y : LocatedPattern G p a,
        c (f.mapLocated x) = c (f.mapLocated y) := by
  classical
  letI := G.fintype
  let Alphabet := LocatedPattern G p a
  letI : Finite Alphabet := Finite.of_injective LocatedPattern.vertex LocatedPattern.vertex_injective
  obtain ⟨D,hD,hLine⟩ := Combinatorics.Line.exists_mono_in_high_dimension Alphabet C
  letI := hD
  obtain ⟨baseLine,_,_⟩ := hLine (fun _ => Classical.arbitrary C)
  obtain ⟨defaultD,_⟩ := baseLine.proper
  let Vtx := Σ b : P, (D → {v : G.V // G.part v = b}) × D
  let labelAt (u v : Vtx) (d : D) := G.edge ((u.2.1 d).val) ((v.2.1 d).val)
  let inside (b : P) := ∃ i, p i = b
  let edge (u v : Vtx) : L :=
    if hu : inside u.1 then
      if hv : inside v.1 then
        combineEdge (a (Classical.choose hu) (Classical.choose hv)) (labelAt u v)
      else labelAt u v v.2.2
    else labelAt u v u.2.2
  let H : PartiteSeedGraph P L := ⟨Vtx,inferInstance,Sigma.fst,edge⟩
  have hin (i : A) : inside (p i) := ⟨i,rfl⟩
  have chooseIn (i : A) : Classical.choose (hin i) = i :=
    p.injective (Classical.choose_spec (hin i))
  let encode (w : D → Alphabet) : LocatedPattern H p a := by
    let v (i : A) : Vtx := ⟨p i,⟨fun d => ⟨(w d).vertex i,(w d).part_eq i⟩,defaultD⟩⟩
    refine ⟨v,fun _ => rfl,fun i j hij => ?_⟩
    change edge (v i) (v j) = _
    have hevery (d : D) : G.edge ((w d).vertex i) ((w d).vertex j) = a i j :=
      (w d).edge_eq i j hij
    unfold edge
    rw [dif_pos (hin i),dif_pos (hin j),chooseIn i,chooseIn j]
    exact combineEdge_eq _ _ _ (fun d => Or.inl (hevery d)) ⟨defaultD,hevery _⟩
  refine ⟨H,fun c => ?_⟩
  obtain ⟨line,k,hk⟩ := hLine (c ∘ encode)
  obtain ⟨d₀,hd₀⟩ := line.proper
  let lift (v : G.V) (d : D) : {w : G.V // G.part w = G.part v} :=
    (line.idxFun d).elim ⟨v,rfl⟩ (fun g =>
      if h : inside (G.part v) then
        ⟨g.vertex (Classical.choose h),(g.part_eq _).trans (Classical.choose_spec h)⟩
      else ⟨v,rfl⟩)
  have hlift (v : G.V) : (lift v d₀).val = v := by simp [lift,hd₀]
  let f₀ (v : G.V) : Vtx := ⟨G.part v,⟨lift v,if inside (G.part v) then defaultD else d₀⟩⟩
  have hmap : Function.Injective f₀ := by
    let project (u : Vtx) := (u.2.1 d₀).val
    intro v w h
    simpa only [project,f₀,hlift] using congrArg project h
  let f : Embedding G H := by
    refine ⟨⟨f₀,hmap⟩,fun _ => rfl,fun v w hp => ?_⟩
    change edge (f₀ v) (f₀ w) = G.edge v w
    by_cases hv : inside (G.part v)
    · by_cases hw : inside (G.part w)
      · unfold edge
        rw [dif_pos hv,dif_pos hw]
        apply combineEdge_eq
        · intro d
          change G.edge (lift v d).val (lift w d).val =
            a (Classical.choose hv) (Classical.choose hw) ∨
            G.edge (lift v d).val (lift w d).val = G.edge v w
          cases hd : line.idxFun d with
          | none => exact Or.inr (by simp [lift,hd])
          | some g =>
            left
            have hne : Classical.choose hv ≠ Classical.choose hw :=
              fun h => hp ((Classical.choose_spec hv).symm.trans
                ((congrArg p h).trans (Classical.choose_spec hw)))
            simpa only [lift,hd,Option.elim_some,dif_pos hv,dif_pos hw] using g.edge_eq _ _ hne
        · exact ⟨d₀,by simp only [labelAt,f₀,hlift]⟩
      · unfold edge
        rw [dif_pos hv,dif_neg hw]
        simp only [labelAt,f₀,if_neg hw,hlift]
    · unfold edge
      rw [dif_neg hv]
      simp only [labelAt,f₀,if_neg hv,hlift]
  have hpattern (x : Alphabet) : f.mapLocated x = encode (line x) := by
    apply LocatedPattern.vertex_injective
    funext i
    change f₀ (x.vertex i) = (encode (line x)).vertex i
    let v := x.vertex i
    have hv : G.part v = p i := x.part_eq i
    have hLift (v : G.V) (x : Alphabet) (i : A) (hvi : G.part v = p i) (hv : v = x.vertex i) :
        f₀ v = (encode (line x)).vertex i := by
      unfold f₀
      apply Sigma.ext hvi
      have hInside : inside (G.part v) := ⟨i,hvi.symm⟩
      have chooseV : Classical.choose hInside = i :=
        p.injective ((Classical.choose_spec hInside).trans hvi)
      have hs (d : D) : (lift v d).val = (line x d).vertex i := by
        cases hd : line.idxFun d with
        | none => simpa only [lift,hd,Option.elim_none,Combinatorics.Line.apply_def,
            Option.getD_none] using hv
        | some g => simp only [lift,hd,Option.elim_some,Combinatorics.Line.apply_def,
            Option.getD_some,dif_pos hInside,chooseV]
      have pairs (s t : P) (U : D → {v : G.V // G.part v = s})
          (V : D → {v : G.V // G.part v = t}) (e : s = t)
          (htup : ∀ d, (U d).val = (V d).val)
          (b₁ b₂ : D) (hb : b₁ = b₂) : HEq (U,b₁) (V,b₂) := by
        subst t b₂
        have hu : U = V := funext (fun d => Subtype.ext (htup d))
        rw [hu]
      exact pairs _ _ _ _ hvi hs _ _ (if_pos hInside)
    exact hLift _ x i hv rfl
  exact ⟨f,fun x y => by rw [hpattern,hpattern]; exact (hk x).trans (hk y).symm⟩

end PartiteSeedGraph

end LeanPapers.DirectSums
