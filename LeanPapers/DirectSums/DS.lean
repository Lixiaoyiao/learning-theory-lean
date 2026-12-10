import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases

/-!
# Daniely–Shalev-Shwartz dimension of products

The rank parameter counts the number of alternatives to the current row. A
rank-`q` witness has at least `q + 1` rows in each deletion fiber. We use
witness predicates so that the statements also apply to infinite classes.
-/

namespace LeanPapers.DirectSums

universe u v w z

namespace DS

variable {X : Type u} {Y : Type v} {Z : Type w} {L : Type z}

/-- Independent Cartesian product of two total classes. -/
def product (F : Set (X → Y)) (G : Set (Z → L)) : Set ((X × Z) → (Y × L)) :=
  {h | ∃ f ∈ F, ∃ g ∈ G, h = fun x => (f x.1, g x.2)}

/-- The deletion fiber through `a` in direction `i`. -/
def SameOff {I : Type*} {V : Type*} (i : I) (a b : I → V) : Prop :=
  ∀ j, j ≠ i → a j = b j

theorem eq_of_sameOff_of_eq {I : Type*} {V : Type*} {i : I} {a b : I → V}
    (h : SameOff i a b) (hi : a i = b i) : a = b := by
  classical
  funext j
  by_cases hj : j = i
  · simpa [hj] using hi
  · exact h j hj

/-- A finite pseudocube. Fiber cardinality is encoded by an injection. -/
structure Cube {I : Type*} {V : Type*} (q : ℕ) (rows : Finset (I → V)) : Prop where
  nonempty : rows.Nonempty
  fiber : ∀ a ∈ rows, ∀ i : I, ∃ e : Fin (q + 1) → (I → V),
    Function.Injective e ∧ ∀ t, e t ∈ rows ∧ SameOff i (e t) a

/-- A pseudocube of dimension `n` realized on `n` distinct domain points. -/
def HasDim (F : Set (X → Y)) (q n : ℕ) : Prop :=
  ∃ x : Fin n ↪ X, ∃ rows : Finset (Fin n → Y), Cube q rows ∧
    ∀ a ∈ rows, ∃ f ∈ F, ∀ i, a i = f (x i)

/-- Finite upper bound on rank-`q` dimension. -/
def AtMost (F : Set (X → Y)) (q n : ℕ) : Prop :=
  ∀ m, HasDim F q m → m ≤ n

/-- Finite exact dimension, including attainment at rank `q`. -/
def Exact (F : Set (X → Y)) (q n : ℕ) : Prop :=
  HasDim F q n ∧ AtMost F q n

/-- Concepts with a prescribed label at a single input. -/
def slice (F : Set (X → Y)) (x : X) (y : Y) : Set (X → Y) :=
  {f ∈ F | f x = y}

theorem Cube.lowerRank {I : Type*} {V : Type*} {p q : ℕ}
    {rows : Finset (I → V)} (h : Cube q rows) (hp : p ≤ q) : Cube p rows := by
  refine ⟨h.nonempty, ?_⟩
  intro a ha i
  obtain ⟨e, he, hrows⟩ := h.fiber a ha i
  refine ⟨e ∘ Fin.castLE (Nat.succ_le_succ hp), ?_, fun t => hrows _⟩
  exact he.comp (Fin.castLE_injective _)

theorem Cube.project {I J V : Type*} {q : ℕ} {rows : Finset (I → V)}
    (h : Cube q rows) (s : J ↪ I) :
    letI := Classical.decEq (J → V)
    Cube q (rows.image (fun a j => a (s j))) := by
  classical
  refine ⟨h.nonempty.image _, ?_⟩
  intro a ha j
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨e, he, herows⟩ := h.fiber b hb (s j)
  refine ⟨fun t k => e t (s k), ?_, ?_⟩
  · intro u v huv
    apply he
    apply eq_of_sameOff_of_eq (i := s j)
    · intro k hk
      exact ((herows u).2 k hk).trans (((herows v).2 k hk).symm)
    · exact congrFun huv j
  · intro t
    refine ⟨Finset.mem_image.mpr ⟨e t, (herows t).1, rfl⟩, ?_⟩
    exact fun k hk => (herows t).2 (s k) (fun hsk => hk (s.injective hsk))

theorem HasDim.lowerLength {F : Set (X → Y)} {q n m : ℕ}
    (h : HasDim F q n) (hm : m ≤ n) : HasDim F q m := by
  classical
  obtain ⟨x, rows, hrows, hreal⟩ := h
  letI := Classical.decEq (Fin m → Y)
  let s : Fin m ↪ Fin n := ⟨Fin.castLE hm, Fin.castLE_injective _⟩
  refine ⟨s.trans x, rows.image (fun a j => a (s j)), hrows.project s, ?_⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨f, hf, hfb⟩ := hreal b hb
  exact ⟨f, hf, fun j => hfb (s j)⟩

theorem HasDim.lowerRank {F : Set (X → Y)} {q p n : ℕ}
    (h : HasDim F q n) (hp : p ≤ q) : HasDim F p n := by
  obtain ⟨x, rows, hrows, hreal⟩ := h
  exact ⟨x, rows, hrows.lowerRank hp, hreal⟩

theorem HasDim.mono {F G : Set (X → Y)} {q n : ℕ}
    (h : HasDim F q n) (hFG : F ⊆ G) : HasDim G q n := by
  obtain ⟨x, rows, hrows, hreal⟩ := h
  refine ⟨x, rows, hrows, ?_⟩
  intro a ha
  obtain ⟨f, hf, hfa⟩ := hreal a ha
  exact ⟨f, hFG hf, hfa⟩

theorem Cube.pinProject {I J V : Type*} {q : ℕ} {rows : Finset (I → V)}
    (h : Cube q rows) {a : I → V} (ha : a ∈ rows) (i : I)
    (s : J ↪ I) (hs : ∀ j, s j ≠ i) :
    letI := Classical.decEq V
    letI := Classical.decEq (J → V)
    Cube q ((rows.filter (fun b => b i = a i)).image (fun b j => b (s j))) := by
  classical
  refine ⟨(show (rows.filter (fun b => b i = a i)).Nonempty from
    ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩).image _, ?_⟩
  intro b hb j
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hcrows, hci⟩ := Finset.mem_filter.mp hc
  obtain ⟨e, he, herows⟩ := h.fiber c hcrows (s j)
  refine ⟨fun t k => e t (s k), ?_, ?_⟩
  · intro u v huv
    apply he
    apply eq_of_sameOff_of_eq (i := s j)
    · intro k hk
      exact ((herows u).2 k hk).trans (((herows v).2 k hk).symm)
    · exact congrFun huv j
  · intro t
    refine ⟨Finset.mem_image.mpr ⟨e t, Finset.mem_filter.mpr ⟨(herows t).1, ?_⟩, rfl⟩, ?_⟩
    · exact ((herows t).2 i (Ne.symm (hs j))).trans hci
    · exact fun k hk => (herows t).2 (s k) (fun hsk => hk (s.injective hsk))

/-- Pinning one point in a witness leaves a witness one coordinate shorter. -/
theorem HasDim.pin {F : Set (X → Y)} {q n : ℕ} (h : HasDim F q (n + 1)) :
    ∃ x y, HasDim (slice F x y) q n := by
  classical
  obtain ⟨x, rows, hrows, hreal⟩ := h
  obtain ⟨a, ha⟩ := hrows.nonempty
  letI := Classical.decEq (Fin n → Y)
  let s : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have hs (j : Fin n) : s j ≠ 0 := Fin.succ_ne_zero j
  refine ⟨x 0, a 0, s.trans x, (rows.filter (fun b => b 0 = a 0)).image
    (fun b j => b (s j)), hrows.pinProject ha 0 s hs, ?_⟩
  intro b hb
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hcm, hc0⟩ := Finset.mem_filter.mp hc
  obtain ⟨f, hf, hfc⟩ := hreal c hcm
  exact ⟨f, ⟨hf, (hfc 0).symm.trans hc0⟩, fun j => hfc (s j)⟩

/-- A witness can be embedded by holding the other factor fixed. -/
theorem HasDim.productLeft {F : Set (X → Y)} {G : Set (Z → L)} {q n : ℕ}
    (h : HasDim F q n) (z₀ : Z) {g : Z → L} (hg : g ∈ G) :
    HasDim (product F G) q n := by
  classical
  obtain ⟨x, rows, hrows, hreal⟩ := h
  let pair (a : Fin n → Y) (i : Fin n) := (a i, g z₀)
  have hinj : Function.Injective pair := by
    intro a b hab
    funext i
    exact congrArg Prod.fst (congrFun hab i)
  refine ⟨⟨fun i => (x i, z₀), fun _ _ hxy => x.injective (congrArg Prod.fst hxy)⟩,
    rows.image pair, ⟨hrows.nonempty.image _, ?_⟩, ?_⟩
  · intro a ha i
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e, he, herows⟩ := hrows.fiber b hb i
    refine ⟨pair ∘ e, hinj.comp he, fun t => ⟨Finset.mem_image.mpr
      ⟨e t, (herows t).1, rfl⟩, ?_⟩⟩
    exact fun j hj => congrArg (fun y => (y, g z₀)) ((herows t).2 j hj)
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f, hf, hfb⟩ := hreal b hb
    refine ⟨fun p => (f p.1, g p.2), ⟨f, hf, g, hg, rfl⟩, ?_⟩
    exact fun j => congrArg (fun y => (y, g z₀)) (hfb j)

/-- Aligning the two input lists multiplies their deletion-fiber sizes. -/
theorem HasDim.align {F : Set (X → Y)} {G : Set (Z → L)} {k l q n : ℕ}
    (hF : HasDim F k n) (hG : HasDim G l n) (hq : q + 1 ≤ (k + 1) * (l + 1)) :
    HasDim (product F G) q n := by
  classical
  obtain ⟨x, W, hW, hWF⟩ := hF
  obtain ⟨z, V, hV, hVG⟩ := hG
  let pair (p : (Fin n → Y) × (Fin n → L)) (i : Fin n) := (p.1 i, p.2 i)
  let T := (W ×ˢ V).image pair
  have hT : T.Nonempty := (hW.nonempty.product hV.nonempty).image _
  have hsize : Fintype.card (Fin (k + 1) × Fin (l + 1)) = (k + 1) * (l + 1) := by simp
  let idx : Fin (q + 1) ↪ Fin (k + 1) × Fin (l + 1) :=
    (show Fin (q + 1) ↪ Fin (Fintype.card (Fin (k + 1) × Fin (l + 1))) from
      ⟨Fin.castLE (hsize.symm ▸ hq), Fin.castLE_injective _⟩).trans
        (Fintype.equivFin _).symm.toEmbedding
  refine ⟨⟨fun i => (x i, z i), fun _ _ hxy => x.injective (congrArg Prod.fst hxy)⟩,
    T, ⟨hT, ?_⟩, ?_⟩
  · intro a ha i
    obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
    obtain ⟨e, he, herows⟩ := hW.fiber b hb i
    obtain ⟨d, hd, hdrows⟩ := hV.fiber c hc i
    refine ⟨fun t => pair (e (idx t).1, d (idx t).2), ?_, ?_⟩
    · intro r s hrs
      apply idx.injective
      exact Prod.ext
        (he (funext fun j => congrArg Prod.fst (congrFun hrs j)))
        (hd (funext fun j => congrArg Prod.snd (congrFun hrs j)))
    · intro t
      refine ⟨Finset.mem_image.mpr ⟨(e (idx t).1, d (idx t).2),
        Finset.mem_product.mpr ⟨(herows _).1, (hdrows _).1⟩, rfl⟩, ?_⟩
      exact fun j hj => Prod.ext ((herows _).2 j hj) ((hdrows _).2 j hj)
  · intro a ha
    obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
    obtain ⟨f, hf, hfb⟩ := hWF b hb
    obtain ⟨g, hg, hgc⟩ := hVG c hc
    exact ⟨fun p => (f p.1, g p.2), ⟨f, hf, g, hg, rfl⟩,
      fun j => Prod.ext (hfb j) (hgc j)⟩

/-- The cross-rank alignment lower bound (Theorem 7.2(c)). -/
theorem alignment_lower_bound {F : Set (X → Y)} {G : Set (Z → L)}
    {k l q a b : ℕ} (hF : HasDim F k a) (hG : HasDim G l b)
    (hq : q + 1 ≤ (k + 1) * (l + 1)) : HasDim (product F G) q (min a b) :=
  (hF.lowerLength (min_le_left a b)).align (hG.lowerLength (min_le_right a b)) hq

/-- A domain with finitely many points gives a direct upper bound at every rank. -/
theorem atMost_card_domain (F : Set (X → Y)) [Fintype X] (q : ℕ) :
    AtMost F q (Fintype.card X) := by
  intro n hn
  obtain ⟨x, _, _, _⟩ := hn
  simpa using Fintype.card_le_of_injective x x.injective


/-- Independent integer labels with a possibly different positive capacity at each input. -/
def box (capacity : X → ℕ) : Set (X → ℕ) :=
  {f | ∀ x, f x < capacity x}

theorem box_witness (capacity : X → ℕ) (hpos : ∀ x, 0 < capacity x)
    {q n : ℕ} (x : Fin n ↪ X) (hcap : ∀ i, q + 1 ≤ capacity (x i)) :
    HasDim (box capacity) q n := by
  classical
  let cells := (Finset.univ : Finset (Fin n → Fin (q + 1))).image
    (fun a i => (a i).val)
  have hmem (a : Fin n → Fin (q + 1)) : (fun i => (a i).val) ∈ cells :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  refine ⟨x, cells, ⟨⟨_, hmem (fun _ => 0)⟩, ?_⟩, ?_⟩
  · intro c hc i
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨fun t j => (Function.update a i t j).val, ?_, ?_⟩
    · intro t u htu
      apply Fin.ext
      simpa only [Function.update_self] using congrFun htu i
    · intro t
      refine ⟨hmem (Function.update a i t), ?_⟩
      intro j hj
      simp [Function.update_of_ne hj]
  · intro c hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    let f (t : X) : ℕ := if ht : ∃ i, x i = t then (a (Classical.choose ht)).val else 0
    refine ⟨f, ?_, ?_⟩
    · intro t
      by_cases ht : ∃ i, x i = t
      · rw [show f t = (a (Classical.choose ht)).val by simp [f, ht]]
        exact (a _).isLt.trans_le ((hcap _).trans_eq (congrArg capacity (Classical.choose_spec ht)))
      · simpa [f, ht] using hpos t
    · intro i
      have hi : ∃ j, x j = x i := ⟨i, rfl⟩
      simp only [f, dif_pos hi]
      rw [x.injective (Classical.choose_spec hi)]

theorem hasDim_box_inputCap {capacity : X → ℕ} {q n : ℕ}
    {x : Fin n ↪ X} {rows : Finset (Fin n → ℕ)} (h : Cube q rows)
    (hreal : ∀ a ∈ rows, ∃ f ∈ box capacity, ∀ i, a i = f (x i)) (i : Fin n) :
    q + 1 ≤ capacity (x i) := by
  obtain ⟨a, ha⟩ := h.nonempty
  obtain ⟨e, he, hmem⟩ := h.fiber a ha i
  have hlabel (t : Fin (q + 1)) : e t i < capacity (x i) := by
    obtain ⟨f, hf, hfit⟩ := hreal (e t) (hmem t).1
    rw [hfit]
    exact hf (x i)
  let lab (t : Fin (q + 1)) : Fin (capacity (x i)) := ⟨e t i, hlabel t⟩
  have hinj : Function.Injective lab := by
    intro t u htu
    apply he
    exact eq_of_sameOff_of_eq
      (fun j hj => ((hmem t).2 j hj).trans (((hmem u).2 j hj).symm))
      (congrArg Fin.val htu)
  simpa using Fintype.card_le_of_injective lab hinj

/-- A block of length `a` with `k+1` labels and a block with `k` labels. -/
def twoBlocks (a n k : ℕ) : Set (Fin a ⊕ Fin n → ℕ) :=
  box (Sum.elim (fun _ => k + 1) (fun _ => k))

theorem twoBlocks_exact (a n k : ℕ) (hk : 0 < k) : Exact (twoBlocks a n k) k a := by
  constructor
  · refine box_witness _ ?_ (⟨Sum.inl, Sum.inl_injective⟩ : Fin a ↪ Fin a ⊕ Fin n) ?_
    · intro x
      cases x <;> simp [hk]
    · intro i
      rfl
  · intro m hm
    obtain ⟨x, rows, hc, hrep⟩ := hm
    have hl (i : Fin m) : ∃ j, x i = Sum.inl j := by
      have hcap := hasDim_box_inputCap hc hrep i
      cases he : x i with
      | inl j => exact ⟨j, rfl⟩
      | inr j =>
        simp only [he, Sum.elim_inr] at hcap
        omega
    let p (i : Fin m) : Fin a := Classical.choose (hl i)
    have hinj : Function.Injective p := by
      intro i j he
      apply x.injective
      rw [Classical.choose_spec (hl i), Classical.choose_spec (hl j)]
      exact congrArg Sum.inl he
    simpa using Fintype.card_le_of_injective p hinj

theorem twoBlocks_lowWitness (a n k : ℕ) (hk : 0 < k) :
    HasDim (twoBlocks a n k) (k - 1) n := by
  refine box_witness _ ?_ (⟨Sum.inr, Sum.inr_injective⟩ : Fin n ↪ Fin a ⊕ Fin n) ?_
  · intro x
    cases x <;> simp [hk]
  · intro i
    change k - 1 + 1 ≤ k
    omega

/-- Below the product threshold there is no finite cross-rank dimension bound,
even when the two marginal rank dimensions are prescribed exactly. -/
theorem unbounded_below_product_threshold (a b k l q n : ℕ)
    (hk : 0 < k) (hl : 0 < l) (hq : q < k * l) :
    Exact (twoBlocks a n k) k a ∧ Exact (twoBlocks b n l) l b ∧
      HasDim (product (twoBlocks a n k) (twoBlocks b n l)) q n := by
  refine ⟨twoBlocks_exact a n k hk, twoBlocks_exact b n l hl, ?_⟩
  apply (twoBlocks_lowWitness a n k hk).align (twoBlocks_lowWitness b n l hl)
  have hk' : k - 1 + 1 = k := by omega
  have hl' : l - 1 + 1 = l := by omega
  rw [hk', hl']
  omega


/-- Each input realizes labels from a finite alphabet of cardinality at most `a`. -/
def LabelCap (F : Set (X → Y)) (a : ℕ) : Prop :=
  ∀ x, ∃ labels : Finset Y, labels.card ≤ a ∧ ∀ f ∈ F, f x ∈ labels

/-- Any surviving rank in one marginal can be recovered from the product using
a cap on the other factor. The extracted directions have distinct marginal inputs. -/
theorem capped_second_projection {F : Set (X → Y)} {G : Set (Z → L)}
    {A p q n : ℕ} (hA : LabelCap F A) (hp : 1 ≤ p) (hs : A * p < q+1)
    (h : HasDim (product F G) q n) : HasDim G p n := by
  classical
  obtain ⟨x, rows, hc, hrep⟩ := h
  let second (a : Fin n → Y × L) (i : Fin n) := (a i).2
  let out := rows.image second
  have repr {a : Fin n → Y × L} (ha : a ∈ rows) :
      ∃ g ∈ G, ∀ j, (a j).2 = g (x j).2 := by
    obtain ⟨_, ⟨_, _, g, hg, rfl⟩, hfit⟩ := hrep a ha
    exact ⟨g, hg, fun j => congrArg Prod.snd (hfit j)⟩
  have cubeOut : Cube p out := by
    refine ⟨hc.nonempty.image _, ?_⟩
    intro a ha i
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e, he, her⟩ := hc.fiber b hb i
    obtain ⟨labels, hlabels, hcontains⟩ := hA (x i).1
    let seconds := (Finset.univ : Finset (Fin (q + 1))).image (fun t => (e t i).2)
    have hsize : p + 1 ≤ seconds.card := by
      by_contra! hs'
      have hcard : q + 1 ≤ labels.card * seconds.card := by
        have hcard := Finset.card_le_card_of_injOn (fun t : Fin (q+1) => e t i)
          (s := Finset.univ) (t := labels ×ˢ seconds)
          (by
            intro t _
            obtain ⟨_, ⟨f, hf, _, _, rfl⟩, hfit⟩ := hrep (e t) (her t).1
            exact Finset.mem_product.mpr ⟨by
              rw [congrArg Prod.fst (hfit i)]
              exact hcontains f hf,
              Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)
          (by
            intro t _ u _ htu
            apply he
            refine eq_of_sameOff_of_eq ?_ htu
            exact fun j hj => ((her t).2 j hj).trans (((her u).2 j hj).symm))
        simpa only [Finset.card_univ, Fintype.card_fin, Finset.card_product] using hcard
      exact (not_le_of_gt hs) (hcard.trans (Nat.mul_le_mul hlabels (by omega)))
    let enumerator : ↥seconds ≃ Fin seconds.card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe seconds)
    let lab : Fin (p + 1) ↪ ↥seconds :=
      (show Fin (p + 1) ↪ Fin seconds.card from ⟨Fin.castLE hsize, Fin.castLE_injective _⟩).trans
        enumerator.symm.toEmbedding
    let pick (t : Fin (p + 1)) := Classical.choose (Finset.mem_image.mp (lab t).2)
    have hpick (t : Fin (p + 1)) : (e (pick t) i).2 = (lab t).1 :=
      (Classical.choose_spec (Finset.mem_image.mp (lab t).2)).2
    refine ⟨fun t => second (e (pick t)), ?_, ?_⟩
    · intro t u htu
      apply lab.injective
      apply Subtype.ext
      rw [← hpick t, ← hpick u]
      exact congrFun htu i
    · intro t
      refine ⟨Finset.mem_image.mpr ⟨e (pick t), (her _).1, rfl⟩, ?_⟩
      exact fun j hj => congrArg Prod.snd ((her _).2 j hj)
  have outRep {a : Fin n → L} (ha : a ∈ out) :
       ∃ g ∈ G, ∀ j, a j = g (x j).2 := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact repr hb
  have hinj : Function.Injective (fun j => (x j).2) := by
    intro i j hij
    by_contra hne
    obtain ⟨a, ha⟩ := cubeOut.nonempty
    obtain ⟨e, he, her⟩ := cubeOut.fiber a ha i
    let t : Fin (p+1) := ⟨1, by omega⟩
    have hdiff : e 0 ≠ e t := by
      intro heq
      have hval := congrArg Fin.val (he heq)
      simp [t] at hval
    have hsame : SameOff i (e 0) (e t) := fun r hr =>
      ((her 0).2 r hr).trans (((her t).2 r hr).symm)
    obtain ⟨g, _, hg⟩ := outRep (her 0).1
    obtain ⟨g', _, hg'⟩ := outRep (her t).1
    apply hdiff
    apply eq_of_sameOff_of_eq hsame
    have hsame' := hsame j (Ne.symm hne)
    simpa only [hg, hg', ← hij] using hsame'
  exact ⟨⟨_, hinj⟩, out, cubeOut, fun _ ha => outRep ha⟩


/-- Swapping the two factors preserves every rank witness. -/
theorem HasDim.swap {F : Set (X → Y)} {G : Set (Z → L)} {q n : ℕ}
    (h : HasDim (product F G) q n) : HasDim (product G F) q n := by
  classical
  obtain ⟨x, rows, hc, hrep⟩ := h
  let swapRow (a : Fin n → Y × L) (i : Fin n) := (a i).swap
  let swapped := rows.image swapRow
  have swapInj : Function.Injective swapRow := by
    intro a b hab
    funext i
    exact congrArg Prod.swap (congrFun hab i)
  refine ⟨x.trans (Equiv.prodComm X Z).toEmbedding, swapped, ⟨hc.nonempty.image _, ?_⟩, ?_⟩
  · intro a ha i
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e, he, her⟩ := hc.fiber b hb i
    exact ⟨swapRow ∘ e, swapInj.comp he, fun t =>
      ⟨Finset.mem_image_of_mem _ (her t).1, fun j hj => congrArg Prod.swap ((her t).2 j hj)⟩⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, ⟨f, hf, g, hg, rfl⟩, hfit⟩ := hrep b hb
    exact ⟨fun p => (g p.1, f p.2), ⟨g, hg, f, hf, rfl⟩,
      fun j => congrArg Prod.swap (hfit j)⟩

theorem HasDim.productRight {F : Set (X → Y)} {G : Set (Z → L)} {q n : ℕ}
    (h : HasDim G q n) (x₀ : X) {f : X → Y} (hf : f ∈ F) :
    HasDim (product F G) q n :=
  (h.productLeft x₀ hf).swap

theorem capped_first_projection {F : Set (X → Y)} {G : Set (Z → L)}
    {B p q n : ℕ} (hB : LabelCap G B) (hp : 1 ≤ p) (hs : B * p < q + 1)
    (h : HasDim (product F G) q n) : HasDim F p n :=
  capped_second_projection hB hp hs h.swap

/-- The upper bound in the narrow-alphabet regime. -/
theorem capped_upper_bound {F : Set (X → Y)} {G : Set (Z → L)}
    {A B k l q a b : ℕ} (hA : LabelCap F A) (hB : LabelCap G B)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hsF : B*k < q+1) (hsG : A*l < q+1)
    (hF : AtMost F k a) (hG : AtMost G l b) : AtMost (product F G) q (min a b) :=
  fun _ h => le_min (hF _ (capped_first_projection hB hk hsF h))
    (hG _ (capped_second_projection hA hl hsG h))

/-- When the smallest recovered marginal fibers already give the required
product fiber size, the cap bound is exact. -/
theorem capped_exact_alignment {F : Set (X → Y)} {G : Set (Z → L)}
    {A B k l q a b : ℕ} (hA : LabelCap F A) (hB : LabelCap G B)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hsF : B*k < q+1) (hsG : A*l < q+1)
    (hq : q+1 ≤ (k+1)*(l+1)) (hF : Exact F k a) (hG : Exact G l b) :
    Exact (product F G) q (min a b) :=
  ⟨alignment_lower_bound hF.1 hG.1 hq, capped_upper_bound hA hB hk hl hsF hsG hF.2 hG.2⟩


private theorem avoids_anchor {F : Set (X → Y)} {q n : ℕ}
    (hq : 1 ≤ q) {x : Fin n ↪ X} {rows : Finset (Fin n → Y)} (hc : Cube q rows)
    {x₀ : X} {y₀ : Y} (hrep : ∀ a ∈ rows, ∃ f ∈ slice F x₀ y₀, ∀ j, a j = f (x j))
    (i : Fin n) : x i ≠ x₀ := by
  intro hi
  obtain ⟨a, ha⟩ := hc.nonempty
  obtain ⟨e, he, her⟩ := hc.fiber a ha i
  have label (t : Fin (q + 1)) : e t i = y₀ := by
    obtain ⟨f, hf, hfit⟩ := hrep (e t) (her t).1
    exact (hfit i).trans (by rw [hi]; exact hf.2)
  let t : Fin (q + 1) := ⟨1, by omega⟩
  have ht : (0 : Fin (q + 1)) = t := he (eq_of_sameOff_of_eq
    (fun j hj => ((her 0).2 j hj).trans (((her t).2 j hj).symm))
    ((label 0).trans ((label t).symm)))
  have hval := congrArg Fin.val ht
  simp [t] at hval

/-- Anchored witnesses concatenate on the two axes through the anchors. -/
theorem HasDim.anchored_product {F : Set (X → Y)} {G : Set (Z → L)}
    {q a b : ℕ} (hq : 1 ≤ q) {x₀ : X} {z₀ : Z} {y₀ : Y} {v₀ : L}
    (hF : HasDim (slice F x₀ y₀) q a) (hG : HasDim (slice G z₀ v₀) q b) :
    HasDim (product F G) q (a+b) := by
  classical
  obtain ⟨x, R, hR, hRF⟩ := hF
  obtain ⟨z, S, hS, hSG⟩ := hG
  let axes : Fin (a + b) → X × Z :=
    Fin.addCases (fun i : Fin a => (x i, z₀)) (fun j : Fin b => (x₀, z j))
  have hAxes : Function.Injective axes := by
    intro i j
    refine Fin.addCases ?_ ?_ i <;> intro u
    all_goals refine Fin.addCases ?_ ?_ j <;> intro v huv
    all_goals simp only [axes, Fin.addCases_left, Fin.addCases_right] at huv
    · exact congrArg (Fin.castAdd b) (x.injective (congrArg Prod.fst huv))
    · exact False.elim (avoids_anchor hq hR hRF u (congrArg Prod.fst huv))
    · exact False.elim (avoids_anchor hq hR hRF v (congrArg Prod.fst huv).symm)
    · exact congrArg (Fin.natAdd a) (z.injective (congrArg Prod.snd huv))
  let pair (p : (Fin a → Y) × (Fin b → L)) : Fin (a + b) → (Y × L) :=
    Fin.addCases (fun i => (p.1 i, v₀)) (fun j => (y₀, p.2 j))
  let T := (R ×ˢ S).image pair
  have hpair : Function.Injective pair := by
    intro s t hst
    exact Prod.ext
      (funext fun i => by simpa [pair] using congrArg Prod.fst (congrFun hst (Fin.castAdd b i)))
      (funext fun j => by simpa [pair] using congrArg Prod.snd (congrFun hst (Fin.natAdd a j)))
  refine ⟨⟨axes,hAxes⟩, T, ⟨(hR.nonempty.product hS.nonempty).image _, ?_⟩, ?_⟩
  · intro c hc i
    obtain ⟨⟨r,s⟩, hrs, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hr,hs⟩ := Finset.mem_product.mp hrs
    refine Fin.addCases ?_ ?_ i
    · intro u
      obtain ⟨e, he, her⟩ := hR.fiber r hr u
      refine ⟨fun t => pair (e t,s), ?_, ?_⟩
      · intro t t' htt'
        exact he (congrArg Prod.fst (hpair htt'))
      · intro t
        refine ⟨Finset.mem_image.mpr ⟨(e t,s),
          Finset.mem_product.mpr ⟨(her t).1,hs⟩, rfl⟩, ?_⟩
        intro j
        refine Fin.addCases ?_ ?_ j
        · intro v hv
          simpa [pair] using congrArg (fun y => (y,v₀))
            ((her t).2 v (fun h => hv (congrArg (Fin.castAdd b) h)))
        · intro _ _
          simp [pair]
    · intro u
      obtain ⟨e, he, her⟩ := hS.fiber s hs u
      refine ⟨fun t => pair (r,e t), ?_, ?_⟩
      · intro t t' htt'
        exact he (congrArg Prod.snd (hpair htt'))
      · intro t
        refine ⟨Finset.mem_image.mpr ⟨(r,e t),
          Finset.mem_product.mpr ⟨hr,(her t).1⟩, rfl⟩, ?_⟩
        intro j
        refine Fin.addCases ?_ ?_ j
        · intro _ _
          simp [pair]
        · intro v hv
          simpa [pair] using congrArg (fun l => (y₀,l))
            ((her t).2 v (fun h => hv (congrArg (Fin.natAdd a) h)))
  · intro c hc
    obtain ⟨⟨r,s⟩, hrs, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hr,hs⟩ := Finset.mem_product.mp hrs
    obtain ⟨f, ⟨hf,hfx⟩, hfrow⟩ := hRF r hr
    obtain ⟨g, ⟨hg,hgz⟩, hgrow⟩ := hSG s hs
    refine ⟨fun p => (f p.1,g p.2), ⟨f,hf,g,hg,rfl⟩, ?_⟩
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp [axes, pair, hfrow, hgz]
    · intro i
      simp [axes, pair, hfx, hgrow]

/-- Pinning once in each marginal yields the `a + b - 2` DS lower bound
when the two marginal witness lengths are positive. -/
theorem HasDim.pin_product {F : Set (X → Y)} {G : Set (Z → L)} {q a b : ℕ}
    (hq : 1 ≤ q) (hF : HasDim F q (a+1)) (hG : HasDim G q (b+1)) :
    HasDim (product F G) q (a+b) := by
  obtain ⟨_, _, hF⟩ := hF.pin
  obtain ⟨_, _, hG⟩ := hG.pin
  exact hF.anchored_product hq hG

end DS

end LeanPapers.DirectSums
