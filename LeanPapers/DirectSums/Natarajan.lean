import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Push

/-! The Natarajan part of Proposition 4.2, with heterogeneous input and label types. -/

namespace LeanPapers.DirectSums

open scoped BigOperators

universe u v w z

variable {X : Type u} {Y : Type v}

/-- Every choice of one of two distinct labels at each indexed input is realizable.
Distinctness of the inputs follows from the independent choices. -/
def NatarajanShatters {I : Type w} (H : Set (X → Y)) (x : I → X) : Prop :=
  ∃ y : I → Bool → Y, (∀ i, y i false ≠ y i true) ∧
    ∀ b : I → Bool, ∃ f ∈ H, ∀ i, f (x i) = y i (b i)

/-- A slice fixing the label at an anchor. -/
def natSlice (H : Set (X → Y)) (x : X) (y : Y) : Set (X → Y) :=
  { f ∈ H | f x = y }

/-- The finite Natarajan dimension, specified by attainment and an upper bound. -/
def HasNatarajanDim (H : Set (X → Y)) (d : ℕ) : Prop :=
  (∃ x : Fin d → X, NatarajanShatters H x) ∧
    ∀ (m : ℕ) (x : Fin m → X), NatarajanShatters H x → m ≤ d

/-- The finite maximum Natarajan dimension over nonempty slices. -/
def HasAnchoredNatarajanDim (H : Set (X → Y)) (d : ℕ) : Prop :=
  (∃ (p : X) (y : Y) (x : Fin d → X), NatarajanShatters (natSlice H p y) x) ∧
    ∀ (p : X) (y : Y) (m : ℕ) (x : Fin m → X),
      NatarajanShatters (natSlice H p y) x → m ≤ d

theorem NatarajanShatters.injective {I : Type w} {H : Set (X → Y)} {x : I → X}
    (h : NatarajanShatters H x) : Function.Injective x := by
  classical
  obtain ⟨y, hy, hall⟩ := h
  intro i j hij
  by_contra hne
  obtain ⟨f, _, hf⟩ := hall (fun _ => false)
  obtain ⟨g, _, hg⟩ := hall (fun k => decide (k = i))
  have h₁ : y i false = y j false := by
    rw [← hf i, ← hf j, hij]
  have h₂ : y i true = y j false := by
    have hh := (hg i).symm.trans ((congrArg g hij).trans (hg j))
    simpa [Ne.symm hne] using hh
  exact hy i (h₁.trans h₂.symm)

variable {r : ℕ} {A : Fin r → Type u} {B : Fin r → Type v}

/-- Independent product of heterogeneous concept classes. -/
def natProduct (F : ∀ i, Set (A i → B i)) : Set ((∀ i, A i) → ∀ i, B i) :=
  { f | ∃ g : ∀ i, A i → B i, (∀ i, g i ∈ F i) ∧ ∀ x i, f x i = g i (x i) }

private theorem shatters_reindex {I : Type z} {J : Type w}
    {H : Set (X → Y)} {x : J → X} (h : NatarajanShatters H x) (e : I ≃ J) :
    NatarajanShatters H (x ∘ e) := by
  obtain ⟨y, hy, h⟩ := h
  refine ⟨fun i => y (e i), fun i => hy (e i), ?_⟩
  intro b
  obtain ⟨f, hf, hc⟩ := h (b ∘ e.symm)
  refine ⟨f, hf, fun i => ?_⟩
  simpa [Function.comp_def] using hc (e i)

/-- A marginal witness embeds in the product. This also transfers unbounded
marginal Natarajan dimension when the other classes and domains are nonempty. -/
theorem natarajan_marginal_witness {F : ∀ i, Set (A i → B i)} {m : ℕ} {i : Fin r}
    {x : Fin m → A i} (h : NatarajanShatters (F i) x)
    (p : ∀ j, A j) (g : ∀ j, A j → B j) (hg : ∀ j, g j ∈ F j) :
    ∃ z : Fin m → (∀ j, A j), NatarajanShatters (natProduct F) z := by
  classical
  obtain ⟨y, hy, h⟩ := h
  refine ⟨fun k => Function.update p i (x k), fun k b =>
    Function.update (fun j => g j (p j)) i (y k b), ?_, ?_⟩
  · intro k heq
    exact hy k (by simpa using congrFun heq i)
  · intro b
    obtain ⟨f, hf, hc⟩ := h b
    let c := Function.update g i f
    have hci : ∀ j, c j ∈ F j := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa [c] using hf
      · simpa [c, Function.update_of_ne hj] using hg j
    refine ⟨fun z j => c j (z j), ⟨c, hci, fun _ _ => rfl⟩, fun k => ?_⟩
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simpa [c] using hc k
    · simp [c, Function.update_of_ne hj]

/-- Shattered witnesses in slices combine along independent axes. -/
theorem natarajan_anchored_witness {F : ∀ i, Set (A i → B i)}
    (d : Fin r → ℕ) (p : ∀ i, A i) (a : ∀ i, B i)
    (x : ∀ i, Fin (d i) → A i)
    (h : ∀ i, NatarajanShatters (natSlice (F i) (p i) (a i)) (x i)) :
    ∃ z : Fin (∑ i, d i) → (∀ j, A j), NatarajanShatters (natProduct F) z := by
  classical
  choose y hy hall using h
  have hs : NatarajanShatters (natProduct F)
      (fun k : Σ i : Fin r, Fin (d i) => Function.update p k.1 (x k.1 k.2)) := by
    refine ⟨fun k b => Function.update a k.1 (y k.1 k.2 b), ?_, ?_⟩
    · intro k heq
      exact hy k.1 k.2 (by simpa using congrFun heq k.1)
    · intro b
      choose g hg hc using fun i => hall i (fun k => b ⟨i, k⟩)
      refine ⟨fun z i => g i (z i), ⟨g, fun i => (hg i).1, fun _ _ => rfl⟩, ?_⟩
      intro ⟨i,k⟩
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simpa using hc j k
      · simpa [Function.update_of_ne hj] using (hg j).2
  let e : Fin (∑ i, d i) ≃ (Σ i : Fin r, Fin (d i)) :=
    (finCongr (by simp [Fintype.card_sigma])).trans
      (Fintype.equivFin _).symm
  exact ⟨_, shatters_reindex hs e⟩

private theorem factor_slice_witness {F : ∀ i, Set (A i → B i)} {m : ℕ}
    {x : Fin m → (∀ i, A i)} {y : Fin m → Bool → (∀ i, B i)}
    (h : ∀ b : Fin m → Bool, ∃ f ∈ natProduct F, ∀ k, f (x k) = y k (b k))
    (a : Fin m → Fin r) (i : Fin r) (hy : ∀ k, y k false (a k) ≠ y k true (a k)) :
    let J := {k : Fin m // a k = i}
    (NatarajanShatters (F i) (fun k : J => x k.val i)) ∧
      ∀ t : Fin m, a t ≠ i →
        NatarajanShatters (natSlice (F i) (x t i) (y t false i)) (fun k : J => x k.val i) := by
  classical
  let J := {k : Fin m // a k = i}
  have hdiff (k : J) : y k.val false i ≠ y k.val true i := by
    have hk : a k.val = i := k.property
    have hne := hy k.val
    rw [hk] at hne
    exact hne
  have hw (b : J → Bool) :
      ∃ g ∈ F i, (∀ k : J, g (x k.val i) = y k.val (b k) i) ∧
        ∀ t, a t ≠ i → g (x t i) = y t false i := by
    let bs (k : Fin m) : Bool := if hk : a k = i then b ⟨k, hk⟩ else false
    obtain ⟨f, ⟨g, hg, hfg⟩, hf⟩ := h bs
    have hc (k : Fin m) : g i (x k i) = y k (bs k) i :=
      (hfg (x k) i).symm.trans (congrFun (hf k) i)
    refine ⟨g i, hg i, ?_, ?_⟩
    · intro k
      simpa [bs, k.property] using hc k.val
    · intro k hk
      simpa [bs, hk] using hc k
  refine ⟨⟨fun k b => y k.val b i, hdiff, ?_⟩, fun t ht =>
    ⟨fun k b => y k.val b i, hdiff, ?_⟩⟩
  · intro b
    obtain ⟨g, hg, hc, _⟩ := hw b
    exact ⟨g, hg, hc⟩
  · intro b
    obtain ⟨g, hg, hc, hs⟩ := hw b
    exact ⟨g, ⟨hg, hs t ht⟩, hc⟩

/-- Every product witness fits either in one factor or in the sum of anchored dimensions. -/
theorem natarajan_product_upper {F : ∀ i, Set (A i → B i)} {d e : Fin r → ℕ}
    (hd : ∀ i, HasNatarajanDim (F i) (d i))
    (he : ∀ i, HasAnchoredNatarajanDim (F i) (e i))
    {m : ℕ} {x : Fin m → (∀ j, A j)} (h : NatarajanShatters (natProduct F) x) :
    m ≤ max (Finset.univ.sup d) (∑ i, e i) := by
  classical
  obtain ⟨y, hy, hw⟩ := h
  have hdiff (k : Fin m) : ∃ i, y k false i ≠ y k true i := by
    by_contra hnone
    push Not at hnone
    exact hy k (funext hnone)
  choose a ha using hdiff
  by_cases hall : ∃ i, ∀ k, a k = i
  · obtain ⟨i, hi⟩ := hall
    let J := {k : Fin m // a k = i}
    let f : Fin m ≃ J :=
      { toFun := fun k => ⟨k, hi k⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hW := shatters_reindex (factor_slice_witness hw a i ha).1 f
    exact ((hd i).2 m _ hW).trans
      ((Finset.le_sup (f := d) (Finset.mem_univ i)).trans (le_max_left _ _))
  · push Not at hall
    let J (i : Fin r) := {k : Fin m // a k = i}
    have hle : ∀ i, Fintype.card (J i) ≤ e i := by
      intro i
      obtain ⟨t, ht⟩ := hall i
      have hW := shatters_reindex ((factor_slice_witness hw a i ha).2 t ht)
        (Fintype.equivFin (J i)).symm
      exact (he i).2 _ _ _ _ hW
    let f : Fin m ≃ (Σ i, J i) :=
      { toFun := fun k => ⟨a k, ⟨k, rfl⟩⟩
        invFun := fun k => k.2.1
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨i, k, rfl⟩; rfl }
    have hm : m = ∑ i, Fintype.card (J i) := by
      simpa [Fintype.card_sigma] using Fintype.card_congr f
    rw [hm]
    exact (Finset.sum_le_sum fun i _ => hle i).trans (le_max_right _ _)

/-- Exact Natarajan direct sum for finite marginal dimensions. -/
theorem natarajan_product_exact {F : ∀ i, Set (A i → B i)} {d e : Fin r → ℕ}
    (hd : ∀ i, HasNatarajanDim (F i) (d i))
    (he : ∀ i, HasAnchoredNatarajanDim (F i) (e i)) :
    HasNatarajanDim (natProduct F) (max (Finset.univ.sup d) (∑ i, e i)) := by
  classical
  refine ⟨?_, fun _ _ h => natarajan_product_upper hd he h⟩
  choose p a x hx using fun i => (he i).1
  by_cases hle : Finset.univ.sup d ≤ ∑ i, e i
  · rw [max_eq_right hle]
    exact natarajan_anchored_witness e p a x hx
  · have hpos : 0 < Finset.univ.sup d :=
      lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge hle)
    have hn : (Finset.univ : Finset (Fin r)).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sup_empty] at hpos
      exact (Nat.lt_irrefl 0) hpos
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hn d
    have hgExists (j : Fin r) : ∃ f, f ∈ F j := by
      obtain ⟨_, _, h⟩ := hx j
      obtain ⟨f, hf, _⟩ := h (fun _ => false)
      exact ⟨f, hf.1⟩
    choose g hg using hgExists
    obtain ⟨z, hz⟩ := (hd i).1
    rw [max_eq_left (le_of_lt (lt_of_not_ge hle)), hi]
    exact natarajan_marginal_witness hz p g hg

end LeanPapers.DirectSums







