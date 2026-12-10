import LeanPapers.DirectSums.Natarajan
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Binary-tree Littlestone witnesses and their product dimension bounds. -/

namespace LeanPapers.DirectSums

open scoped BigOperators

universe u v

variable {X : Type u} {Y : Type v}

/-- A full binary query tree, with distinct outgoing labels and all paths realizable. -/
def LitTree (H : Set (X → Y)) : ℕ → Prop
  | 0 => H.Nonempty
  | n + 1 => ∃ (x : X) (a b : Y), a ≠ b ∧
      LitTree (natSlice H x a) n ∧ LitTree (natSlice H x b) n

/-- Upper bound on the depths of full binary query trees. -/
def LitBound (H : Set (X → Y)) (d : ℕ) : Prop :=
  ∀ n, LitTree H n → n ≤ d

/-- The finite Littlestone dimension characterized by attainment and an upper bound. -/
def HasLittlestoneDim (H : Set (X → Y)) (d : ℕ) : Prop :=
  LitTree H d ∧ LitBound H d

theorem LitTree.mono {H G : Set (X → Y)} {n : ℕ}
    (h : LitTree H n) (hsub : H ⊆ G) : LitTree G n := by
  induction n generalizing H G with
  | zero => exact Set.Nonempty.mono hsub h
  | succ n ih =>
    obtain ⟨x, a, b, hab, ha, hb⟩ := h
    exact ⟨x, a, b, hab, ih ha (fun _ hf => ⟨hsub hf.1, hf.2⟩),
      ih hb (fun _ hf => ⟨hsub hf.1, hf.2⟩)⟩

theorem LitTree.nonempty {H : Set (X → Y)} {n : ℕ} (h : LitTree H n) : H.Nonempty := by
  induction n generalizing H with
  | zero => exact h
  | succ n ih =>
    obtain ⟨x, a, _, _, ha, _⟩ := h
    exact (ih ha).mono (fun _ hf => hf.1)

theorem LitTree.truncate {H : Set (X → Y)} {n : ℕ} (h : LitTree H n)
    {m : ℕ} (hm : m ≤ n) : LitTree H m := by
  induction n generalizing H m with
  | zero => simpa [Nat.eq_zero_of_le_zero hm] using h
  | succ n ih =>
    cases m with
    | zero => exact h.nonempty
    | succ m =>
      obtain ⟨x, a, b, hab, ha, hb⟩ := h
      exact ⟨x, a, b, hab, ih ha (Nat.le_of_succ_le_succ hm), ih hb (Nat.le_of_succ_le_succ hm)⟩

variable {r : ℕ} {A : Fin r → Type u} {B : Fin r → Type v}

theorem lit_product_slice (F : ∀ i, Set (A i → B i)) (x : ∀ i, A i) (a : ∀ i, B i) :
    natSlice (natProduct F) x a = natProduct (fun i => natSlice (F i) (x i) (a i)) := by
  ext f
  constructor
  · rintro ⟨⟨g, hg, hfg⟩, hfa⟩
    exact ⟨g, fun i => ⟨hg i, (hfg x i).symm.trans (congrFun hfa i)⟩, hfg⟩
  · rintro ⟨g, hg, hfg⟩
    exact ⟨⟨g, fun i => (hg i).1, hfg⟩,
      funext fun i => (hfg x i).trans (hg i).2⟩

private theorem factor_slice_drop {H : Set (X → Y)} {d : ℕ}
    (h : LitBound H d) {x : X} {a b : Y} (hab : a ≠ b) :
    LitBound (natSlice H x a) (d - 1) ∨ LitBound (natSlice H x b) (d - 1) := by
  classical
  by_contra hh
  have hfail (y : Y) (hy : ¬LitBound (natSlice H x y) (d - 1))
      (hd : 0 < d) : LitTree (natSlice H x y) d := by
    unfold LitBound at hy
    push Not at hy
    obtain ⟨n, hn, hn'⟩ := hy
    exact hn.truncate (by omega)
  have ha : ¬LitBound (natSlice H x a) (d - 1) := fun ha => hh (Or.inl ha)
  have hb : ¬LitBound (natSlice H x b) (d - 1) := fun hb => hh (Or.inr hb)
  have hd : 0 < d := by
    by_contra hzero
    have hdz : d = 0 := by omega
    apply ha
    intro n hn
    exact (h n (hn.mono (fun _ hf => hf.1))).trans (by simp [hdz])
  exact (Nat.not_succ_le_self _) (h (d+1) ⟨x, a, b, hab, hfail a ha hd, hfail b hb hd⟩)

/-- The sum of factor depth bounds is an upper bound for the product. -/
theorem littlestone_product_sum_bound {F : ∀ i, Set (A i → B i)} {d : Fin r → ℕ}
    (h : ∀ i, LitBound (F i) (d i)) : LitBound (natProduct F) (∑ i, d i) := by
  classical
  intro n ht
  induction n generalizing F d with
  | zero => omega
  | succ n ih =>
    obtain ⟨x, a, b, hab, ha, hb⟩ := ht
    have hsplit : ∃ i, a i ≠ b i := by
      by_contra hs
      push Not at hs
      exact hab (funext hs)
    obtain ⟨i, hi⟩ := hsplit
    rw [lit_product_slice] at ha hb
    have hiPos : 0 < d i := by
      obtain ⟨f, g, hg, _⟩ := ha.nonempty
      obtain ⟨f', g', hg', _⟩ := hb.nonempty
      have ht' : LitTree (F i) 1 :=
        ⟨x i, a i, b i, hi, ⟨g i, hg i⟩, ⟨g' i, hg' i⟩⟩
      have := h i 1 ht'
      omega
    let e := Function.update d i (d i - 1)
    have hes (c : ∀ j, B j) (hc : LitBound (natSlice (F i) (x i) (c i)) (d i - 1)) :
        ∀ j, LitBound (natSlice (F j) (x j) (c j)) (e j) := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa [e] using hc
      · simpa [e, Function.update_of_ne hj] using
          (show LitBound (natSlice (F j) (x j) (c j)) (d j) from
            fun m hm => h j m (hm.mono (fun _ hf => hf.1)))
    have hsum : (∑ j, e j) < ∑ j, d j := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = i
        · subst j
          simp [e]
        · simp [e, Function.update_of_ne hj]
      · exact ⟨i, Finset.mem_univ _, by simpa [e] using Nat.sub_lt hiPos (by decide : 0 < 1)⟩
    have hdepth : n ≤ ∑ j, e j := by
      rcases factor_slice_drop (h i) hi with hc | hc
      · exact ih (hes a hc) ha
      · exact ih (hes b hc) hb
    omega

/-- The strengthened upper bound when all nonempty slices of each marked
factor have strictly smaller Littlestone dimension. -/
theorem littlestone_product_anchor_bound {F : ∀ i, Set (A i → B i)} {d : Fin r → ℕ}
    (s : Finset (Fin r)) (h : ∀ i, LitBound (F i) (d i))
    (hdrop : ∀ i ∈ s, ∀ (x : A i) (a : B i),
      (natSlice (F i) x a).Nonempty → 0 < d i ∧ LitBound (natSlice (F i) x a) (d i - 1)) :
    LitBound (natProduct F) ((∑ i, d i) - (s.card - 1)) := by
  classical
  by_cases hs : s.Nonempty
  · intro n ht
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨x, a, _, _, ha, _⟩ := ht
      rw [lit_product_slice] at ha
      obtain ⟨f, g, hg, _⟩ := ha.nonempty
      let e i := if i ∈ s then d i - 1 else d i
      have hdropi i (hi : i ∈ s) := hdrop i hi (x i) (a i) ⟨g i, hg i⟩
      have hb i : LitBound (natSlice (F i) (x i) (a i)) (e i) := by
        by_cases hi : i ∈ s
        · simpa [e, hi] using (hdropi i hi).2
        · simpa [e, hi] using (show LitBound (natSlice (F i) (x i) (a i)) (d i) from
            fun m hm => h i m (hm.mono (fun _ hf => hf.1)))
      have heq i : e i + (if i ∈ s then 1 else 0) = d i := by
        by_cases hi : i ∈ s
        · simp [e, hi, Nat.sub_add_cancel (Nat.succ_le_of_lt (hdropi i hi).1)]
        · simp [e, hi]
      have hsum : (∑ i, e i) + s.card = ∑ i, d i := by
        have hs' : (∑ i, (if i ∈ s then 1 else 0 : ℕ)) = s.card := by
          rw [Finset.sum_boole]
          simp
        rw [← hs']
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => heq i)
      have hn := littlestone_product_sum_bound hb n ha
      have hcard := hs.card_pos
      omega
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simpa [he] using littlestone_product_sum_bound h


/-- Trees in classes that agree at specified anchors can be concatenated along
the coordinate axes. -/
theorem littlestone_anchored_product_tree {F : ∀ i, Set (A i → B i)}
    (d : Fin r → ℕ) (p : ∀ i, A i) (a : ∀ i, B i)
    (anchor : ∀ i f, f ∈ F i → f (p i) = a i)
    (trees : ∀ i, LitTree (F i) (d i)) : LitTree (natProduct F) (∑ i, d i) := by
  classical
  generalize hm : (∑ i, d i) = m
  induction m using Nat.strong_induction_on generalizing F d with
  | h m ih =>
    by_cases hpos : ∃ i, 0 < d i
    · obtain ⟨i, hi⟩ := hpos
      let k := d i - 1
      have hdi : d i = k + 1 := by omega
      have hroot := trees i
      rw [hdi] at hroot
      obtain ⟨p', y, z, hyz, htY, htZ⟩ := hroot
      let e := Function.update d i k
      have hsum : (∑ j, e j) + 1 = m := by
        calc
          (∑ j, e j) + 1 = ∑ j, (e j + if j = i then 1 else 0) := by
            rw [Finset.sum_add_distrib]
            simp
          _ = ∑ j, d j := Finset.sum_congr rfl (fun j _ => by
            by_cases hj : j = i
            · subst j
              simpa [e] using hdi.symm
            · simp [e, hj])
          _ = m := hm
      let q := Function.update p i p'
      let label (b : B i) := Function.update a i b
      have hchild (b : B i) (ht : LitTree (natSlice (F i) p' b) k) :
          LitTree (natSlice (natProduct F) q (label b)) (∑ j, e j) := by
        rw [lit_product_slice]
        have hslice (j : Fin r) (hj : j ≠ i) :
            natSlice (F j) (q j) (label b j) = F j := by
          ext f
          simp only [q, label, Function.update_of_ne hj]
          exact ⟨fun hf => hf.1, fun hf => ⟨hf, anchor j f hf⟩⟩
        apply ih _ (by omega) e
        · intro j f hf
          exact anchor j f hf.1
        · intro j
          by_cases hj : j = i
          · subst j
            simpa [q, label, e] using ht
          · simpa [hslice j hj, e, Function.update_of_ne hj] using trees j
        · rfl
      rw [← hsum]
      exact ⟨q, label y, label z,
        fun h => hyz (by simpa [label] using congrFun h i), hchild y htY, hchild z htZ⟩
    · push Not at hpos
      have hz j : d j = 0 := Nat.eq_zero_of_le_zero (hpos j)
      have hm0 : m = 0 := by simpa [hz] using hm.symm
      rw [hm0]
      choose g hg using fun j => (trees j).nonempty
      exact ⟨fun x j => g j (x j), g, hg, fun _ _ => rfl⟩


/-- Factors whose maximal trees need a first query can synchronize that query,
then concatenate their branch trees with the anchored factors. -/
theorem littlestone_split_product_tree {F : ∀ i, Set (A i → B i)} {d : Fin r → ℕ}
    (s : Finset (Fin r)) (hs : s.Nonempty) (hpos : ∀ i ∈ s, 0 < d i)
    (trees : ∀ i, LitTree (F i) (d i))
    (hfull : ∀ i ∉ s, ∃ x y, LitTree (natSlice (F i) x y) (d i)) :
    LitTree (natProduct F) ((∑ i, d i) - (s.card - 1)) := by
  classical
  let e (i : Fin r) := if i ∈ s then d i - 1 else d i
  have hoptions (i : Fin r) : ∃ (p : A i) (y z : B i),
      (i ∈ s → y ≠ z) ∧ LitTree (natSlice (F i) p y) (e i) ∧
        LitTree (natSlice (F i) p z) (e i) := by
    by_cases hi : i ∈ s
    · have ht := trees i
      have hd : d i = e i + 1 := by
        simp [e, hi, Nat.sub_add_cancel (Nat.succ_le_of_lt (hpos i hi))]
      rw [hd] at ht
      obtain ⟨p, y, z, hne, hy, hz⟩ := ht
      exact ⟨p, y, z, fun _ => hne, hy, hz⟩
    · obtain ⟨p, y, ht⟩ := hfull i hi
      have he : e i = d i := by simp [e, hi]
      rw [← he] at ht
      exact ⟨p, y, y, fun hf => (hi hf).elim, ht, ht⟩
  choose p y z hne hy hz using hoptions
  have hleft := littlestone_anchored_product_tree e p y (fun _ _ hf => hf.2) hy
  have hright := littlestone_anchored_product_tree e p z (fun _ _ hf => hf.2) hz
  have hsum : (∑ i, e i) + s.card = ∑ i, d i := by
    have hc : (∑ i, (if i ∈ s then 1 else 0 : ℕ)) = s.card := by
      rw [Finset.sum_boole]
      simp
    rw [← hc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp [e, hi, Nat.sub_add_cancel (Nat.succ_le_of_lt (hpos i hi))]
    · simp [e, hi]
  have hsize : (∑ i, d i) - (s.card - 1) = (∑ i, e i) + 1 := by
    have := hs.card_pos
    omega
  rw [hsize]
  use p, y, z
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hs
    exact fun heq => hne i hi (congrFun heq i)
  · rw [lit_product_slice]
    exact hleft
  · rw [lit_product_slice]
    exact hright

/-- The factors with no anchored tree of their full finite Littlestone depth. -/
noncomputable def littlestoneDroppingFactors (F : ∀ i, Set (A i → B i)) (d : Fin r → ℕ) :
    Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun i => ¬∃ x y, LitTree (natSlice (F i) x y) (d i)

/-- Exact Littlestone direct sum for nonempty domains and finite marginal dimensions. -/
theorem littlestone_product_exact {F : ∀ i, Set (A i → B i)} {d : Fin r → ℕ}
    (p₀ : ∀ i, A i) (h : ∀ i, HasLittlestoneDim (F i) (d i)) :
    HasLittlestoneDim (natProduct F)
      ((∑ i, d i) - ((littlestoneDroppingFactors F d).card - 1)) := by
  classical
  let s := littlestoneDroppingFactors F d
  have hmem i : i ∈ s ↔ ¬∃ x y, LitTree (natSlice (F i) x y) (d i) := by
    simp [s, littlestoneDroppingFactors]
  have hfull i (hi : i ∉ s) : ∃ x y, LitTree (natSlice (F i) x y) (d i) :=
    Classical.byContradiction (fun hn => hi ((hmem i).2 hn))
  have hpos i (hi : i ∈ s) : 0 < d i := by
    by_contra hz
    have hd : d i = 0 := Nat.eq_zero_of_not_pos hz
    obtain ⟨f, hf⟩ := (h i).1.nonempty
    apply (hmem i).1 hi
    exact ⟨p₀ i, f (p₀ i), by rw [hd]; exact ⟨f, hf, rfl⟩⟩
  refine ⟨?_, littlestone_product_anchor_bound s (fun i => (h i).2) ?_⟩
  · by_cases hs : s.Nonempty
    · exact littlestone_split_product_tree s hs hpos (fun i => (h i).1) hfull
    · have hs₀ : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      change LitTree (natProduct F) ((∑ i, d i) - (s.card - 1))
      simp only [hs₀, Finset.card_empty, Nat.zero_sub, Nat.sub_zero]
      choose p a ht using fun i => hfull i (by simp [hs₀])
      exact (littlestone_anchored_product_tree d p a (fun _ _ hf => hf.2) ht).mono
        (fun _ hf => ⟨_, fun j => (hf.choose_spec.1 j).1, hf.choose_spec.2⟩)
  · intro i hi x a _
    refine ⟨hpos i hi, fun n hn => ?_⟩
    by_contra hn'
    exact (hmem i).1 hi ⟨x, a, hn.truncate (by omega)⟩


/-- A single factor tree embeds at its full depth, so an unbounded marginal
Littlestone dimension gives an unbounded product dimension. -/
theorem littlestone_marginal_tree {F : ∀ i, Set (A i → B i)} {i : Fin r}
    {n : ℕ} (h : LitTree (F i) n) (p : ∀ j, A j) (hn : ∀ j, (F j).Nonempty) :
    LitTree (natProduct F) n := by
  classical
  choose g hg using hn
  cases n with
  | zero => exact ⟨fun x j => g j (x j), g, hg, fun _ _ => rfl⟩
  | succ n =>
    let d (j : Fin r) := if j = i then n + 1 else 0
    have hpos : ∀ j ∈ ({i} : Finset (Fin r)), 0 < d j := by
      intro j hj
      have he := Finset.mem_singleton.mp hj
      simp [d, he]
    have trees (j : Fin r) : LitTree (F j) (d j) := by
      by_cases hj : j = i
      · subst j
        simpa [d] using h
      · simpa [d, hj] using (show LitTree (F j) 0 from ⟨g j, hg j⟩)
    have hfull (j : Fin r) (hj : j ∉ ({i} : Finset (Fin r))) :
        ∃ x y, LitTree (natSlice (F j) x y) (d j) := by
      refine ⟨p j, g j (p j), ?_⟩
      have hne : j ≠ i := by simpa using hj
      have hzero : d j = 0 := by simp [d, hne]
      rw [hzero]
      exact ⟨g j, hg j, rfl⟩
    simpa [d] using littlestone_split_product_tree {i} (Finset.singleton_nonempty i)
      hpos trees hfull

end LeanPapers.DirectSums
