import LeanPapers.DirectSums.DSFiberProduct
import LeanPapers.DirectSums.Risk.PAC
import Mathlib.Combinatorics.Hall.Finite

/-! Deterministic one-inclusion prediction from the strict fiber density bound. -/

open scoped BigOperators
open Set

noncomputable section

namespace LeanPapers.DirectSums.Risk

open scoped Classical in
private theorem directionExcess_add_card {Y : Type*} {n : ℕ}
    (V : Finset (Fin (n + 1) → Y)) (i : Fin (n + 1)) :
    DS.directionExcess V i 1 + (V.image (DS.deleteCoord i)).card = V.card := by
  classical
  rw [DS.directionExcess]
  nth_rw 1 [Finset.card_eq_sum_ones (V.image (DS.deleteCoord i))]
  rw [← Finset.sum_add_distrib, Finset.card_eq_sum_card_image (DS.deleteCoord i) V]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hne : (DS.deletionFiber V i (DS.deleteCoord i x)).Nonempty :=
    ⟨x, DS.mem_deletionFiber.mpr ⟨hx, rfl⟩⟩
  have hfiber : DS.deletionFiber V i (DS.deleteCoord i x) =
      V.filter (fun a => DS.deleteCoord i a = DS.deleteCoord i x) := by
    ext a
    simp only [DS.mem_deletionFiber, Finset.mem_filter]
  have hpos := Finset.card_pos.mpr hne
  rw [← hfiber]
  omega

open scoped Classical in
private theorem substantially_many_edges {Y : Type*} {n d : ℕ}
    (V : Finset (Fin (n + 1) → Y)) (hV : DS.AtMost (↑V : Set (Fin (n + 1) → Y)) 1 d) :
    (n + 1 - d) * V.card ≤ ∑ i, (V.image (DS.deleteCoord i)).card := by
  classical
  by_cases hn : V.Nonempty
  · have hbound := (DS.strict_fiber_bound V hn (by decide : 0 < 1) hV).trans
      (Nat.mul_le_mul_left d (Nat.sub_le V.card 1))
    have hcard : (∑ i : Fin (n + 1), (DS.directionExcess V i 1 + (V.image (DS.deleteCoord i)).card)) =
        ∑ _ : Fin (n + 1), V.card := Finset.sum_congr rfl (fun i _ => directionExcess_add_card V i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hcard
    change (∑ i, DS.directionExcess V i 1) + (∑ i, (V.image (DS.deleteCoord i)).card) = (n + 1) * V.card at hcard
    rw [Nat.sub_mul]
    omega
  · have hempty : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hempty]

set_option maxHeartbeats 800000 in
open scoped Classical in
/-- For a finite trace, a single deterministic orientation predicts all but at most `d`
of the hidden coordinates on every realizable row. -/
theorem exists_oneInclusion {Y : Type*} [Nonempty Y] {n d : ℕ}
    (V : Finset (Fin (n + 1) → Y)) (hV : DS.AtMost (↑V : Set (Fin (n + 1) → Y)) 1 d) :
    ∃ predict : Fin (n + 1) → (Fin n → Y) → Y,
      ∀ a ∈ V, ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun i => predict i (DS.deleteCoord i a) ≠ a i)).card ≤ d := by
  classical
  let k := n + 1 - d
  let Slot := ↥V × Fin k
  let Edge := Σ _ : Fin (n + 1), Fin n → Y
  let incident (a : Fin (n + 1) → Y) (i : Fin (n + 1)) : Edge := ⟨i, DS.deleteCoord i a⟩
  let choices (s : Slot) : Finset Edge := Finset.univ.image (incident s.1.val)
  have hall (S : Finset Slot) : S.card ≤ (S.biUnion choices).card := by
    let P := S.image (fun s => s.1.val)
    have hPV : DS.AtMost (↑P : Set (Fin (n + 1) → Y)) 1 d := by
      intro m hm
      apply hV m (hm.mono ?_)
      intro x hx
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
      exact s.1.property
    have hslots : S.card ≤ P.card * k := by
      have h := Finset.card_le_card_of_injOn (s := S) (t := P.product Finset.univ)
        (fun s => (s.1.val, s.2)) (by
          intro s hs
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs, Finset.mem_univ _⟩) (by
          intro s _ t _ h
          exact Prod.ext (Subtype.ext (congrArg (fun p : (Fin (n + 1) → Y) × Fin k => p.1) h))
            (congrArg (fun p : (Fin (n + 1) → Y) × Fin k => p.2) h))
      rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have he : S.biUnion choices = Finset.univ.sigma (fun i : Fin (n + 1) => P.image (DS.deleteCoord i)) := by
      ext e
      constructor
      · intro he
        obtain ⟨s, hs, hh⟩ := Finset.mem_biUnion.mp he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hs)⟩
      · intro he
        rcases e with ⟨i, y⟩
        obtain ⟨_, hy⟩ := Finset.mem_sigma.mp he
        obtain ⟨a, ha, hya⟩ := Finset.mem_image.mp hy
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
          simp only [incident, hya]⟩⟩
    rw [he, Finset.card_sigma]
    exact hslots.trans (by simpa only [mul_comm P.card k] using substantially_many_edges P hPV)
  obtain ⟨matchEdge, hmatch, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  let predict (i : Fin (n + 1)) (z : Fin n → Y) : Y :=
    if h : ∃ s, matchEdge s = ⟨i, z⟩ then h.choose.1.val i else Classical.choice ‹Nonempty Y›
  refine ⟨predict, ?_⟩
  intro a ha
  let row : ↥V := ⟨a, ha⟩
  let direction (j : Fin k) := (matchEdge (row, j)).1
  have hedge (j : Fin k) : ∃ i, matchEdge (row, j) = incident a i := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hmem (row, j))
    exact ⟨i, hi.symm⟩
  have hdir (j : Fin k) : matchEdge (row, j) = incident a (direction j) := by
    obtain ⟨i, hi⟩ := hedge j
    rw [show direction j = i from congrArg Sigma.fst hi, hi]
  have hdirInj : Function.Injective direction := by
    intro j j' hj
    have he : matchEdge (row, j) = matchEdge (row, j') := by rw [hdir j, hdir j', hj]
    exact congrArg (fun s : Slot => s.2) (hmatch he)
  have hgood (j : Fin k) : predict (direction j) (DS.deleteCoord (direction j) a) = a (direction j) := by
    unfold predict
    split
    · rename_i h
      have hc := hmatch (h.choose_spec.trans (hdir j).symm)
      exact congrArg (fun s : Slot => s.1.val (direction j)) hc
    · rename_i h
      exact (h ⟨(row, j), hdir j⟩).elim
  have hwin : k ≤ ((Finset.univ : Finset (Fin (n + 1))).filter
      (fun i => predict i (DS.deleteCoord i a) = a i)).card := by
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k)))
      (t := Finset.univ.filter (fun i => predict i (DS.deleteCoord i a) = a i)) direction
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood j⟩) hdirInj.injOn
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hpart := (Finset.univ : Finset (Fin (n + 1))).card_filter_add_card_filter_not
    (fun i => predict i (DS.deleteCoord i a) = a i)
  simp only [Finset.card_univ, Fintype.card_fin, ne_eq] at hpart ⊢
  dsimp [k] at hwin
  omega

open scoped Classical in
private theorem exists_supportRule {X Y : Type*} [Fintype Y] [Nonempty Y]
    {H : Set (X → Y)} {d : ℕ} (hD : DS.AtMost H 1 d) (S : Finset X) :
    ∃ B : X → (X → Y) → Y,
      (∀ x ∈ S, ∀ f g, (∀ z ∈ S, z ≠ x → f z = g z) → B x f = B x g) ∧
      ∀ f ∈ H, (S.filter (fun x => B x f ≠ f x)).card ≤ d := by
  classical
  by_cases hS : S.Nonempty
  · let k := S.card - 1
    have hk : k + 1 = Fintype.card ↥S := by
      rw [Fintype.card_coe]
      have hp := Finset.card_pos.mpr hS
      dsimp [k]
      omega
    let e : Fin (k + 1) ≃ ↥S := (finCongr hk).trans (Fintype.equivFin ↥S).symm
    let p (j : Fin (k + 1)) : X := (e j).val
    let V := Finset.univ.filter (fun a : Fin (k + 1) → Y => ∃ f ∈ H, a = f ∘ p)
    have hV : DS.AtMost (↑V : Set (Fin (k + 1) → Y)) 1 d :=
      DS.atMost_of_indexed_trace 1 d (by decide) hD p (fun a ha => (Finset.mem_filter.mp ha).2)
    obtain ⟨predict, hpred⟩ := exists_oneInclusion V hV
    let B (x : X) (f : X → Y) : Y :=
      if hx : x ∈ S then predict (e.symm ⟨x, hx⟩) (DS.deleteCoord (e.symm ⟨x, hx⟩) (f ∘ p))
      else Classical.choice ‹Nonempty Y›
    refine ⟨B, ?_, ?_⟩
    · intro x hx f g hfg
      simp only [B, dif_pos hx]
      congr 1
      funext j
      apply hfg _ (e _).property
      intro h
      have he : e ((e.symm ⟨x, hx⟩).succAbove j) = ⟨x, hx⟩ := Subtype.ext h
      have hh : (e.symm ⟨x, hx⟩).succAbove j = e.symm ⟨x, hx⟩ := by
        apply e.injective
        simpa only [Equiv.apply_symm_apply] using he
      exact Fin.succAbove_ne _ _ hh
    · intro f hf
      have hrow : f ∘ p ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, rfl⟩
      let target := (Finset.univ : Finset (Fin (k + 1))).filter
        (fun i => predict i (DS.deleteCoord i (f ∘ p)) ≠ (f ∘ p) i)
      have ht : target.card ≤ d := hpred _ hrow
      let idx (x : X) : Fin (k + 1) := if hx : x ∈ S then e.symm ⟨x, hx⟩ else 0
      refine (Finset.card_le_card_of_injOn (t := target) idx ?_ ?_).trans ht
      · intro x hx
        obtain ⟨hM, hbad⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [target, B, idx, dif_pos hM, p, Function.comp_def] using hbad
      · intro x hx y hy he
        obtain ⟨hXS, _⟩ := Finset.mem_filter.mp hx
        obtain ⟨hYS, _⟩ := Finset.mem_filter.mp hy
        have heq : e.symm ⟨x, hXS⟩ = e.symm ⟨y, hYS⟩ := by simpa [idx, hXS, hYS] using he
        exact congrArg Subtype.val (e.symm.injective heq)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    refine ⟨fun _ _ => Classical.choice ‹Nonempty Y›, ?_, fun _ _ => by simp [he]⟩
    intro x hx
    simp [he] at hx

def omitExample {X Y : Type*} {n : ℕ} (xs : Fin (n + 1) → X) (f : X → Y)
    (i : Fin (n + 1)) : LabeledSample X Y n := fun j => (xs (i.succAbove j), f (xs (i.succAbove j)))

open scoped Classical in
/-- On labels generated by a fixed function, the learner uses only the set of observed inputs. -/
def sampleSupportInvariant {X Y : Type*} {n : ℕ} (A : Learner X Y n) : Prop :=
  ∀ (xs ys : Fin n → X) (f : X → Y), Finset.univ.image xs = Finset.univ.image ys →
    A (fun i => (xs i, f (xs i))) = A (fun i => (ys i, f (ys i)))

open scoped Classical in
/-- The leave-one-out rule may use a different concept class for each unlabeled support. -/
theorem exists_indexed_leaveOneOut_learner_invariant {X Y : Type*} [Fintype Y] [Nonempty Y]
    {H : Finset X → Set (X → Y)} {d : ℕ} (hD : ∀ S, DS.AtMost (H S) 1 d) (n : ℕ) :
    ∃ A : Learner X Y n, sampleSupportInvariant A ∧
      ∀ xs : Fin (n + 1) → X, ∀ f ∈ H (Finset.univ.image xs),
        (∑ i, error (A (omitExample xs f i) (xs i)) (f (xs i))) ≤ d := by
  classical
  choose B hBinvariant hBerr using (fun S : Finset X => exists_supportRule (hD S) S)
  let observed (s : LabeledSample X Y n) : X → Y := fun z =>
    if h : ∃ i, (s i).1 = z then (s h.choose).2 else Classical.choice ‹Nonempty Y›
  let support (s : LabeledSample X Y n) (x : X) := insert x (Finset.univ.image (fun i => (s i).1))
  let A : Learner X Y n := fun s x => if h : ∃ i, (s i).1 = x then (s h.choose).2
    else B (support s x) x (observed s)
  have hInvariant : sampleSupportInvariant A := by
    intro xs ys f hxy
    let s : LabeledSample X Y n := fun i => (xs i, f (xs i))
    let t : LabeledSample X Y n := fun i => (ys i, f (ys i))
    have hseen (x : X) : (∃ i, (s i).1 = x) ↔ ∃ i, (t i).1 = x := by
      change (∃ i, xs i = x) ↔ ∃ i, ys i = x
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using
        Iff.of_eq (congrArg (fun S : Finset X => x ∈ S) hxy)
    have heq {x : X} (hs : ∃ i, (s i).1 = x) (ht : ∃ i, (t i).1 = x) :
        (s hs.choose).2 = (t ht.choose).2 := congrArg f (hs.choose_spec.trans ht.choose_spec.symm)
    have ho : observed s = observed t := by
      funext x
      by_cases hs : ∃ i, (s i).1 = x
      · have ht := (hseen x).mp hs
        simpa only [observed, dif_pos hs, dif_pos ht] using heq hs ht
      · have ht := fun h => hs ((hseen x).mpr h)
        simp only [observed, dif_neg hs, dif_neg ht]
    change A s = A t
    funext x
    by_cases hs : ∃ i, (s i).1 = x
    · have ht := (hseen x).mp hs
      simpa only [A, dif_pos hs, dif_pos ht] using heq hs ht
    · have ht := fun h => hs ((hseen x).mpr h)
      have he : support s x = support t x := congrArg (insert x) hxy
      simp only [A, dif_neg hs, dif_neg ht, he, ho]
  refine ⟨A, hInvariant, ?_⟩
  intro xs f hf
  let S := Finset.univ.image xs
  let Bad := (Finset.univ : Finset (Fin (n + 1))).filter
    (fun i => A (omitExample xs f i) (xs i) ≠ f (xs i))
  have hbad (i : Fin (n + 1)) (hi : i ∈ Bad) : ¬ ∃ j : Fin n, xs (i.succAbove j) = xs i := by
    intro h
    apply (Finset.mem_filter.mp hi).2
    unfold A
    split
    · rename_i hv
      exact congrArg f hv.choose_spec
    · rename_i hv
      exact (hv h).elim
  have hsupport (i : Fin (n + 1)) : support (omitExample xs f i) (xs i) = S := by
    ext z
    simp only [support, S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨i.succAbove j, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · left
        rw [hj]
      · right
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
        exact ⟨k, congrArg xs hk⟩
  have hpred (i : Fin (n + 1)) (hi : i ∈ Bad) :
      A (omitExample xs f i) (xs i) = B S (xs i) f := by
    have hn : ¬ ∃ j, (omitExample xs f i j).1 = xs i := hbad i hi
    simp only [A, dif_neg hn, hsupport]
    refine hBinvariant S (xs i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _ _ ?_
    intro z hz hzx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz
    have hj' : j ≠ i := fun he => hzx (hj.symm.trans (congrArg xs he))
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj'
    have ho : ∃ j, (omitExample xs f i j).1 = z := ⟨k, (congrArg xs hk).trans hj⟩
    simp only [observed, dif_pos ho]
    exact congrArg f ho.choose_spec
  have hcard : Bad.card ≤ d := by
    refine (Finset.card_le_card_of_injOn (s := Bad) (t := S.filter (fun x => B S x f ≠ f x))
      xs ?_ ?_).trans (hBerr S f hf)
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [← hpred i hi]
      exact (Finset.mem_filter.mp hi).2
    · intro i hi j _ he
      by_contra! hne
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      exact hbad i hi ⟨k, (congrArg xs hk).trans he.symm⟩
  have heq : (∑ i, error (A (omitExample xs f i) (xs i)) (f (xs i))) = (Bad.card : ℝ) := by
    simp only [error, Bad, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : A (omitExample xs f i) (xs i) = f (xs i) <;> simp [he]
  rw [heq]
  exact_mod_cast hcard

open scoped Classical in
theorem exists_indexed_leaveOneOut_learner {X Y : Type*} [Fintype Y] [Nonempty Y]
    {H : Finset X → Set (X → Y)} {d : ℕ} (hD : ∀ S, DS.AtMost (H S) 1 d) (n : ℕ) :
    ∃ A : Learner X Y n,
      ∀ xs : Fin (n + 1) → X, ∀ f ∈ H (Finset.univ.image xs),
        (∑ i, error (A (omitExample xs f i) (xs i)) (f (xs i))) ≤ d := by
  obtain ⟨A, _, hA⟩ := exists_indexed_leaveOneOut_learner_invariant hD n
  exact ⟨A, hA⟩

/-- A single deterministic learner makes at most `d` leave-one-out errors on every
realizable indexed sample, including samples with repeated input points. -/
theorem exists_leaveOneOut_learner {X Y : Type*} [Fintype Y] [Nonempty Y]
    {H : Set (X → Y)} {d : ℕ} (hD : DS.AtMost H 1 d) (n : ℕ) :
    ∃ A : Learner X Y n,
      ∀ xs : Fin (n + 1) → X, ∀ f ∈ H, (∑ i, error (A (omitExample xs f i) (xs i)) (f (xs i))) ≤ d :=
  exists_indexed_leaveOneOut_learner (H := fun _ => H) (fun _ => hD) n

theorem expected_omit_loss {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (p : Law X) (f : X → Y) (A : Learner X Y n) (i : Fin (n + 1)) :
    (Law.pi (fun _ : Fin (n + 1) => p)).expect (fun xs => error (A (omitExample xs f i) (xs i)) (f (xs i))) =
      realizableLoss p f A := by
  let e : (Fin (n + 1) → X) ≃ (Fin n → X) × X :=
    { toFun := fun xs => (i.removeNth xs, xs i)
      invFun := fun z => i.insertNth z.2 z.1
      left_inv := fun xs => Fin.insertNth_self_removeNth i xs
      right_inv := by
        rintro ⟨s, x⟩
        change (i.removeNth (@Fin.insertNth n (fun _ => X) i x s),
          @Fin.insertNth n (fun _ => X) i x s i) = (s, x)
        rw [Fin.removeNth_insertNth, Fin.insertNth_apply_same] }
  let ℓ (s : Fin n → X) (x : X) := error (A (fun j => (s j, f (s j))) x) (f x)
  rw [realizableLoss_eq]
  unfold Law.expect
  calc
    _ = ∑ z : (Fin n → X) × X, ((∏ j, p.mass (z.1 j)) * p.mass z.2) * ℓ z.1 z.2 := by
      apply Fintype.sum_equiv e
      intro xs
      change (∏ j, p.mass (xs j)) * ℓ (fun j => xs (i.succAbove j)) (xs i) = _
      rw [Fin.prod_univ_succAbove _ i]
      change (p.mass (xs i) * (∏ j : Fin n, p.mass (xs (i.succAbove j)))) * ℓ _ (xs i) =
        ((∏ j : Fin n, p.mass (xs (i.succAbove j))) * p.mass (xs i)) * ℓ _ (xs i)
      rw [mul_comm (p.mass (xs i))]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, ← Finset.mul_sum, Law.pi, ℓ]

/-- One deterministic learner attains the distribution-free one-inclusion bound. -/
theorem exists_realizableLearner_le_ds_div_succ {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty Y] {H : Set (X → Y)} {d : ℕ} (hD : DS.AtMost H 1 d) (n : ℕ) :
    ∃ A : Learner X Y n, ∀ p : Law X, ∀ f ∈ H, realizableLoss p f A ≤ (d : ℝ) / ((n : ℝ) + 1) := by
  obtain ⟨A, hA⟩ := exists_leaveOneOut_learner hD n
  refine ⟨A, fun p f hf => ?_⟩
  have he := (Law.pi (fun _ : Fin (n + 1) => p)).expect_mono (fun xs => hA xs f hf)
  rw [Law.expect_sum, Law.expect_const] at he
  simp_rw [expected_omit_loss, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
  simpa [Nat.cast_add, mul_comm] using he

/-- Deterministic one-inclusion yields the sharp finite-discrete realizable risk
upper bound, with only the DS-dimension bound as its learning-theoretic hypothesis. -/
theorem distributionFreeRealizableRisk_le_ds_div_succ {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {H : Set (X → Y)} (hH : H.Nonempty) {d : ℕ} (hD : DS.AtMost H 1 d) (n : ℕ) :
    distributionFreeRealizableRisk H n ≤ (d : ℝ) / ((n : ℝ) + 1) := by
  unfold distributionFreeRealizableRisk
  apply csInf_le
  · obtain ⟨f, hf⟩ := hH
    let p := Law.point (Classical.choice ‹Nonempty X›)
    refine ⟨0, ?_⟩
    rintro _ ⟨B, hB⟩
    refine le_trans ?_ (hB p f hf)
    rw [realizableLoss_eq]
    exact (Law.pi (fun _ : Fin n => p)).expect_nonneg _ fun _ => p.expect_nonneg _ fun _ => error_nonneg _ _
  · exact exists_realizableLearner_le_ds_div_succ hD n

end LeanPapers.DirectSums.Risk
