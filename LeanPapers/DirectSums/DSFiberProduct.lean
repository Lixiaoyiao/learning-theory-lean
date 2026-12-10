import LeanPapers.DirectSums.DSFiberBound
import LeanPapers.DirectSums.SixCycles
import Mathlib.Tactic.Linarith

/-! Ordinary DS product bounds from the strict directional fiber bound. -/

namespace LeanPapers.DirectSums.DS
open scoped BigOperators

variable {I X Y Z L : Type*}

/-- Rank on a finite projected trace cannot exceed the rank of its source class,
even if the indexed queries contain repetitions. -/
theorem atMost_of_indexed_trace {F : Set (X → Y)} {s : Finset (I → Y)}
    (q a : ℕ) (hq : 0 < q) (hF : AtMost F q a) (p : I → X)
    (hrep : ∀ v ∈ s, ∃ f ∈ F, v = f ∘ p) :
    AtMost (↑s : Set (I → Y)) q a := by
  intro m hm
  obtain ⟨x, rows, cube, hrows⟩ := hm
  have repr (v : Fin m → Y) (hv : v ∈ rows) :
      ∃ f ∈ F, ∀ j, v j = f (p (x j)) := by
    obtain ⟨u, hu, huv⟩ := hrows v hv
    obtain ⟨f, hf, rfl⟩ := hrep u hu
    exact ⟨f, hf, huv⟩
  have hi : Function.Injective (p ∘ x) := by
    intro i j eq
    by_contra hne
    obtain ⟨v, hv⟩ := cube.nonempty
    obtain ⟨w, hw, hw', hsame⟩ := (cube_one_iff.mp
      (cube.lowerRank (by omega : 1 ≤ q))).2 v hv i
    obtain ⟨fw, _, hfw⟩ := repr w hw
    obtain ⟨fv, _, hfv⟩ := repr v hv
    apply hw'
    apply eq_of_sameOff_of_eq hsame
    rw [hfw, hfv]
    change p (x i) = p (x j) at eq
    rw [eq, ← hfw, ← hfv]
    exact hsame j (fun he => hne he.symm)
  exact hF m ⟨⟨p ∘ x, hi⟩, rows, cube, repr⟩

/-- The directions in which an ordinary DS trace row can move. -/
noncomputable def activeDirections [Fintype I] (V : Finset (I → Y)) (x : I → Y) :
    Finset I := Finset.univ.filter (fun i => 1 < (directionFiber V i x).card)

private theorem directionFiber_eq_deletionFiber {n : ℕ} (V : Finset (Fin (n + 1) → Y))
    (i : Fin (n + 1)) (x : Fin (n + 1) → Y) :
    directionFiber V i x = deletionFiber V i (deleteCoord i x) := by
  classical
  simp only [directionFiber, deletionFiber, deleteCoord_eq_iff]

theorem exists_low_activity_row {n a : ℕ} {V : Finset (Fin (n + 1) → Y)}
    (hn : V.Nonempty) (ha : 0 < a) (hV : AtMost (↑V : Set (Fin (n + 1) → Y)) 1 a) :
    ∃ x ∈ V, (activeDirections V x).card ≤ 2 * a - 1 := by
  classical
  have hFiber := strict_fiber_bound V hn (by decide : 0 < 1) hV
  have htotal : (∑ x ∈ V, (activeDirections V x).card) ≤
      2 * (∑ i, directionExcess V i 1) := by
    have hcounts : (∑ x ∈ V, (activeDirections V x).card) =
        ∑ x ∈ V, ∑ i, (if 1 < (directionFiber V i x).card then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [activeDirections, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hcounts, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let U := V.image (deleteCoord i)
    let A (z : Fin n → Y) := (deletionFiber V i z).card
    have hgroup :
        (∑ x ∈ V, if 1 < (directionFiber V i x).card then 1 else 0 : ℕ) =
          ∑ z ∈ U, if 1 < A z then A z else 0 := by
      simp only [directionFiber_eq_deletionFiber]
      rw [← Finset.sum_fiberwise_of_maps_to (t := U)
        (fun x hx => Finset.mem_image_of_mem (deleteCoord i) hx)]
      apply Finset.sum_congr rfl
      intro z _
      change (∑ x ∈ deletionFiber V i z, if 1 < A (deleteCoord i x) then 1 else 0) = _
      have hi : (∑ x ∈ deletionFiber V i z, if 1 < A (deleteCoord i x) then 1 else 0) =
          ∑ _x ∈ deletionFiber V i z, if 1 < A z then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(mem_deletionFiber.mp hx).2]
      rw [hi]
      by_cases hA : 1 < A z <;> simp [hA, A]
    rw [hgroup, directionExcess, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : 1 < A z
    · simp only [hz, if_true]
      change A z ≤ 2 * (A z - 1)
      omega
    · simp [hz]
  by_contra! hall
  have hlower : V.card * (2 * a) ≤ ∑ x ∈ V, (activeDirections V x).card := by
    calc
      _ = ∑ _x ∈ V, 2 * a := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by have := hall x hx; omega)
  have hbad := hlower.trans (htotal.trans (Nat.mul_le_mul_left 2 hFiber))
  have hsize : V.card = (V.card - 1) + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr hn)).symm
  have heq : V.card * (2 * a) = 2 * (a * (V.card - 1)) + 2 * a := by
    conv_lhs => rw [hsize]
    ring
  rw [heq] at hbad
  omega

/-- The first asymmetric ordinary DS upper bound from Theorem 6.2. -/
theorem ordinary_product_bound_left {F : Set (X → Y)} {G : Set (Z → L)}
    {a b : ℕ} (ha : 0 < a) (hF : AtMost F 1 a) (hG : AtMost G 1 b) :
    AtMost (product F G) 1 (2 * a + b - 1) := by
  classical
  intro m hm
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨x, rows, hc, hrep⟩ := hm
    let proj (v : Fin (n + 1) → Y × L) (i : Fin (n + 1)) : Y := (v i).1
    let V := rows.image proj
    have hproj : ∀ v ∈ V, ∃ f ∈ F, v = f ∘ (Prod.fst ∘ x) := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨_, ⟨f, hf, g, hg, rfl⟩, hfit⟩ := hrep w hw
      exact ⟨f, hf, funext fun i => congrArg Prod.fst (hfit i)⟩
    have hV : AtMost (↑V : Set (Fin (n + 1) → Y)) 1 a :=
      atMost_of_indexed_trace 1 a (by decide) hF _ hproj
    obtain ⟨v, hv, hact⟩ := exists_low_activity_row (hc.nonempty.image proj) ha hV
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    let D := Finset.univ \ activeDirections V (proj w)
    let e : ↥D ≃ Fin D.card := Fintype.equivFinOfCardEq (Fintype.card_coe D)
    let s : Fin D.card ↪ Fin (n + 1) :=
      e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    have hfix : ∀ u ∈ rows, ∀ v ∈ rows, (∀ j, (u j).1 = (w j).1) →
        ∀ j, SameOff (s j) v u → (v (s j)).1 = (u (s j)).1 := by
      intro u hu v hv huw j hj
      by_contra hj'
      have heq : proj u = proj w := funext huw
      have h₁ : proj u ∈ directionFiber V (s j) (proj w) := by
        classical
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hu, ?_⟩
        rw [heq]
        exact fun _ _ => rfl
      have h₂ : proj v ∈ directionFiber V (s j) (proj w) := by
        classical
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hv,
          fun i hi => (congrArg Prod.fst (hj i hi)).trans (huw i)⟩
      have hne : proj u ≠ proj v := fun he => hj' (congrFun he (s j)).symm
      have hcard := Finset.one_lt_card.mpr ⟨_, h₁, _, h₂, hne⟩
      have hjD := (e.symm j).property
      exact (Finset.mem_sdiff.mp hjD).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩)
    have hW := SixCycles.second_on_fixed_directions (by decide : 1 ≤ 1) hc hrep hw s hfix
    change (activeDirections V (proj w)).card ≤ 2 * a - 1 at hact
    have hsize : D.card ≤ b := hG _ hW
    have hDcard : D.card = n + 1 - (activeDirections V (proj w)).card := by
      simp [D, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega

/-- The two strict-density ordinary DS upper bounds. -/
theorem ordinary_product_bound {F : Set (X → Y)} {G : Set (Z → L)}
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hF : AtMost F 1 a) (hG : AtMost G 1 b) :
    AtMost (product F G) 1 (min (2 * a + b - 1) (a + 2 * b - 1)) := by
  intro m hm
  refine le_min (ordinary_product_bound_left ha hF hG m hm) ?_
  simpa [Nat.add_comm a] using ordinary_product_bound_left hb hG hF m hm.swap

end LeanPapers.DirectSums.DS


