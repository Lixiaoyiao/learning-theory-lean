import LeanPapers.DirectSums.DS
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic

/-!
# Polynomial interpolation on finite DS traces

Directional fibers are the preimages of the coordinate deletion maps.
Well-chosen coordinate monomials span all functions on a finite trace.
-/

namespace LeanPapers.DirectSums.DS

open scoped BigOperators

variable {Y : Type*}

/-- Delete a single coordinate of an indexed row. -/
def deleteCoord {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → Y) : Fin n → Y :=
  x ∘ i.succAbove

theorem deleteCoord_eq_iff {n : ℕ} (i : Fin (n + 1)) (x y : Fin (n + 1) → Y) :
    deleteCoord i x = deleteCoord i y ↔ SameOff i x y := by
  constructor
  · intro h j hj
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun h l
  · intro h
    exact funext fun j => h _ (Fin.succAbove_ne _ _)

theorem deleteCoord_atMost {n k a : ℕ} [DecidableEq Y]
    (V : Finset (Fin (n + 1) → Y)) (i : Fin (n + 1))
    (h : AtMost (↑V : Set (Fin (n + 1) → Y)) k a) :
    AtMost (↑(V.image (deleteCoord i)) : Set (Fin n → Y)) k a := by
  intro m hm
  obtain ⟨z, rows, hc, hrep⟩ := hm
  refine h _ ⟨z.trans i.succAboveEmb, rows, hc, ?_⟩
  intro v hv
  obtain ⟨w, hw, hwv⟩ := hrep v hv
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
  exact ⟨f, hf, hwv⟩

/-- Extracting the value in one direction is injective on that fiber. -/
theorem fiber_coord_inj {I : Type*} {i : I} {x y a : I → Y}
    (hx : SameOff i x a) (hy : SameOff i y a) (h : x i = y i) : x = y :=
  eq_of_sameOff_of_eq (fun j hj => (hx j hj).trans (hy j hj).symm) h

/-- The finite directional fiber of `x` in `V`. -/
noncomputable def directionFiber {I : Type*} (V : Finset (I → Y))
    (i : I) (x : I → Y) : Finset (I → Y) := by
  classical
  exact V.filter (fun y => SameOff i y x)

/-- Cardinality characterization of a rank-`k` pseudocube. -/
theorem cube_iff_fiber_card {I : Type*}
    {k : ℕ} {V : Finset (I → Y)} :
    Cube k V ↔ V.Nonempty ∧
      ∀ x ∈ V, ∀ i, k + 1 ≤ (directionFiber V i x).card := by
  classical
  constructor
  · intro h
    refine ⟨h.nonempty, ?_⟩
    intro x hx i
    obtain ⟨f, hf, hmem⟩ := h.fiber x hx i
    let f' (j : Fin (k + 1)) : {y // y ∈ V.filter (fun y => SameOff i y x)} :=
      ⟨f j, Finset.mem_filter.mpr (hmem j)⟩
    have hi : Function.Injective f' := fun _ _ h => hf (congrArg Subtype.val h)
    simpa [directionFiber] using Fintype.card_le_of_injective f' hi
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    intro x hx i
    let T := V.filter (fun y => SameOff i y x)
    have hi : k + 1 ≤ Fintype.card (↥T) := by simpa [T, directionFiber] using h x hx i
    let f : Fin (k + 1) ↪ ↥T :=
      (Fin.castLEEmb hi).trans (Fintype.equivFin (↥T)).symm.toEmbedding
    refine ⟨fun j => (f j).val, fun _ _ he => f.injective (Subtype.ext he), ?_⟩
    intro j
    exact Finset.mem_filter.mp (f j).property

private theorem small_moments_vanish {Z : Type*} [DecidableEq Z]
    (S : Finset Z) (v w : Z → ℝ) (hvinj : Set.InjOn v S) (M : ℕ)
    (hcard : S.card ≤ M)
    (h : ∀ j < M, (∑ z ∈ S, w z * v z ^ j) = 0) :
    ∀ x ∈ S, w x = 0 := by
  classical
  intro x hx
  let p := Lagrange.basis S v x
  have hp := Lagrange.natDegree_basis hvinj hx
  have hpM : p.natDegree < M := by
    change (Lagrange.basis S v x).natDegree < M
    rw [hp]
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  calc
    w x = ∑ z ∈ S, w z * p.eval (v z) := by
      symm
      rw [Finset.sum_eq_single x]
      · simp [p, Lagrange.eval_basis_self hvinj hx]
      · intro z hz hne
        rw [show p.eval (v z) = 0 from Lagrange.eval_basis_of_ne hne.symm hz, mul_zero]
      · exact fun hn => False.elim (hn hx)
    _ = ∑ j ∈ Finset.range M, p.coeff j * (∑ z ∈ S, w z * v z ^ j) := by
      simp_rw [Polynomial.eval_eq_sum_range' hpM, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [h j (Finset.mem_range.mp hj), mul_zero]

/-- Number of coordinates whose exponent is at least the target rank. -/
def largeExponents {n : ℕ} (k : ℕ) (α : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun i => k ≤ α i).card

/-- A coordinate monomial evaluated on a finite row. -/
def evalMonomial {n : ℕ} (ρ : Y → ℝ) (α : Fin n → ℕ) (v : Fin n → Y) : ℝ :=
  ∏ i, ρ (v i) ^ α i

theorem evalMonomial_insertNth {n : ℕ} (ρ : Y → ℝ) (i : Fin (n + 1))
    (j : ℕ) (α : Fin n → ℕ) (x : Fin (n + 1) → Y) :
    evalMonomial ρ (i.insertNth j α) x =
      ρ (x i) ^ j * evalMonomial ρ α (deleteCoord i x) := by
  rw [evalMonomial, Fin.prod_univ_succAbove _ i]
  simp [evalMonomial, deleteCoord]

theorem largeExponents_insertNth {n : ℕ} (k : ℕ) (i : Fin (n + 1))
    (j : ℕ) (α : Fin n → ℕ) :
    largeExponents k (i.insertNth j α) = largeExponents k α + if k ≤ j then 1 else 0 := by
  simp only [largeExponents, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fin.sum_univ_succAbove _ i]
  simp [Nat.add_comm]

/-- Distinct labels stay distinct in each coordinate of a trace. -/
def SeparatesLabels {n : ℕ} (ρ : Y → ℝ) (V : Finset (Fin n → Y)) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ i, ρ (x i) = ρ (y i) → x i = y i

private theorem separatesLabels_delete {n : ℕ} [DecidableEq Y] {ρ : Y → ℝ}
    {V : Finset (Fin (n + 1) → Y)} (h : SeparatesLabels ρ V) (i : Fin (n + 1)) :
    SeparatesLabels ρ (V.image (deleteCoord i)) := by
  intro x hx y hy j he
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  exact h u hu v hv _ he

/-- The only signed weights orthogonal to all the prescribed monomials vanish.
This is the interpolation step of the strict fiber bound (Lemma D.1). -/
theorem weights_eq_zero_of_monomials [DecidableEq Y] {ρ : Y → ℝ}
    {n k a : ℕ} (V : Finset (Fin n → Y))
    (hV : AtMost (↑V : Set (Fin n → Y)) k a) (hρ : SeparatesLabels ρ V)
    (w : (Fin n → Y) → ℝ)
    (hmono : ∀ α, largeExponents k α ≤ a →
      (∑ x ∈ V, w x * evalMonomial ρ α x) = 0) :
    ∀ x ∈ V, w x = 0 := by
  classical
  induction n with
  | zero =>
    intro x hx
    have hzero := hmono (fun _ => 0) (by simp [largeExponents])
    have hVeq : V = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      exact ⟨hx, fun y _ => Subsingleton.elim y x⟩
    simpa [hVeq, evalMonomial] using hzero
  | succ n ih =>
    have fiber_moments (i : Fin (n + 1)) (x : Fin (n + 1) → Y) (hx : x ∈ V)
        (j : ℕ) (hj : j < k ∨ n + 1 ≤ a) :
        (∑ y ∈ V.filter (fun y => SameOff i y x), w y * ρ (y i) ^ j) = 0 := by
      let U := V.image (deleteCoord i)
      let w' (z : Fin n → Y) : ℝ :=
        ∑ y ∈ V.filter (fun y => deleteCoord i y = z), w y * ρ (y i) ^ j
      have hz : ∀ α, largeExponents k α ≤ a →
          (∑ z ∈ U, w' z * evalMonomial ρ α z) = 0 := by
        intro α hα
        have hadd : largeExponents k (i.insertNth j α) ≤ a := by
          rcases hj with hlt | hdim
          · simpa [largeExponents_insertNth, Nat.not_le_of_gt hlt] using hα
          · exact (Finset.card_filter_le _ _).trans (by simpa using hdim)
        have hsum := hmono (i.insertNth j α) hadd
        simp_rw [evalMonomial_insertNth] at hsum
        rw [← hsum]
        unfold w'
        simp_rw [Finset.sum_mul]
        calc
          _ = ∑ z ∈ U, ∑ y ∈ V.filter (fun y => deleteCoord i y = z),
              w y * (ρ (y i) ^ j * evalMonomial ρ α (deleteCoord i y)) := by
            apply Finset.sum_congr rfl
            intro z hz
            apply Finset.sum_congr rfl
            intro y hy
            rw [(Finset.mem_filter.mp hy).2]
            ring
          _ = _ := Finset.sum_fiberwise_of_maps_to (fun v hv =>
            Finset.mem_image_of_mem (deleteCoord i) hv) _
      have hw : w' (deleteCoord i x) = 0 :=
        ih U (deleteCoord_atMost V i hV) (separatesLabels_delete hρ i) w' hz
          _ (Finset.mem_image_of_mem _ hx)
      simpa only [w', deleteCoord_eq_iff] using hw
    by_cases hdim : n + 1 ≤ a
    · intro x hx
      let i : Fin (n + 1) := 0
      let W := V.filter (fun y => SameOff i y x)
      have hinj : Set.InjOn (fun y : Fin (n + 1) → Y => ρ (y i)) (↑W : Set (Fin (n + 1) → Y)) := by
        intro u hu v hv he
        have hU := Finset.mem_filter.mp hu
        have hR := Finset.mem_filter.mp hv
        exact fiber_coord_inj hU.2 hR.2 (hρ u hU.1 v hR.1 i he)
      exact small_moments_vanish W _ w hinj W.card le_rfl
        (fun j _ => fiber_moments i x hx j (Or.inr hdim)) x
        (Finset.mem_filter.mpr ⟨hx, fun _ _ => rfl⟩)
    · let T := V.filter (fun x => w x ≠ 0)
      have notCube : ¬ Cube k T := by
        intro hc
        apply hdim
        exact hV (n+1) ⟨Function.Embedding.refl _, T, hc, fun x hx =>
          ⟨x, (Finset.mem_filter.mp hx).1, fun _ => rfl⟩⟩
      by_contra hn
      push Not at hn
      obtain ⟨x₀, hx₀, hw₀⟩ := hn
      have hT : T.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hw₀⟩⟩
      have hbad : ∃ x ∈ T, ∃ i,
          (T.filter (fun y => SameOff i y x)).card ≤ k := by
        by_contra! hs
        exact notCube (cube_iff_fiber_card.mpr ⟨hT,
          fun x hx i => by simpa [directionFiber] using Nat.succ_le_of_lt (hs x hx i)⟩)
      obtain ⟨x, hx, i, hsmall⟩ := hbad
      let W := T.filter (fun y => SameOff i y x)
      have hX := Finset.mem_filter.mp hx
      have hinj : Set.InjOn (fun y : Fin (n + 1) → Y => ρ (y i)) (↑W : Set (Fin (n + 1) → Y)) := by
        intro u hu v hv he
        have hU := Finset.mem_filter.mp hu
        have hR := Finset.mem_filter.mp hv
        exact fiber_coord_inj hU.2 hR.2
          (hρ u (Finset.mem_filter.mp hU.1).1 v (Finset.mem_filter.mp hR.1).1 i he)
      apply hX.2
      refine small_moments_vanish W _ w hinj k hsmall ?_ x
        (Finset.mem_filter.mpr ⟨hx, fun _ _ => rfl⟩)
      intro j hj
      rw [← fiber_moments i x hX.1 j (Or.inl hj)]
      apply Finset.sum_subset
      · intro y hy
        obtain ⟨hyT, hyx⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyT).1, hyx⟩
      · intro y hyV hyW
        have h := Finset.mem_filter.mp hyV
        have hw : w y = 0 := by
          by_contra ha
          exact hyW (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h.1, ha⟩, h.2⟩)
        rw [hw, zero_mul]


/-- Evaluation as a vector indexed by the rows of the trace. -/
def monomialVector {n : ℕ} {V : Finset (Fin n → Y)} (ρ : Y → ℝ)
    (α : Fin n → ℕ) : (↥V → ℝ) :=
  fun x => evalMonomial ρ α x.val

@[simp] theorem monomialVector_zero {n : ℕ} {V : Finset (Fin n → Y)} (ρ : Y → ℝ) :
    monomialVector (V := V) ρ 0 = 1 := by
  ext x
  simp [monomialVector, evalMonomial]

private theorem linearMap_finset_fun_apply {Z : Type*} (V : Finset Z)
    (L : (↥V → ℝ) →ₗ[ℝ] ℝ) (g : ↥V → ℝ) :
    L g = ∑ x : ↥V, L (Pi.basisFun ℝ ↥V x) * g x := by
  conv_lhs => rw [← (Pi.basisFun ℝ ↥V).sum_repr g]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul]
  simp [mul_comm]

/-- Monomials with high exponents in at most `a` coordinates span the trace. -/
theorem monomial_span_eq_top [DecidableEq Y] {ρ : Y → ℝ} {n k a : ℕ}
    (V : Finset (Fin n → Y)) (hV : AtMost (↑V : Set (Fin n → Y)) k a)
    (hρ : SeparatesLabels ρ V) :
    Submodule.span ℝ (monomialVector (V := V) ρ '' {α | largeExponents k α ≤ a}) = ⊤ := by
  classical
  let W := Submodule.span ℝ (monomialVector (V := V) ρ '' {α | largeExponents k α ≤ a})
  apply eq_top_iff.mpr
  intro g _
  by_contra hg
  have hq : W.mkQ g ≠ 0 := by
    simpa [Submodule.Quotient.mk_eq_zero] using hg
  let b := Module.Free.chooseBasis ℝ ((↥V → ℝ) ⧸ W)
  have hre : b.repr (W.mkQ g) ≠ 0 := fun hh => hq (b.repr.injective (by simpa using hh))
  have hsome : ∃ i, b.repr (W.mkQ g) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hre (Finsupp.ext (by simpa using hall))
  obtain ⟨i, hi⟩ := hsome
  let L : (↥V → ℝ) →ₗ[ℝ] ℝ := (b.coord i).comp W.mkQ
  have hLg : L g ≠ 0 := hi
  let w (x : Fin n → Y) := if hx : x ∈ V then L (Pi.basisFun ℝ ↥V ⟨x, hx⟩) else 0
  have hw (f : ↥V → ℝ) :
      (∑ x : ↥V, w x.val * f x) = L f := by
    rw [linearMap_finset_fun_apply V L f]
    exact Finset.sum_congr rfl (fun x _ => by simp [w, x.property])
  have hzero : ∀ x ∈ V, w x = 0 := by
    apply weights_eq_zero_of_monomials V hV hρ w
    intro α hα
    have hz : monomialVector (V := V) ρ α ∈ W := Submodule.subset_span ⟨α, hα, rfl⟩
    have hQ : W.mkQ (monomialVector (V := V) ρ α) = 0 :=
      by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hz
    have hl : L (monomialVector (V := V) ρ α) = 0 := by simp [L, hQ]
    rw [← Finset.sum_attach V (fun x => w x * evalMonomial ρ α x)]
    rw [← Finset.univ_eq_attach]
    change (∑ x : ↥V, w x.val * monomialVector (V := V) ρ α x) = 0
    rw [hw, hl]
  apply hLg
  rw [← hw g]
  simp only [hzero _ (Subtype.property _), zero_mul, Finset.sum_const_zero]

/-- A finite trace always admits a real encoding separating its observed labels. -/
theorem exists_separating_labels [DecidableEq Y] {n : ℕ} (V : Finset (Fin n → Y)) :
    ∃ ρ : Y → ℝ, SeparatesLabels ρ V := by
  classical
  let labels := V.biUnion (fun x => Finset.univ.image x)
  let e := Fintype.equivFin (↥labels)
  let encode (y : Y) : ℝ := if hy : y ∈ labels then ((e ⟨y, hy⟩).val : ℝ) else 0
  refine ⟨encode, ?_⟩
  intro x hx y hy i he
  have hx' : x i ∈ labels :=
    Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hy' : y i ∈ labels :=
    Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  simp only [encode, dif_pos hx', dif_pos hy', Nat.cast_inj] at he
  exact congrArg Subtype.val (e.injective (Fin.ext he))

/-- A monomial basis can be selected with the constant monomial included. -/
theorem exists_monomial_basis [DecidableEq Y] {n k a : ℕ}
    {V : Finset (Fin n → Y)} (hV : AtMost (↑V : Set (Fin n → Y)) k a)
    (hn : V.Nonempty) (hk : 0 < k) {ρ : Y → ℝ} (hρ : SeparatesLabels ρ V) :
    ∃ S : Finset (Fin n → ℕ), 0 ∈ S ∧ (∀ α ∈ S, largeExponents k α ≤ a) ∧
      S.card = V.card ∧ LinearIndependent ℝ
        (fun α : ↥S => monomialVector (V := V) ρ α.val) := by
  classical
  let f := monomialVector (V := V) ρ
  let T : Set (Fin n → ℕ) := {α | largeExponents k α ≤ a}
  have hzero : f 0 ≠ 0 := by
    obtain ⟨v, hv⟩ := hn
    intro he
    have hc := congrFun he (⟨v, hv⟩ : ↥V)
    simp [f] at hc
  have hlin : LinearIndepOn ℝ f ({0} : Set (Fin n → ℕ)) :=
    (linearIndepOn_singleton_iff ℝ).mpr hzero
  have hsub : ({0} : Set (Fin n → ℕ)) ⊆ T := by
    intro α hα
    obtain rfl : α = 0 := hα
    simp [T, largeExponents, Nat.not_le_of_gt hk]
  obtain ⟨B, hBT, hconst, hspan, hB⟩ := exists_linearIndepOn_extension hlin hsub
  have hW : Submodule.span ℝ (Set.range (fun α : B => f α.val)) = ⊤ := by
    rw [show Set.range (fun α : B => f α.val) = f '' B by
      ext x; simp [Set.mem_image, Set.mem_range]]
    apply top_unique
    calc
      ⊤ = Submodule.span ℝ (f '' T) := (monomial_span_eq_top V hV hρ).symm
      _ ≤ Submodule.span ℝ (f '' B) := Submodule.span_le.mpr hspan
  let b := Module.Basis.mk hB hW.ge
  letI : Finite B := hB.finite
  letI : Fintype B := Fintype.ofFinite B
  let S := B.toFinset
  have hS : ∀ α, α ∈ S ↔ α ∈ B := fun _ => Set.mem_toFinset
  have hcardB : Fintype.card B = V.card := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  refine ⟨S, (hS 0).2 (hconst rfl), fun α hα => hBT ((hS α).1 hα), ?_, ?_⟩
  · simpa [S, Set.toFinset_card] using hcardB
  · exact hB.comp (fun α : ↥S => (⟨α.val, (hS α.val).1 α.property⟩ : B))
      (fun _ _ he => Subtype.ext (congrArg (fun b : B => b.val) he))

end LeanPapers.DirectSums.DS

