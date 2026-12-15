import Juntas.OrderedSupport
import Juntas.Flats

/-! Symbol weight, minimum distance and coverage of a generator.
Here B is stored by its columns and each row of H by its entries. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K L N J O : Type} [Field K] [DecidableEq K]
    [Fintype N] [DecidableEq N] [Fintype J] [Fintype L] [DecidableEq L]
    {s w : ℕ}

def imageVector (Z : N → L → K) (v : L → K) :=
  fun i => applyRows (Z i) v

def Distant (H : J → L → K) (s : ℕ) :=
  ∀ v : L → K, v ≠ 0 → s ≤ (support (imageVector H v)).card

def Covers (H : J → L → K) (w : ℕ) :=
  ∀ i : J, ∃ v : L → K, v ≠ 0 ∧ (support (imageVector H v)).card = w ∧ imageVector H v i ≠ 0

omit [DecidableEq N] [DecidableEq L] in
theorem covered_subset (Z : N → L → K) (v : L → K) :
    support (imageVector Z v) ⊆ active Z := by
  intro i hi
  apply mem_active.mpr
  intro he
  have hh := support_mem.mp hi
  simp [imageVector,applyRows,he] at hh

omit [DecidableEq L] in
theorem placement_map (e : Arrangement J O N) (H : J → L → K) (v : L → K) :
    support (imageVector (place e H) v) =
      (support (imageVector H v)).image (fun j => e (.inl j)) := by
  ext i
  obtain ⟨a,rfl⟩ := e.surjective i
  cases a with
  | inl j => simp [imageVector,selected_place]
  | inr j => simp [imageVector,other_place,applyRows]

omit [DecidableEq L] in
theorem placement_weight (e : Arrangement J O N) (H : J → L → K) (v : L → K) :
    (support (imageVector (place e H) v)).card =
      (support (imageVector H v)).card := by
  rw [placement_map,card_image_of_injective]
  exact fun _ _ h => Sum.inl.inj (e.injective h)

omit [DecidableEq L] in
theorem Distant.place_rows {H : J → L → K} (h : Distant H s) (e : Arrangement J O N) :
    Distant (place e H) s := by
  intro v hv
  rw [placement_weight]
  exact h _ hv

def generators (Z : N → L → K) (U : Finset N) : (N → K) →ₗ[K] (L → K) where
  toFun x := ∑ i, if i ∈ U then 0 else x i • Z i
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' a x := by simp [smul_sum,smul_ite,mul_smul]

omit [DecidableEq K] in
theorem dual_vector (l : (L → K) →ₗ[K] K) :
    ∃ v : L → K, ∀ y : L → K, l y = applyRows y v := by
  let q (i j : L) : K := if j = i then 1 else 0
  refine ⟨fun i => l (q i),fun y => ?_⟩
  have he : ∑ i, y i • q i = y := by
    funext i
    simp [sum_apply,q]
  calc
    l y = l (∑ i, y i • q i) := congrArg l he.symm
    _ = _ := by simp [map_sum,applyRows,mul_comm]

theorem fresh_span {Z : N → L → K} (h : Distant Z s) (U : Finset N)
    (hu : (active Z ∩ U).card < s) : Function.Surjective (generators Z U) := by
  by_contra hn
  have hr : LinearMap.range (generators Z U) < ⊤ :=
    lt_top_iff_ne_top.mpr (fun he => hn (LinearMap.range_eq_top.mp he))
  obtain ⟨l,hl,hk⟩ := (LinearMap.range (generators Z U)).exists_le_ker_of_lt_top hr
  obtain ⟨v,hv⟩ := dual_vector l
  have hnz : v ≠ 0 := by
    rintro rfl
    apply hl
    exact LinearMap.ext (fun y => by simp [hv,applyRows])
  have hs : support (imageVector Z v) ⊆ U := by
    intro i hi
    by_contra hu'
    have he : generators Z U (fun j => if j = i then 1 else 0) = Z i := by
      change (∑ j, if j ∈ U then 0 else (if j = i then (1:K) else 0) • Z j) = _
      rw [sum_eq_single i]
      · simp [hu']
      · intro j _ hj; simp [hj]
      simp
    exact support_mem.mp hi ((hv (Z i)).symm.trans
      (show l (Z i) = 0 from hk ⟨_,he⟩))
  exact hu.not_ge ((h v hnz).trans (card_le_card
    (subset_inter (covered_subset _ _) hs)))

end Juntas.Decoding
