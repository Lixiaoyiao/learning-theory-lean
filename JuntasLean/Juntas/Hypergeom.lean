import Juntas.OrderedSupport

/-! Sampling without replacement. Exact coverage probabilities,
valid for arbitrary finite ground sets. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {N : Type} [Fintype N] [DecidableEq N] {k : ℕ}

omit [DecidableEq N] in
theorem uniform_event [Nonempty N] (P : N → Prop) [DecidablePred P] :
    (Law.uniform N).prob P = Fintype.card {n // P n}/(Fintype.card N:ℝ) := by
  rw [Law.prob_uniform,mass,avg,Fintype.card_subtype]
  congr 1
  refine Eq.trans ?_ (sum_boole (R := ℝ) P univ)
  exact sum_congr rfl (fun x _ => by by_cases h : P x <;> simp [h])

omit [DecidableEq N] in
theorem weight_count : Fintype.card (Weight N k) = (Fintype.card N).choose k := by
  unfold Weight
  rw [Fintype.card_coe,card_powersetCard,card_univ]

omit [DecidableEq N] in
theorem weight_card (x : Weight N k) : x.val.card = k := (mem_powersetCard.mp x.property).2

def removeFixed (T : Finset N) (h : T.card ≤ k) :
    {x : Weight N k // T ⊆ x.val} ≃ ↥(powersetCard (k-T.card) Tᶜ) where
  toFun x := ⟨x.val.val \ T,mem_powersetCard.mpr ⟨
    fun _ ha => mem_compl.mpr (mem_sdiff.mp ha).2,by
      rw [card_sdiff_of_subset x.property,weight_card]⟩⟩
  invFun y := ⟨⟨T ∪ y.val,mem_powersetCard.mpr ⟨subset_univ _,by
    have hd : Disjoint T y.val := disjoint_left.mpr fun _ ha hb =>
      mem_compl.mp ((mem_powersetCard.mp y.property).1 hb) ha
    rw [card_union_of_disjoint hd,(mem_powersetCard.mp y.property).2]
    omega⟩⟩,subset_union_left⟩
  left_inv x := Subtype.ext (Subtype.ext (union_sdiff_of_subset x.property))
  right_inv y := by
    apply Subtype.ext
    change (T ∪ y.val) \ T = y.val
    ext i
    have hi (hy : i ∈ y.val) := mem_compl.mp ((mem_powersetCard.mp y.property).1 hy)
    simp only [mem_sdiff,mem_union]
    tauto

variable [Nonempty (Weight N k)]

omit [DecidableEq N] in
theorem weight_fits : k ≤ Fintype.card N := by
  have h := Fintype.card_pos (α := Weight N k)
  rw [weight_count] at h
  exact Nat.choose_ne_zero_iff.mp h.ne'

theorem contains_probability (T : Finset N) (h : T.card ≤ k) :
    (Law.uniform (Weight N k)).prob (fun x => T ⊆ x.val) =
      (k.choose T.card:ℝ)/(Fintype.card N).choose T.card := by
  have hk := weight_fits (N := N) (k := k)
  rw [uniform_event,Fintype.card_congr (removeFixed T h),Fintype.card_coe,
    card_powersetCard,card_compl,weight_count]
  have h₁ := Nat.choose_pos hk
  have h₂ := Nat.choose_pos (h.trans hk)
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm _ ((Fintype.card N).choose k:ℝ)]
  exact_mod_cast (Nat.choose_mul h).symm

end Juntas.Decoding
